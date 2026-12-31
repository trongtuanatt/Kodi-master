# -*- coding: utf-8 -*-
"""
Kodi Cloud Debrid Sync Engine & Built-in On-Demand Subtitle Selector (V8.2 - VIP Strict Lock)
Nhúng trực tiếp vào POV, Torus, Umbrella để mỗi addon tự có trình chọn phụ đề rời độc lập.
"""
import base64
from difflib import SequenceMatcher
import hashlib
import json
import os
import re
import ssl
import sys
import threading
import time
import unicodedata
import urllib.parse
import urllib.request

ADDON_TYPE = 'umbrella'
AUTO_DOWNLOAD_SUB_ON_PLAY = True

ADDON_ID_MAP = {
    "pov": "plugin.video.pov",
    "torus": "plugin.video.torus",
    "umbrella": "plugin.video.umbrella",
    "aio": "plugin.video.tuankaka.aio",
}
ADDON_ID = ADDON_ID_MAP.get(ADDON_TYPE, "plugin.video.pov")
SYNC_CACHE_TTL = 45

DEFAULT_PRIMARY_SERVER = "https://399688.xyz"
FALLBACK_SERVERS = [
    "https://399688.xyz",
]
OTA_MANIFEST_URLS = [
    "https://kodi.399688.xyz/ota/manifest.json",
]
OTA_ALLOWED_PREFIXES = (
    "https://kodi.399688.xyz/ota/",
)
OTA_ED25519_PUBKEY_HEX = '4e0947b8276dfa2cceb28b55b07de1cf3640b33e661b4cfce0e21645fbcc03d0'
OTA_BUILD_SEQ = 2612310908
REPO_ADDON_XML_SHA256 = '20fc10968db718380184096db46783d275bbf94af8ac22e29ba076c3bac0ff3d'
OTA_CHECK_INTERVAL_SEC = 30 * 60
_OTA_LOCK = threading.Lock()
AIO_SUB_WORKER = 'https://399688.xyz'
BROWSER_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.0.0 Safari/537.36"


def _ed25519_verify(pk_hex, msg_bytes, sig_hex):
    """RFC 8032 Ed25519 pure-Python verifier (~4ms trên Android TV, 0 thư viện ngoài)."""
    try:
        import hashlib
        pk = bytes.fromhex(str(pk_hex or "").strip())
        sig = bytes.fromhex(str(sig_hex or "").strip())
        if len(pk) != 32 or len(sig) != 64:
            return False
        P = 2**255 - 19
        L = 2**252 + 27742317777372353535851937790883648493
        D = (-121665 * pow(121666, P - 2, P)) % P
        I = pow(2, (P - 1) // 4, P)
        def _xrec(y):
            xx = (y * y - 1) * pow(D * y * y + 1, P - 2, P)
            x = pow(xx, (P + 3) // 8, P)
            if (x * x - xx) % P != 0:
                x = (x * I) % P
            if x % 2 != 0:
                x = P - x
            return x
        def _add(P1, P2):
            x1, y1, z1, t1 = P1
            x2, y2, z2, t2 = P2
            A = ((y1 - x1) * (y2 - x2)) % P
            B = ((y1 + x1) * (y2 + x2)) % P
            C = (2 * D * t1 * t2) % P
            Dv = (2 * z1 * z2) % P
            E = (B - A) % P
            F = (Dv - C) % P
            G = (Dv + C) % P
            H = (B + A) % P
            return ((E * F) % P, (G * H) % P, (F * G) % P, (E * H) % P)
        def _mul(P1, e):
            Q = (0, 1, 1, 0)
            R = P1
            while e > 0:
                if e & 1:
                    Q = _add(Q, R)
                R = _add(R, R)
                e >>= 1
            return Q
        def _enc(P1):
            x, y, z, _ = P1
            zi = pow(z, P - 2, P)
            x = (x * zi) % P
            y = (y * zi) % P
            return int.to_bytes(y | ((x & 1) << 255), 32, "little")
        def _dec(b):
            y = int.from_bytes(b, "little")
            sign = (y >> 255) & 1
            y &= (1 << 255) - 1
            if y >= P:
                raise ValueError("y")
            xx = ((y * y - 1) * pow(D * y * y + 1, P - 2, P)) % P
            x = pow(xx, (P + 3) // 8, P)
            if (x * x - xx) % P != 0:
                x = (x * I) % P
            if (x * x - xx) % P != 0 or (x == 0 and sign):
                raise ValueError("pt")
            if (x & 1) != sign:
                x = P - x
            return (x, y, 1, (x * y) % P)
        By = (4 * pow(5, P - 2, P)) % P
        Bx = _xrec(By)
        B = (Bx % P, By % P, 1, (Bx * By) % P)
        R_bytes, S_bytes = sig[:32], sig[32:]
        S = int.from_bytes(S_bytes, "little")
        if S >= L:
            return False
        A = _dec(pk)
        R = _dec(R_bytes)
        k = int.from_bytes(hashlib.sha512(R_bytes + pk + msg_bytes).digest(), "little") % L
        return _enc(_mul(B, S)) == _enc(_add(R, _mul(A, k)))
    except Exception:
        return False


def _ensure_kodi_repo_installed(base_dir):
    """Tự động tích hợp repository.debridvip từ gói bundle trong POV ZIP (khách chỉ cài 1 file!).
    - Ghi nguyên tử + kiểm tra SHA-256 + chống ghi đè repo hiện có / repo khách đã chủ động tắt.
    - Polling JSON-RPC Addons.GetAddonDetails trước khi bật & UpdateAddonRepos (an toàn Kodi 19-22).
    """
    if not REPO_ADDON_XML_SHA256 or not base_dir:
        return

    def _worker():
        try:
            import hashlib
            import xbmc
            import xbmcvfs

            bundle_xml = os.path.join(base_dir, "resources", "repo_bundle", "addon.xml")
            if not os.path.isfile(bundle_xml):
                return
            repo_root = os.path.abspath(xbmcvfs.translatePath("special://home/addons/repository.debridvip"))
            addons_parent = os.path.abspath(xbmcvfs.translatePath("special://home/addons"))
            if not repo_root.startswith(addons_parent + os.sep):
                return
            target_xml = os.path.join(repo_root, "addon.xml")
            # Không ghi đè nếu đã cài sẵn (tôn trọng lựa chọn tắt repo của khách nếu có)
            if os.path.isfile(target_xml):
                return

            with open(bundle_xml, "rb") as f:
                raw_bytes = f.read()
            if hashlib.sha256(raw_bytes).hexdigest().lower() != str(REPO_ADDON_XML_SHA256).lower():
                return

            os.makedirs(repo_root, exist_ok=True)
            tmp_xml = target_xml + ".tmp"
            with open(tmp_xml, "wb") as f:
                f.write(raw_bytes)
            with open(tmp_xml, "rb") as f:
                if hashlib.sha256(f.read()).hexdigest().lower() != str(REPO_ADDON_XML_SHA256).lower():
                    try: os.remove(tmp_xml)
                    except Exception: pass
                    return
            os.replace(tmp_xml, target_xml)

            xbmc.executebuiltin("UpdateLocalAddons")
            detected = False
            enabled = False
            for _ in range(12):
                time.sleep(0.5)
                try:
                    raw_det = xbmc.executeJSONRPC(json.dumps({
                        "jsonrpc": "2.0",
                        "method": "Addons.GetAddonDetails",
                        "params": {"addonid": "repository.debridvip", "properties": ["enabled"]},
                        "id": 1,
                    }))
                    det = json.loads(raw_det or "{}")
                    info = (det.get("result") or {}).get("addon")
                    if isinstance(info, dict):
                        detected = True
                        enabled = bool(info.get("enabled"))
                        break
                except Exception:
                    continue

            if detected and not enabled:
                try:
                    xbmc.executeJSONRPC(json.dumps({
                        "jsonrpc": "2.0",
                        "method": "Addons.SetAddonEnabled",
                        "params": {"addonid": "repository.debridvip", "enabled": True},
                        "id": 2,
                    }))
                    time.sleep(0.4)
                    raw_chk = xbmc.executeJSONRPC(json.dumps({
                        "jsonrpc": "2.0",
                        "method": "Addons.GetAddonDetails",
                        "params": {"addonid": "repository.debridvip", "properties": ["enabled"]},
                        "id": 3,
                    }))
                    chk = json.loads(raw_chk or "{}")
                    enabled = bool(((chk.get("result") or {}).get("addon") or {}).get("enabled"))
                except Exception:
                    pass

            if enabled:
                xbmc.executebuiltin("UpdateAddonRepos")
        except Exception:
            pass

    try:
        t = threading.Thread(target=_worker)
        t.daemon = True
        t.start()
    except Exception:
        pass

UUID_STREAM_RE = re.compile(r"^[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}$")


def _is_meaningless_stream_name(name_str):
    """Kiểm tra xem tên file lấy từ URL có phải là chuỗi UUID/hash vô nghĩa của TorBox/Debrid không."""
    s = str(name_str or "").strip()
    if not s:
        return True
    base = os.path.splitext(s)[0].strip()
    if base.lower() in ("play", "stream", "video", "index", "download", "file"):
        return True
    if UUID_STREAM_RE.match(base):
        return True
    if len(base) >= 24 and re.match(r"^[0-9a-fA-F-]+$", base):
        return True
    return False


def _clean_srv(url):
    u = (url or "").strip().rstrip("/")
    for s in ("/manifest.json", "/admin/login", "/admin", "/kodi-sync", "/kodi"):
        if u.lower().endswith(s):
            u = u[:-len(s)].rstrip("/")
    return u


def _get_kodi_objs():
    import xbmc
    import xbmcaddon
    import xbmcgui
    import xbmcvfs
    addon = xbmcaddon.Addon(ADDON_ID)
    profile = xbmcvfs.translatePath(addon.getAddonInfo("profile"))
    base = xbmcvfs.translatePath(addon.getAddonInfo("path"))
    os.makedirs(profile, exist_ok=True)
    return xbmc, xbmcaddon, xbmcgui, xbmcvfs, addon, profile, base


def _register_self_as_default_subtitle_service():
    if ADDON_TYPE not in ("pov", "torus", "umbrella"):
        return
    try:
        import xbmc
        for setting_key in ("subtitles.tv", "subtitles.movie"):
            rpc = json.dumps({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "Settings.SetSettingValue",
                "params": {"setting": setting_key, "value": ADDON_ID},
            })
            xbmc.executeJSONRPC(rpc)
    except Exception:
        pass


def _compute_keys_fingerprint(keys_map):
    """Chỉ tính dấu vân tay SHA-256 rút gọn để nhận biết đổi key mà KHÔNG lưu raw API key thừa ra đĩa."""
    if not isinstance(keys_map, dict):
        return ""
    pairs = []
    for k in sorted(keys_map.keys()):
        v = str(keys_map.get(k) or "").strip()
        if v:
            pairs.append(f"{str(k).strip().lower()}={v}")
    if not pairs:
        return ""
    return hashlib.sha256("|".join(pairs).encode("utf-8", errors="ignore")).hexdigest()[:16]


def _sanitize_last_state(state_obj):
    """SEC-V1: Lọc nghiêm ngặt theo schema kiểu nguyên thủy — tuyệt đối không lưu raw keys hay dict lồng nhau xuống đĩa."""
    if not isinstance(state_obj, dict):
        return None
    safe = {}
    for k in ("ok", "device_locked"):
        if k in state_obj:
            safe[k] = bool(state_obj[k])
    for k in ("code_build", "created_at", "expires_at", "days_left"):
        if k in state_obj:
            try:
                safe[k] = int(float(state_obj[k]))
            except Exception:
                pass
    for k in ("status", "version", "username", "note", "created_date", "expires_date", "warning", "message", "new_server_url"):
        if k in state_obj and isinstance(state_obj[k], str):
            safe[k] = state_obj[k][:320]
    if isinstance(state_obj.get("services"), list):
        safe["services"] = [
            str(s).strip().lower()[:24]
            for s in state_obj["services"]
            if isinstance(s, str) and s.strip()
        ][:10]
    if "keys" in state_obj:
        # Khi payload có trường keys (kể cả keys={}) -> cập nhật lại keys_fp theo thực tế hoặc xóa keys_fp cũ!
        fp = _compute_keys_fingerprint(state_obj["keys"]) if isinstance(state_obj["keys"], dict) else ""
        if fp:
            safe["keys_fp"] = fp
    elif isinstance(state_obj.get("keys_fp"), str) and re.fullmatch(r"[0-9a-f]{16}", state_obj["keys_fp"].strip()):
        safe["keys_fp"] = state_obj["keys_fp"].strip()
    return safe


def _load_config(profile, base):
    cfg = {"server_url": DEFAULT_PRIMARY_SERVER, "customer_code": ""}
    preset_path = os.path.join(base, "debrid_cloud_config.json")
    if os.path.exists(preset_path):
        try:
            with open(preset_path, "r", encoding="utf-8") as f:
                p = json.load(f)
                if p.get("server_url"):
                    cfg["server_url"] = p["server_url"]
                if p.get("customer_code"):
                    cfg["customer_code"] = p["customer_code"]
                if isinstance(p.get("static_keys"), dict):
                    cfg["static_keys"] = p["static_keys"]
        except Exception:
            pass
    user_path = os.path.join(profile, "debrid_cloud_user.json")
    need_migrate_clean = False
    clean_st_for_mig = None
    orig_mtime_ns = 0
    if os.path.exists(user_path):
        try:
            try:
                orig_mtime_ns = os.stat(user_path).st_mtime_ns
            except Exception:
                orig_mtime_ns = 0
            with open(user_path, "r", encoding="utf-8") as f:
                u = json.load(f)
            if u.get("server_url"):
                cfg["server_url"] = u["server_url"]
            if "customer_code" in u and u["customer_code"]:
                cfg["customer_code"] = u["customer_code"]
            if "last_state" in u and isinstance(u["last_state"], dict):
                had_raw_keys = isinstance(u["last_state"].get("keys"), dict) and any(
                    str(v or "").strip() for v in u["last_state"]["keys"].values()
                )
                clean_st = _sanitize_last_state(u["last_state"])
                cfg["last_state"] = clean_st
                if had_raw_keys or "keys" in u["last_state"]:
                    need_migrate_clean = True
                    clean_st_for_mig = clean_st
        except Exception:
            pass
    cleaned = _clean_srv(cfg.get("server_url")) or DEFAULT_PRIMARY_SERVER
    cfg["server_url"] = cleaned
    # SEC-V1 Migration: ghi đè SAU khi đã đóng handle + kiểm tra mtime_ns chống ghi đè snapshot mới từ tiến trình khác!
    if need_migrate_clean:
        try:
            cur_mtime_ns = os.stat(user_path).st_mtime_ns if os.path.exists(user_path) else 0
            if orig_mtime_ns == 0 or cur_mtime_ns == orig_mtime_ns:
                _save_user_config(profile, cleaned, cfg.get("customer_code") or "", last_state=clean_st_for_mig)
        except Exception:
            pass
    return cfg


def _save_user_config(profile, server_url, customer_code, last_state=None):
    user_path = os.path.join(profile, "debrid_cloud_user.json")
    data = {"server_url": _clean_srv(server_url) or DEFAULT_PRIMARY_SERVER, "customer_code": customer_code.strip().lower()}
    if last_state is not None:
        data["last_state"] = _sanitize_last_state(last_state)
    tmp_path = f"{user_path}.tmp.{os.getpid()}.{int(time.time() * 1000)}"
    try:
        os.makedirs(profile, exist_ok=True)
        with open(tmp_path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        os.replace(tmp_path, user_path)
    except Exception:
        try:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
        except Exception:
            pass


def get_customer_code():
    try:
        _, _, _, _, _, profile, base = _get_kodi_objs()
        cfg = _load_config(profile, base)
        return (cfg.get("customer_code") or "").strip()
    except Exception:
        return ""


def _ensure_vip_subtitle_access():
    """SEC-V1: Khóa chặt phụ đề VIP khi chưa nhập PIN hoặc hết hạn/bị khóa/đổi PIN; tự kiểm tra lại 1 lần (TTL 45s) nếu khách vừa gia hạn!"""
    try:
        _, _, _, _, _, profile, base = _get_kodi_objs()
        cfg = _load_config(profile, base)
    except Exception:
        return False, "", "no_kodi"
    pin_code = (cfg.get("customer_code") or "").strip().lower()
    if not pin_code:
        return False, "", "no_pin"
    last_st = cfg.get("last_state") if isinstance(cfg.get("last_state"), dict) else {}
    now_ms = int(time.time() * 1000)
    try:
        exp_ms = int(float(last_st.get("expires_at") or 0))
    except Exception:
        exp_ms = 0
    state_user = str(last_st.get("username") or "").strip().lower()
    # Chỉ tin cache cục bộ khi khớp ĐÚNG PIN hiện tại, không bị device_locked, và có hạn dùng tương lai rõ ràng!
    if (
        last_st.get("ok") is True
        and not last_st.get("device_locked")
        and state_user == pin_code
        and exp_ms > now_ms
    ):
        return True, pin_code, "active"
    # Nếu chưa có last_state, vừa đổi PIN khác, thiếu hạn dùng hoặc đang expired/locked -> kiểm tra server (tôn trọng SYNC_CACHE_TTL=45s)
    try:
        if sync_now(force=False, interactive=False):
            cfg2 = _load_config(profile, base)
            st2 = cfg2.get("last_state") if isinstance(cfg2.get("last_state"), dict) else {}
            try:
                exp2 = int(float(st2.get("expires_at") or 0))
            except Exception:
                exp2 = 0
            st2_user = str(st2.get("username") or "").strip().lower()
            if (
                st2.get("ok") is True
                and not st2.get("device_locked")
                and st2_user == pin_code
                and exp2 > now_ms
            ):
                return True, pin_code, "active"
            return False, pin_code, str(st2.get("status") or "inactive")
    except Exception:
        pass
    return False, pin_code, str(last_st.get("status") or "inactive")


def _http_get_verified_json(url, timeout=8):
    """P0-6: Bắt buộc xác thực chứng chỉ TLS chuẩn cho OTA & đồng bộ Key Debrid (chống MITM/RCE!)."""
    if not str(url or "").lower().startswith("https://"):
        raise RuntimeError("Refused non-HTTPS security endpoint")
    headers = {"User-Agent": BROWSER_UA, "Accept": "application/json"}
    try:
        import requests
        r = requests.get(url, headers=headers, timeout=timeout, verify=True)
        if 200 <= r.status_code < 300:
            return r.json()
        if r.status_code >= 400:
            raise RuntimeError(f"HTTP Error {r.status_code}: {r.reason or 'Server Error'}")
    except RuntimeError:
        raise
    except Exception:
        pass
    req = urllib.request.Request(url, headers=headers)
    ctx = ssl.create_default_context()
    with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
        return json.loads(resp.read().decode("utf-8"))


def _http_get_verified_bytes(url, timeout=10):
    """P0-6: Tải payload OTA qua HTTPS xác thực TLS nghiêm ngặt (không fallback unverified, không qua sub-proxy!)."""
    if not str(url or "").lower().startswith("https://"):
        return b""
    headers = {"User-Agent": BROWSER_UA, "Accept": "*/*"}
    try:
        import requests
        r = requests.get(url, headers=headers, timeout=timeout, verify=True)
        if 200 <= r.status_code < 300 and r.content:
            return r.content
    except Exception:
        pass
    try:
        req = urllib.request.Request(url, headers=headers)
        ctx = ssl.create_default_context()
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
            return resp.read()
    except Exception:
        return b""


def _http_get_json(url, timeout=8):
    headers = {"User-Agent": BROWSER_UA, "Accept": "application/json"}
    try:
        import requests
        r = requests.get(url, headers=headers, timeout=timeout, verify=False)
        if 200 <= r.status_code < 300:
            return r.json()
        if r.status_code >= 400:
            raise RuntimeError(f"HTTP Error {r.status_code}: {r.reason or 'Server Error'}")
    except RuntimeError:
        raise
    except Exception:
        pass
    req = urllib.request.Request(url, headers=headers)
    try:
        ctx = ssl._create_unverified_context()
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except Exception:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))


def _get_or_create_device_id():
    try:
        import uuid
        import xbmcvfs
        ud = xbmcvfs.translatePath("special://userdata/")
        os.makedirs(ud, exist_ok=True)
        dev_file = os.path.join(ud, "vip_debrid_device_id.txt")
        if os.path.exists(dev_file):
            with open(dev_file, "r", encoding="utf-8") as f:
                val = f.read().strip()
                if len(val) >= 8:
                    return val
        new_id = "kbox_" + uuid.uuid4().hex[:12]
        with open(dev_file, "w", encoding="utf-8") as f:
            f.write(new_id)
        return new_id
    except Exception:
        return ""


def _fetch_sync_with_fallback(primary_server, customer_code, report_dead=False):
    q = urllib.parse.urlencode({
        "user": customer_code,
        "addon": ADDON_TYPE,
        "dev_id": _get_or_create_device_id(),
        "report_dead": "1" if report_dead else "0",
    })
    candidates = []
    for srv in [primary_server] + FALLBACK_SERVERS:
        c = _clean_srv(srv)
        if c and c not in candidates:
            candidates.append(c)

    last_data = None
    used_server = primary_server
    last_err = None

    for srv in candidates:
        url = f"{srv}/kodi-sync?{q}"
        try:
            data = _http_get_verified_json(url, timeout=8)
            if isinstance(data, dict):
                last_data = data
                used_server = srv
                if data.get("status") not in ("invalid_user", "out_of_keys"):
                    return data, srv, None
        except Exception as exc:
            last_err = exc

    return last_data, used_server, last_err


def _apply_keys_to_addon(addon, profile, xbmcgui, keys_map, force_write=False, is_first_activation=False):
    tb = (keys_map.get("torbox") or keys_map.get("tb") or "").strip()
    rd = (keys_map.get("realdebrid") or keys_map.get("rd") or "").strip()
    ad = (keys_map.get("alldebrid") or keys_map.get("ad") or "").strip()
    pm = (keys_map.get("premiumize") or keys_map.get("pm") or "").strip()
    oc = (keys_map.get("offcloud") or keys_map.get("oc") or "").strip()
    dl = (keys_map.get("debridlink") or keys_map.get("dl") or "").strip()

    if ADDON_TYPE == "pov":
        pairs = [
            ("tb.token", tb), ("tb.enabled", "true" if tb else "false"),
            ("rd.token", rd), ("rd.enabled", "true" if rd else "false"),
            ("ad.token", ad), ("ad.enabled", "true" if ad else "false"),
            ("pm.token", pm), ("pm.enabled", "true" if pm else "false"),
            ("oc.token", oc), ("oc.enabled", "true" if oc else "false"),
        ]
        # Migration 1 lần theo profile (file riêng vip_sub_mig_v3.json, hoàn toàn tách biệt vip_ota_state.json tránh race!)
        # Đảm bảo tài khoản POV cũ từng có subs_action="0"/"2" đều được bật tự động Vietsub, vẫn giữ nguyên ngôn ngữ tùy chỉnh khác (vd Japanese).
        mig_state_file = os.path.join(profile, "vip_sub_mig_v3.json")
        need_sub_mig_v3 = not os.path.exists(mig_state_file)

        cur_sub_act = str(addon.getSetting("subtitles.subs_action") or "").strip()
        if need_sub_mig_v3 or cur_sub_act in ("", "2") or (is_first_activation and cur_sub_act == "0"):
            pairs.append(("subtitles.subs_action", "1"))
        cur_sub_lang = str(addon.getSetting("subtitles.language") or "").strip()
        want_vi_sub_lang = cur_sub_lang in ("", "English")
        if want_vi_sub_lang and (need_sub_mig_v3 or is_first_activation or cur_sub_lang == ""):
            pairs.append(("subtitles.language", "Vietnamese"))
        if is_first_activation or (need_sub_mig_v3 and want_vi_sub_lang):
            if str(addon.getSetting("subtitles.auto_filter") or "").strip() == "" or need_sub_mig_v3 or is_first_activation:
                pairs.append(("subtitles.auto_filter", "true"))
            if str(addon.getSetting("subtitles.auto_enable") or "").strip() == "" or need_sub_mig_v3 or is_first_activation:
                pairs.append(("subtitles.auto_enable", "true"))
        cur_meta_lang = str(addon.getSetting("meta_language") or "").strip().lower()
        if cur_meta_lang in ("", "en") and (is_first_activation or cur_meta_lang == "" or need_sub_mig_v3):
            pairs.append(("meta_language", "vi"))
            pairs.append(("meta_language_display", "Vietnamese"))

        changed = False
        for k, v in pairs:
            if force_write or addon.getSetting(k) != v:
                addon.setSetting(k, v)
                changed = True
        if changed or force_write or need_sub_mig_v3:
            xbmcgui.Window(10000).clearProperty("pov_settings")
            try:
                from modules import kodi_utils
                kodi_utils.make_settings_dict()
            except Exception:
                pass
        if need_sub_mig_v3:
            try:
                v_ok = str(addon.getSetting("subtitles.subs_action") or "").strip() == "1"
                if want_vi_sub_lang:
                    v_ok = v_ok and (
                        str(addon.getSetting("subtitles.language") or "").strip() == "Vietnamese"
                        and str(addon.getSetting("subtitles.auto_filter") or "").strip().lower() == "true"
                        and str(addon.getSetting("subtitles.auto_enable") or "").strip().lower() == "true"
                    )
                if v_ok:
                    os.makedirs(profile, exist_ok=True)
                    tmp_mig = f"{mig_state_file}.tmp.{os.getpid()}.{threading.get_ident()}"
                    with open(tmp_mig, "w", encoding="utf-8") as mf:
                        json.dump({"migrated_v3": True, "ts": int(time.time())}, mf)
                    os.replace(tmp_mig, mig_state_file)
            except Exception:
                pass

    elif ADDON_TYPE in ("torus", "aio"):
        any_tok = tb or rd or ad or pm or oc or dl
        if ADDON_TYPE == "torus":
            try:
                if force_write or addon.getSetting("torbox_api_key") != any_tok:
                    addon.setSetting("torbox_api_key", any_tok)
            except Exception:
                pass
        tok_file = os.path.join(profile, "torbox_token.json")
        if any_tok:
            try:
                with open(tok_file, "w", encoding="utf-8") as f:
                    json.dump({
                        "token": any_tok,
                        "torbox": tb,
                        "realdebrid": rd,
                        "alldebrid": ad,
                        "premiumize": pm,
                        "offcloud": oc,
                        "debridlink": dl,
                    }, f)
            except Exception:
                pass
        else:
            try:
                if os.path.exists(tok_file):
                    os.remove(tok_file)
            except Exception:
                pass

    elif ADDON_TYPE == "umbrella":
        pairs = [
            ("torboxtoken", tb), ("torbox.enable", "true" if tb else "false"),
            ("realdebridtoken", rd), ("realdebrid.enable", "true" if rd else "false"),
            ("alldebridtoken", ad), ("alldebrid.enable", "true" if ad else "false"),
            ("premiumizetoken", pm), ("premiumize.enable", "true" if pm else "false"),
            ("offcloudtoken", oc), ("offcloud.enable", "true" if oc else "false"),
            ("subtitles", "true" if AUTO_DOWNLOAD_SUB_ON_PLAY else "false"),
            ("subtitles.lang.1", "Vietnamese"),
            ("subtitles.utf", "true"),
        ]
        changed = False
        for k, v in pairs:
            if force_write or addon.getSetting(k) != v:
                addon.setSetting(k, v)
                changed = True
        if changed or force_write:
            xbmcgui.Window(10000).clearProperty("umbrella_settings")


def sync_now(force=False, interactive=False, force_rotate=False, report_dead=False, prompt_on_first_run=False):
    try:
        xbmc, _, xbmcgui, _, addon, profile, base = _get_kodi_objs()
    except Exception:
        return False

    _register_self_as_default_subtitle_service()
    _ensure_kodi_repo_installed(base)
    start_lifecycle_monitor()
    win = xbmcgui.Window(10000)
    prop_ts = f"{ADDON_ID}.rent_sync_ts"
    now = time.time()

    if not force and not interactive and not report_dead and not prompt_on_first_run:
        last_ts = float(win.getProperty(prop_ts) or "0")
        if now - last_ts < SYNC_CACHE_TTL:
            return True

    cfg = _load_config(profile, base)
    server_url = _clean_srv(cfg.get("server_url")) or DEFAULT_PRIMARY_SERVER
    customer_code = (cfg.get("customer_code") or "").strip().lower()
    prev_state = cfg.get("last_state") if isinstance(cfg.get("last_state"), dict) else {}
    prev_ver = str(prev_state.get("version") or "")
    prev_fp = str(prev_state.get("keys_fp") or "") or _compute_keys_fingerprint(prev_state.get("keys"))
    is_first_activation = not bool(prev_state)

    if not customer_code:
        # CƠ CHẾ KHÓA VIP ĐỘC QUYỀN: Chưa nhập Mã VIP từ Admin -> Tự động xóa sạch mọi key Debrid cá nhân nếu khách cố chèn tay
        empty_keys = {"torbox": "", "realdebrid": "", "alldebrid": "", "premiumize": "", "offcloud": "", "debridlink": ""}
        _apply_keys_to_addon(addon, profile, xbmcgui, empty_keys, force_write=True, is_first_activation=True)
        if interactive:
            return prompt_and_activate()
        if prompt_on_first_run:
            prop_prompted = f"{ADDON_ID}.pin_prompted"
            if win.getProperty(prop_prompted) != "1":
                win.setProperty(prop_prompted, "1")
                return prompt_and_activate()
        return False

    if not force and not interactive and not report_dead:
        last_ts = float(win.getProperty(prop_ts) or "0")
        if now - last_ts < SYNC_CACHE_TTL:
            return True

    data, active_srv, err = _fetch_sync_with_fallback(
        server_url,
        customer_code,
        report_dead=bool(report_dead),
    )

    if not isinstance(data, dict):
        if interactive:
            xbmcgui.Dialog().ok(
                "Lỗi kết nối Server",
                f"Không thể kết nối tới Server quản lý ({server_url}) - Chi tiết: {err}",
            )
        return False

    server_url = _clean_srv(data.get("new_server_url")) or active_srv
    win.setProperty(prop_ts, str(now))
    keys_map = data.get("keys") or {}
    ok = bool(data.get("ok"))
    status = data.get("status") or ""
    msg = data.get("message") or ""
    warn = data.get("warning") or ""
    new_ver = str(data.get("version") or "")
    days_left = data.get("days_left", "")
    auto_rotated = bool(data.get("auto_rotated"))
    new_fp = _compute_keys_fingerprint(keys_map)
    keys_changed = bool(prev_fp and new_fp and new_fp != prev_fp)
    version_changed = bool(new_ver and prev_ver and new_ver != prev_ver)

    if ok:
        _apply_keys_to_addon(addon, profile, xbmcgui, keys_map, force_write=(version_changed or keys_changed or auto_rotated or interactive), is_first_activation=is_first_activation)
        _save_user_config(profile, server_url, customer_code, last_state=data)
        warn_prop = f"{ADDON_ID}.warn_shown"
        if not warn or version_changed:
            win.clearProperty(warn_prop)
        if interactive:
            xbmcgui.Dialog().ok("Kích hoạt VIP Debrid thành công", msg)
        elif auto_rotated or keys_changed:
            pass
        elif version_changed:
            xbmcgui.Dialog().notification(
                "Đã cập nhật VIP Debrid",
                f"Đồng bộ bản v{new_ver} thành công (Còn {days_left} ngày)",
                xbmcgui.NOTIFICATION_INFO,
                4500,
            )
        elif warn:
            if not win.getProperty(warn_prop):
                win.setProperty(warn_prop, "1")
                xbmcgui.Dialog().notification("Sắp hết hạn VIP", warn, xbmcgui.NOTIFICATION_WARNING, 6000)
        _maybe_auto_update_rent_sync(profile, force_check=bool(version_changed or interactive))
        return True
    else:
        empty_keys = {"torbox": "", "realdebrid": "", "alldebrid": "", "premiumize": "", "offcloud": "", "debridlink": ""}
        _apply_keys_to_addon(addon, profile, xbmcgui, empty_keys, force_write=True)
        _save_user_config(profile, server_url, customer_code, last_state=data)
        if interactive or status in ("expired", "locked"):
            xbmcgui.Dialog().ok("Thông báo Tài khoản VIP", msg or "Gói dịch vụ đã hết hạn hoặc tạm khóa.")
        return False



def _maybe_auto_update_rent_sync(profile, force_check=False):
    """Tự động cập nhật ngầm rent_sync.py (OTA có xác thực SHA-256 + kiểm tra cú pháp) & kích hoạt Kodi Repo.
    Chạy trong luồng nền 0ms block UI, tải thẳng từ kodi.399688.xyz (0 request Worker!).
    """
    def _worker():
        if not _OTA_LOCK.acquire(blocking=False):
            return
        try:
            import hashlib
            import xbmc
            import xbmcgui

            win = xbmcgui.Window(10000)
            sess_prop = f"{ADDON_ID}.ota_checked_session"
            first_check_this_session = (win.getProperty(sess_prop) != "1")

            state_file = os.path.join(profile, "vip_ota_state.json")
            now_ts = time.time()
            state = {}
            try:
                if os.path.exists(state_file):
                    with open(state_file, "r", encoding="utf-8") as f:
                        state = json.load(f) or {}
            except Exception:
                state = {}

            # Kiểm tra 1 lần ngay khi mới mở phiên Kodi (hoặc cách nhau >= 30 phút) để khách nhận bản vá OTA tức thì!
            if not force_check and not first_check_this_session and (now_ts - float(state.get("last_check", 0))) < OTA_CHECK_INTERVAL_SEC:
                return

            manifest = None
            for m_url in OTA_MANIFEST_URLS:
                try:
                    cand = _http_get_verified_json(m_url, timeout=6)
                    if isinstance(cand, dict) and isinstance(cand.get("addons"), dict):
                        manifest = cand
                        break
                except Exception:
                    continue

            win.setProperty(sess_prop, "1")
            state["last_check"] = now_ts
            try:
                os.makedirs(profile, exist_ok=True)
                tmp_sf = f"{state_file}.tmp.{os.getpid()}.{threading.get_ident()}"
                with open(tmp_sf, "w", encoding="utf-8") as f:
                    json.dump(state, f)
                os.replace(tmp_sf, state_file)
            except Exception:
                pass

            if not manifest:
                return

            entry = manifest["addons"].get(ADDON_TYPE)
            if not isinstance(entry, dict):
                return

            # 1. Nếu khách đã cài Debrid VIP Repo và có bản ZIP mới -> kích Kodi tự kiểm tra cập nhật ngầm
            try:
                if xbmc.getCondVisibility("System.HasAddon(repository.debridvip)"):
                    remote_ver = str(entry.get("addon_version") or "").strip()
                    if remote_ver and remote_ver != str(state.get("last_repo_trigger_ver") or ""):
                        state["last_repo_trigger_ver"] = remote_ver
                        with open(state_file, "w", encoding="utf-8") as f:
                            json.dump(state, f)
                        xbmc.executebuiltin("UpdateAddonRepos")
            except Exception:
                pass

            # 2. Tự động cập nhật ngầm module rent_sync.py — BẮT BUỘC xác minh đủ 4 lớp:
            #    (a) Chữ ký số Ed25519 độc lập, (b) Chống hạ cấp build_seq > OTA_BUILD_SEQ, (c) SHA-256, (d) AST compile!
            target_sha = str(entry.get("sha256") or "").strip().lower()
            sig_hex = str(entry.get("sig_ed25519") or "").strip().lower()
            remote_seq = int(entry.get("build_seq") or 0)
            remote_addon_ver = str(entry.get("addon_version") or "").strip()
            cur_path = os.path.abspath(__file__)
            if not target_sha or not sig_hex or not OTA_ED25519_PUBKEY_HEX or not os.path.isfile(cur_path):
                return
            if remote_seq <= int(OTA_BUILD_SEQ or 0):
                return

            canonical_msg = f"debrid-vip-ota-v1|{ADDON_TYPE}|{remote_seq}|{remote_addon_ver}|{target_sha}".encode("utf-8")
            if not _ed25519_verify(OTA_ED25519_PUBKEY_HEX, canonical_msg, sig_hex):
                return

            with open(cur_path, "rb") as f:
                cur_sha = hashlib.sha256(f.read()).hexdigest().lower()
            if cur_sha == target_sha:
                return

            dl_urls = [
                u for u in (entry.get("rent_sync_url"),)
                if isinstance(u, str) and any(u.startswith(pfx) for pfx in OTA_ALLOWED_PREFIXES)
            ]
            new_bytes = b""
            for dl_u in dl_urls:
                try:
                    raw = _http_get_verified_bytes(dl_u, timeout=10)
                    if raw and hashlib.sha256(raw).hexdigest().lower() == target_sha:
                        new_bytes = raw
                        break
                except Exception:
                    continue

            if not new_bytes:
                return

            # Kiểm tra an toàn tuyệt đối trước khi ghi đè (SHA-256 đã khớp + biên dịch sạch cú pháp Python)
            code_txt = new_bytes.decode("utf-8")
            if "def sync_now(" not in code_txt or "ADDON_TYPE" not in code_txt:
                return
            compile(code_txt, "rent_sync.py", "exec")

            tmp_path = cur_path + ".ota.tmp"
            with open(tmp_path, "wb") as f:
                f.write(new_bytes)
            os.replace(tmp_path, cur_path)

            ota_ver = str(manifest.get("version") or entry.get("addon_version") or "").strip()
            try:
                xbmcgui.Dialog().notification(
                    "Debrid VIP Auto-Update",
                    f"Đã tự cập nhật addon lên bản {ota_ver}!",
                    xbmcgui.NOTIFICATION_INFO,
                    3500,
                )
            except Exception:
                pass
        except Exception:
            pass
        finally:
            try:
                _OTA_LOCK.release()
            except Exception:
                pass

    try:
        t = threading.Thread(target=_worker)
        t.daemon = True
        t.start()
    except Exception:
        pass


def notify_event(event_name, async_mode=True):
    """Gửi đúng 1 tín hiệu sự kiện siêu nhẹ (playing / offline) về Worker (0 ping định kỳ)."""
    def _send():
        try:
            _, _, _, _, _, profile, base = _get_kodi_objs()
            cfg = _load_config(profile, base)
            code = (cfg.get("customer_code") or "").strip().lower()
            if not code:
                return
            srv = _clean_srv(cfg.get("server_url")) or DEFAULT_PRIMARY_SERVER
            q = urllib.parse.urlencode({
                "user": code,
                "addon": ADDON_TYPE,
                "dev_id": _get_or_create_device_id(),
                "event": str(event_name or "").strip().lower(),
            })
            _http_get_json(f"{srv}/kodi-sync?{q}", timeout=3)
        except Exception:
            pass

    if async_mode:
        try:
            import threading
            t = threading.Thread(target=_send)
            t.daemon = True
            t.start()
        except Exception:
            pass
    else:
        _send()


def start_lifecycle_monitor():
    """Theo dõi sự kiện phát/dừng phim & thoát Kodi bằng native callback (0% CPU, 0 ping lặp)."""
    try:
        import threading
        import xbmc
        import xbmcgui
        win = xbmcgui.Window(10000)
        prop_mon = f"{ADDON_ID}.vip_lifecycle_mon"
        if win.getProperty(prop_mon) == "1":
            return
        win.setProperty(prop_mon, "1")

        def _loop():
            class _VipPlayer(xbmc.Player):
                def onAVStarted(self):
                    notify_event("playing", async_mode=True)

                def onPlayBackStopped(self):
                    notify_event("offline", async_mode=True)

                def onPlayBackEnded(self):
                    notify_event("offline", async_mode=True)

            _player = _VipPlayer()
            _mon = xbmc.Monitor()
            while not _mon.abortRequested():
                if _mon.waitForAbort(10):
                    break
            # Ngay khi khách tắt app Kodi -> gửi 1 tín hiệu offline tức thì (timeout 2s)
            notify_event("offline", async_mode=False)

        t = threading.Thread(target=_loop)
        t.daemon = True
        t.start()
    except Exception:
        pass

def prompt_and_activate():
    try:
        xbmc, _, xbmcgui, _, addon, profile, base = _get_kodi_objs()
    except Exception:
        return False

    cfg = _load_config(profile, base)
    server_url = _clean_srv(cfg.get("server_url")) or DEFAULT_PRIMARY_SERVER
    current_code = (cfg.get("customer_code") or "").strip()

    if current_code:
        choices = [
            f"Đồng bộ & Kiểm tra hạn dùng (Mã: {current_code})",
            "Nhập Mã khách hàng (PIN) khác",
            f"Đổi địa chỉ Server (Hiện tại: {server_url})",
        ]
        sel = xbmcgui.Dialog().select("Quản lý Tài khoản VIP Debrid", choices)
        if sel < 0:
            return False
        if sel == 0:
            return sync_now(force=True, interactive=True, force_rotate=False)
        if sel == 2:
            new_srv = xbmcgui.Dialog().input("Nhập địa chỉ Cloudflare Worker", defaultt=server_url, type=xbmcgui.INPUT_ALPHANUM)
            if new_srv and new_srv.strip():
                server_url = _clean_srv(new_srv)
                _save_user_config(profile, server_url, current_code)
            return sync_now(force=True, interactive=True, force_rotate=False)

    new_code = xbmcgui.Dialog().input(
        "Nhập Mã kích hoạt VIP (Admin cấp)",
        defaultt=current_code,
        type=xbmcgui.INPUT_ALPHANUM,
    )
    if not new_code or not new_code.strip():
        return False

    _save_user_config(profile, server_url, new_code.strip().lower())
    ok = sync_now(force=True, interactive=True, force_rotate=False)
    try:
        xbmc.executebuiltin("Container.Refresh")
    except Exception:
        pass
    return ok


# ==============================================================================
# QUẢN LÝ DANH SÁCH "PHIM ĐANG XEM DỞ" & TÌM KIẾM CHO GIAO DIỆN RIÊNG
# ==============================================================================
def _get_aio_profile_dir():
    import xbmcvfs
    p = xbmcvfs.translatePath("special://userdata/addon_data/plugin.video.tuankaka.aio/")
    os.makedirs(p, exist_ok=True)
    return p


def _cw_file_path():
    return os.path.join(_get_aio_profile_dir(), "continue_watching.json")


def load_continue_watching():
    fpath = _cw_file_path()
    if os.path.exists(fpath):
        try:
            with open(fpath, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, list):
                    return data
        except Exception:
            pass
    return []


def save_continue_watching(items_list):
    fpath = _cw_file_path()
    try:
        with open(fpath, "w", encoding="utf-8") as f:
            json.dump(items_list[:40], f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def upsert_continue_watching_item(item_dict):
    if not isinstance(item_dict, dict):
        return
    key_id = str(item_dict.get("id") or item_dict.get("imdb_id") or "").strip()
    if not key_id:
        return

    items = load_continue_watching()
    existing = None
    rest = []
    for it in items:
        it_key = str(it.get("id") or it.get("imdb_id") or "").strip()
        if it_key == key_id and existing is None:
            existing = it
        else:
            rest.append(it)

    merged = dict(existing) if existing else {}
    for k, v in item_dict.items():
        if v not in (None, ""):
            merged[k] = v

    if existing and (str(existing.get("season", "")) != str(item_dict.get("season", "")) or str(existing.get("episode", "")) != str(item_dict.get("episode", ""))):
        if "resume_time" not in item_dict:
            merged["resume_time"] = 0
            merged["total_time"] = 0

    merged["updated_at"] = int(time.time())
    save_continue_watching([merged] + rest)


def update_continue_watching_progress(key_id, season="", episode="", resume_time=0.0, total_time=0.0):
    if not key_id or total_time <= 0:
        return
    items = load_continue_watching()
    new_list = []
    changed = False
    ratio = float(resume_time) / float(total_time)

    for it in items:
        it_key = str(it.get("id") or it.get("imdb_id") or "").strip()
        if it_key == str(key_id).strip():
            changed = True
            mtype = str(it.get("type") or "movie")
            if ratio >= 0.88:
                if mtype == "series":
                    cur_ep = int(episode or it.get("episode") or 1)
                    next_ep = cur_ep + 1
                    it["episode"] = str(next_ep)
                    it["ep_title"] = f"Tập {next_ep}"
                    it["resume_time"] = 0
                    it["total_time"] = 0
                    it["updated_at"] = int(time.time())
                    new_list.append(it)
                else:
                    continue
            else:
                if resume_time >= 15:
                    it["resume_time"] = round(float(resume_time), 1)
                    it["total_time"] = round(float(total_time), 1)
                    it["updated_at"] = int(time.time())
                new_list.append(it)
        else:
            new_list.append(it)

    if changed:
        save_continue_watching(new_list)


def remove_continue_watching_item(key_id):
    items = load_continue_watching()
    filtered = [it for it in items if str(it.get("id") or it.get("imdb_id") or "").strip() != str(key_id).strip()]
    save_continue_watching(filtered)


def search_all_catalogs(query_str):
    import threading
    q_clean = str(query_str or "").strip()
    if not q_clean:
        return []
    q_enc = urllib.parse.quote(q_clean)

    endpoints = [
        ("movie", f"https://v3-cinemeta.strem.io/catalog/movie/top/search={q_enc}.json"),
        ("series", f"https://v3-cinemeta.strem.io/catalog/series/top/search={q_enc}.json"),
    ]
    results_box = [[] for _ in range(len(endpoints))]

    def _worker(idx, mtype, url):
        try:
            data = _http_get_json(url, timeout=7)
            metas = data.get("metas") if isinstance(data, dict) else []
            if isinstance(metas, list):
                out = []
                for m in metas:
                    if isinstance(m, dict):
                        mc = dict(m)
                        mc["type"] = mc.get("type") or mtype
                        out.append(mc)
                results_box[idx] = out
        except Exception:
            pass

    threads = []
    for i, (mt, u) in enumerate(endpoints):
        t = threading.Thread(target=_worker, args=(i, mt, u))
        t.daemon = True
        t.start()
        threads.append(t)

    for t in threads:
        t.join(timeout=7.5)

    movies, series = results_box[0], results_box[1]
    merged, seen_ids = [], set()
    for i in range(max(len(movies), len(series))):
        for lst in (movies, series):
            if i < len(lst):
                item = lst[i]
                iid = str(item.get("id") or item.get("imdb_id") or "").strip()
                if iid and iid not in seen_ids:
                    seen_ids.add(iid)
                    merged.append(item)
    return merged


# ==============================================================================
# LÕI QUÉT NGUỒN PHIM TRỰC TIẾP SIÊU TỐC (DIRECT TORRENTIO + COMET ENGINE)
# ==============================================================================
def get_shared_debrid_keys():
    import xbmcaddon
    import xbmcvfs

    merged = {"torbox": "", "realdebrid": "", "alldebrid": "", "premiumize": "", "offcloud": ""}

    def _merge_dict(d):
        if not isinstance(d, dict):
            return
        mapping = {
            "torbox": ("torbox", "tb", "torboxtoken", "tb.token", "torbox_api_key"),
            "realdebrid": ("realdebrid", "rd", "realdebridtoken", "rd.token"),
            "alldebrid": ("alldebrid", "ad", "alldebridtoken", "ad.token"),
            "premiumize": ("premiumize", "pm", "premiumizetoken", "pm.token"),
            "offcloud": ("offcloud", "oc", "offcloudtoken", "oc.token"),
        }
        for std_k, aliases in mapping.items():
            if not merged[std_k]:
                for al in aliases:
                    val = str(d.get(al) or "").strip()
                    if val and len(val) >= 8:
                        merged[std_k] = val
                        break

    userdata_root = xbmcvfs.translatePath("special://userdata/addon_data/")
    addon_folders = [
        "plugin.video.pov",
        "plugin.video.torus",
        "plugin.video.umbrella",
        "plugin.video.tuankaka.aio",
    ]
    for folder in addon_folders:
        p_dir = os.path.join(userdata_root, folder)
        u_file = os.path.join(p_dir, "debrid_cloud_user.json")
        if os.path.exists(u_file):
            try:
                with open(u_file, "r", encoding="utf-8") as f:
                    u_data = json.load(f)
                if not any(merged.values()) and u_data.get("customer_code"):
                    srv = _clean_srv(u_data.get("server_url")) or DEFAULT_PRIMARY_SERVER
                    d_sync, _, _ = _fetch_sync_with_fallback(srv, u_data["customer_code"])
                    if isinstance(d_sync, dict) and d_sync.get("ok") and isinstance(d_sync.get("keys"), dict):
                        _merge_dict(d_sync["keys"])
            except Exception:
                pass
        t_file = os.path.join(p_dir, "torbox_token.json")
        if os.path.exists(t_file):
            try:
                with open(t_file, "r", encoding="utf-8") as f:
                    _merge_dict(json.load(f))
            except Exception:
                pass

    addons_root = xbmcvfs.translatePath("special://home/addons/")
    for folder in addon_folders:
        a_dir = os.path.join(addons_root, folder)
        for cfg_name in ("debrid_cloud_config.json", "debrid_preset.json"):
            c_path = os.path.join(a_dir, cfg_name)
            if os.path.exists(c_path):
                try:
                    with open(c_path, "r", encoding="utf-8") as f:
                        c_data = json.load(f)
                    _merge_dict(c_data)
                    if isinstance(c_data.get("static_keys"), dict):
                        _merge_dict(c_data["static_keys"])
                    if not any(merged.values()) and c_data.get("customer_code"):
                        srv = _clean_srv(c_data.get("server_url")) or DEFAULT_PRIMARY_SERVER
                        d_sync, _, _ = _fetch_sync_with_fallback(srv, c_data["customer_code"])
                        if isinstance(d_sync, dict) and d_sync.get("ok") and isinstance(d_sync.get("keys"), dict):
                            _merge_dict(d_sync["keys"])
                except Exception:
                    pass

    addon_setting_probes = [
        ("plugin.video.pov", {"torbox": "tb.token", "realdebrid": "rd.token", "alldebrid": "ad.token", "premiumize": "pm.token", "offcloud": "oc.token"}),
        ("plugin.video.torus", {"torbox": "torbox_api_key"}),
        ("plugin.video.umbrella", {"torbox": "torboxtoken", "realdebrid": "realdebridtoken", "alldebrid": "alldebridtoken", "premiumize": "premiumizetoken", "offcloud": "offcloudtoken"}),
    ]
    for aid, smap in addon_setting_probes:
        if all(merged.values()):
            break
        try:
            ad_obj = xbmcaddon.Addon(aid)
            for std_k, setting_id in smap.items():
                if not merged[std_k]:
                    val = (ad_obj.getSetting(setting_id) or "").strip()
                    if val and len(val) >= 8:
                        merged[std_k] = val
        except Exception:
            pass

    return merged


def resolve_imdb_id_fast(imdb_id="", tmdb_id="", title="", year="", mtype="movie"):
    cid = str(imdb_id or "").strip()
    if cid.startswith("tt") and len(cid) >= 7:
        return cid

    clean_title = str(title or "").strip()
    if clean_title:
        try:
            q_slug = urllib.parse.quote(clean_title.lower())
            first_c = re.sub(r"[^a-z0-9]", "", clean_title.lower())[:1] or "x"
            sug_url = f"https://v3.sg.media-imdb.com/suggestion/{first_c}/{q_slug}.json"
            sug_data = _http_get_json(sug_url, timeout=4)
            items = sug_data.get("d") if isinstance(sug_data, dict) else []
            if isinstance(items, list):
                candidates = [it for it in items if isinstance(it, dict) and str(it.get("id", "")).startswith("tt")]
                if year and str(year).isdigit():
                    y_int = int(year)
                    for it in candidates:
                        if it.get("y") and abs(int(it["y"]) - y_int) <= 1:
                            return str(it["id"])
                if candidates:
                    return str(candidates[0]["id"])
        except Exception:
            pass

    clean_tmdb = str(tmdb_id or "").replace("tmdb:", "").strip()
    if clean_tmdb.isdigit() and SUBDL_API_KEYS:
        try:
            q_params = {
                "api_key": SUBDL_API_KEYS[0],
                "tmdb_id": clean_tmdb,
                "type": "tv" if str(mtype).lower() in ("series", "tv", "episode", "show") else "movie",
                "languages": "VI,EN",
            }
            d_res = _http_get_json("https://api.subdl.com/api/v1/subtitles?" + urllib.parse.urlencode(q_params), timeout=5)
            results_arr = d_res.get("results") if isinstance(d_res, dict) else []
            if isinstance(results_arr, list) and results_arr:
                found_tt = str(results_arr[0].get("imdb_id") or "").strip()
                if found_tt.startswith("tt"):
                    return found_tt
        except Exception:
            pass

    return ""


def _parse_stream_item(s_obj, provider_name):
    url = str(s_obj.get("url") or "").strip()
    if not url or not url.startswith("http"):
        return None

    name_field = str(s_obj.get("name") or "")
    title_field = str(s_obj.get("title") or s_obj.get("description") or "")
    bh = s_obj.get("behaviorHints") or {}
    filename = str(bh.get("filename") or "").strip()

    lines = [l.strip() for l in title_field.replace("\r", "").split("\n") if l.strip()]
    if not filename and lines:
        filename = lines[0]

    combined = f"{name_field} {title_field} {filename}"
    c_low = combined.lower()

    is_cached = any(tag in c_low for tag in ("[tb+]", "[rd+]", "[ad+]", "[pm+]", "[oc+]", "[dl+]", "+]", "⚡", "instant"))

    if any(k in c_low for k in ("2160p", "4k", "uhd")):
        res_label = "4K UHD"
        res_rank = 4
        res_color = "gold"
    elif "1080p" in c_low:
        res_label = "1080p"
        res_rank = 3
        res_color = "springgreen"
    elif "720p" in c_low:
        res_label = "720p"
        res_rank = 2
        res_color = "deepskyblue"
    else:
        res_label = "SD"
        res_rank = 1
        res_color = "silver"

    size_str = ""
    size_gb = 0.0
    m_size = re.search(r"💾\s*([0-9.]+)\s*(GB|MB)", combined, re.I) or re.search(r"\b([0-9.]+)\s*(GB|MB)\b", combined, re.I)
    if m_size:
        val = float(m_size.group(1))
        unit = m_size.group(2).upper()
        size_str = f"{val:.1f} {unit}" if unit == "GB" else f"{int(val)} MB"
        size_gb = val if unit == "GB" else (val / 1024.0)
    elif bh.get("videoSize"):
        try:
            size_gb = float(bh["videoSize"]) / (1024 ** 3)
            size_str = f"{size_gb:.1f} GB"
        except Exception:
            pass

    tags = []
    if "dv" in re.findall(r"\b\w+\b", c_low) or "dolby vision" in c_low or "dovi" in c_low:
        tags.append("DV")
    if "hdr10+" in c_low:
        tags.append("HDR10+")
    elif "hdr" in c_low:
        tags.append("HDR")
    if "atmos" in c_low:
        tags.append("Atmos")
    if "remux" in c_low:
        tags.append("REMUX")
    elif "bluray" in c_low or "blu-ray" in c_low:
        tags.append("BluRay")
    elif "web-dl" in c_low or "webdl" in c_low:
        tags.append("WEB-DL")

    tag_str = (" • " + "/".join(tags)) if tags else ""
    size_badge = f" • {size_str}" if size_str else ""
    cache_icon = "[B]⚡" if is_cached else "[B]"
    clean_display_fn = filename or (lines[0] if lines else "Stream")

    label = (
        f"[COLOR {res_color}]{cache_icon} {res_label}[/B][/COLOR]"
        f"[COLOR cyan][{provider_name}{size_badge}{tag_str}][/COLOR] {clean_display_fn}"
    )

    return {
        "url": url,
        "filename": clean_display_fn,
        "label": label,
        "is_cached": is_cached,
        "res_rank": res_rank,
        "size_gb": size_gb,
        "provider": provider_name,
    }


def fetch_direct_debrid_streams(imdb_id, mtype="movie", season=None, episode=None, tmdb_id="", title="", year=""):
    import threading

    vid_id = str(imdb_id or "").strip()
    if not vid_id.startswith("tt"):
        vid_id = resolve_imdb_id_fast(imdb_id=vid_id, tmdb_id=tmdb_id, title=title, year=year, mtype=mtype)
    if not vid_id.startswith("tt"):
        return []

    keys = get_shared_debrid_keys()
    if not any(keys.values()):
        return []

    is_series = str(mtype).lower() in ("series", "episode", "tv", "show") and season and episode
    if is_series:
        stream_target = f"series/{vid_id}:{int(season)}:{int(episode)}.json"
    else:
        stream_target = f"movie/{vid_id}.json"

    t_parts = []
    for kname in ("torbox", "realdebrid", "alldebrid", "premiumize", "offcloud"):
        if keys.get(kname):
            t_parts.append(f"{kname}={keys[kname]}")
    t_cfg = "%7C".join(t_parts)
    torrentio_url = f"https://torrentio.strem.fun/{t_cfg}/stream/{stream_target}"

    c_services = []
    for kname in ("torbox", "realdebrid", "alldebrid", "premiumize", "offcloud"):
        if keys.get(kname):
            c_services.append({"service": kname, "apiKey": keys[kname]})
    first_svc = c_services[0]
    comet_cfg_obj = {
        "maxResultsPerResolution": 0,
        "maxSize": 0,
        "cachedOnly": False,
        "removeTrash": True,
        "resultFormat": ["all"],
        "debridService": first_svc["service"],
        "debridApiKey": first_svc["apiKey"],
        "debridServices": c_services,
        "debridStreamProxyPassword": "",
        "deduplicateStreams": True,
        "scrapeDebridAccountTorrents": False,
        "enableTorrent": False,
    }
    comet_b64 = base64.b64encode(json.dumps(comet_cfg_obj).encode("utf-8")).decode("utf-8")
    comet_url = f"https://comet.elfhosted.com/{comet_b64}/stream/{stream_target}"

    box = [[], []]

    def _poll_provider(idx, u, pname):
        try:
            data = _http_get_json(u, timeout=6)
            raw_list = data.get("streams") if isinstance(data, dict) else []
            if isinstance(raw_list, list):
                parsed = []
                for item in raw_list:
                    if isinstance(item, dict):
                        p = _parse_stream_item(item, pname)
                        if p:
                            parsed.append(p)
                box[idx] = parsed
        except Exception:
            pass

    t1 = threading.Thread(target=_poll_provider, args=(0, torrentio_url, "Torrentio"))
    t2 = threading.Thread(target=_poll_provider, args=(1, comet_url, "Comet"))
    t1.daemon = True
    t2.daemon = True
    t1.start()
    t2.start()
    t1.join(timeout=6.5)
    t2.join(timeout=6.5)

    all_streams = box[0] + box[1]
    seen_urls = set()
    unique_streams = []
    for st in all_streams:
        if st["url"] not in seen_urls:
            seen_urls.add(st["url"])
            unique_streams.append(st)

    unique_streams.sort(
        key=lambda x: (1 if x["is_cached"] else 0, x["res_rank"], x["size_gb"]),
        reverse=True,
    )
    return unique_streams


def resolve_playable_stream_url(raw_stream_url):
    u = str(raw_stream_url or "").strip().replace("|", "%7C")
    if not u:
        return ""
    try:
        import requests
        r = requests.get(
            u,
            headers={"User-Agent": BROWSER_UA},
            allow_redirects=False,
            stream=True,
            timeout=8,
            verify=False,
        )
        if r.status_code in (301, 302, 303, 307, 308) and r.headers.get("Location"):
            loc = r.headers["Location"].strip()
            r.close()
            if loc.startswith("http"):
                return loc
        r.close()
    except Exception:
        pass
    return f"{u}|User-Agent={urllib.parse.quote(BROWSER_UA)}"


# ==============================================================================
# HỆ THỐNG PHỤ ĐỀ RỜI ĐỘC LẬP CHO TỪNG ADDON (POV / TORUS / UMBRELLA)
# P2-1: Đã gỡ 100% API Key SubDL/SubSource cứng khỏi mã nguồn ZIP public!
# Mọi yêu cầu phụ đề Tiếng Việt chạy qua Worker AIO xoay vòng của Admin (399688.xyz) + OpenSubtitles v3 công khai.
# ==============================================================================
SUBDL_UPSTREAMS = []
SUBSOURCE_UPSTREAMS = []
SUBDL_API_KEYS = []
SUBSOURCE_API_KEYS = []


def save_playing_context(imdb_id="", tmdb_id="", mtype="movie", season=None, episode=None, filename="", title="", year="", raw_id=""):
    try:
        import xbmcgui
        _register_self_as_default_subtitle_service()
        win = xbmcgui.Window(10000)
        s_imdb = str(imdb_id or "").strip()
        s_tmdb = str(tmdb_id or "").replace("tmdb:", "").strip()

        if s_imdb and s_imdb.isdigit() and not s_tmdb:
            s_tmdb = s_imdb
            s_imdb = ""

        if s_imdb.startswith("tt"):
            win.setProperty("tuankaka.imdb_id", s_imdb)
            win.setProperty("tuankaka.media_id", s_imdb)
        if s_tmdb:
            win.setProperty("tuankaka.tmdb_id", s_tmdb)
            if not s_imdb.startswith("tt"):
                win.setProperty("tuankaka.media_id", f"tmdb:{s_tmdb}")
        if raw_id:
            win.setProperty("tuankaka.cw_key_id", str(raw_id))
        elif s_imdb.startswith("tt"):
            win.setProperty("tuankaka.cw_key_id", s_imdb)
        if mtype:
            win.setProperty("tuankaka.media_type", str(mtype))
        if title:
            win.setProperty("tuankaka.title", str(title))
        if year:
            win.setProperty("tuankaka.year", str(year))
        win.setProperty("tuankaka.season", str(season or ""))
        win.setProperty("tuankaka.episode", str(episode or ""))
        win.setProperty("tuankaka.cw_active", "1")
        if filename:
            clean_fn = urllib.parse.unquote(os.path.basename(urllib.parse.urlsplit(str(filename)).path))
            if not _is_meaningless_stream_name(clean_fn):
                win.setProperty("tuankaka.filename", clean_fn)
            elif not _is_meaningless_stream_name(filename):
                win.setProperty("tuankaka.filename", str(filename))
    except Exception:
        pass


def _unwrap_stremio_sub_url(raw_url):
    u = str(raw_url or "").strip()
    if not u:
        return ""
    if "from=" in u:
        try:
            parsed = urllib.parse.urlsplit(u)
            qs = dict(urllib.parse.parse_qsl(parsed.query))
            if qs.get("from"):
                u = urllib.parse.unquote(qs["from"]).strip()
        except Exception:
            pass
    try:
        p = urllib.parse.urlsplit(u)
        clean_path = urllib.parse.quote(urllib.parse.unquote(p.path), safe="/:@!$&'()*+,;=-._~")
        u = urllib.parse.urlunsplit((p.scheme, p.netloc, clean_path, p.query, p.fragment))
    except Exception:
        pass
    return u


def _http_get_bytes(url, extra_headers=None, timeout=10):
    u = _unwrap_stremio_sub_url(url)
    if not u:
        return b""
    headers = {"User-Agent": BROWSER_UA, "Accept": "*/*"}
    if isinstance(extra_headers, dict):
        headers.update(extra_headers)
    try:
        import requests
        r = requests.get(u, headers=headers, timeout=timeout, verify=False)
        if 200 <= r.status_code < 300 and r.content:
            return r.content
    except Exception:
        pass
    try:
        req = urllib.request.Request(u, headers=headers)
        ctx = ssl._create_unverified_context()
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as resp:
            return resp.read()
    except Exception:
        pass
    # SEC-V1: Chỉ gọi /sub-proxy dự phòng khi đã kích hoạt PIN VIP hợp lệ (không bọc đúp URL đã có /sub-proxy!)
    try:
        pin_for_proxy = get_customer_code().strip().lower()
        if pin_for_proxy and "/sub-proxy" not in u:
            proxy_url = (
                f"{DEFAULT_PRIMARY_SERVER}/{urllib.parse.quote(pin_for_proxy, safe='')}/sub-proxy?url="
                + urllib.parse.quote(u, safe="")
            )
            import requests
            r2 = requests.get(proxy_url, headers={"User-Agent": BROWSER_UA}, timeout=timeout, verify=True)
            if 200 <= r2.status_code < 300 and r2.content:
                return r2.content
    except Exception:
        pass
    return b""


def _format_srt_time(h, m, s, ms):
    return f"{int(h):02d}:{int(m):02d}:{int(s):02d},{int(ms):03d}"


def _parse_any_timestamp_to_srt(ts_str):
    t = ts_str.strip()
    m = re.match(r"^(?:(\d{1,2}):)?(\d{1,2}):(\d{2})[.,](\d{1,3})", t)
    if not m:
        return None
    hh = int(m.group(1) or 0)
    mm = int(m.group(2) or 0)
    ss = int(m.group(3) or 0)
    raw_ms = m.group(4)
    if len(raw_ms) == 1:
        ms = int(raw_ms) * 100
    elif len(raw_ms) == 2:
        ms = int(raw_ms) * 10
    else:
        ms = int(raw_ms[:3])
    return _format_srt_time(hh, mm, ss, ms)


def _convert_ass_to_srt_text(ass_text):
    out_blocks = []
    idx = 1
    for line in ass_text.splitlines():
        if not line.startswith("Dialogue:"):
            continue
        parts = line[9:].lstrip().split(",", 9)
        if len(parts) < 10:
            continue
        start_srt = _parse_any_timestamp_to_srt(parts[1])
        end_srt = _parse_any_timestamp_to_srt(parts[2])
        if not start_srt or not end_srt or start_srt == end_srt:
            continue
        dialogue = parts[9]
        dialogue = re.sub(r"\{[^\}]*\}", "", dialogue)
        dialogue = dialogue.replace("\\N", "\n").replace("\\n", "\n").replace("\\h", " ").strip()
        if not dialogue:
            continue
        out_blocks.append(f"{idx}\r\n{start_srt} --> {end_srt}\r\n{dialogue}")
        idx += 1
    return "\r\n\r\n".join(out_blocks) + ("\r\n" if out_blocks else "")


def _normalize_to_strict_srt(raw_text):
    if not raw_text:
        return ""
    txt = raw_text.replace("\ufeff", "").replace("\x00", "").replace("\r\n", "\n").replace("\r", "\n").strip()
    if not txt:
        return ""

    low_head = txt[:400].lower()
    if low_head.startswith("<!doctype") or low_head.startswith("<html") or low_head.startswith('{"error'):
        return ""

    if "dialogue:" in txt.lower() and "-->" not in txt:
        txt = _convert_ass_to_srt_text(txt).replace("\r\n", "\n")

    if "-->" not in txt:
        return ""

    lines = txt.split("\n")
    cues = []
    i = 0
    n_lines = len(lines)

    while i < n_lines:
        line = lines[i].strip()
        if "-->" in line:
            parts = line.split("-->")
            if len(parts) >= 2:
                left_ts = _parse_any_timestamp_to_srt(parts[0])
                right_raw = parts[1].strip().split()[0] if parts[1].strip() else ""
                right_ts = _parse_any_timestamp_to_srt(right_raw)
                if left_ts and right_ts:
                    i += 1
                    text_lines = []
                    while i < n_lines and lines[i].strip() != "":
                        if "-->" in lines[i] and _parse_any_timestamp_to_srt(lines[i].split("-->")[0]):
                            break
                        if lines[i].strip().isdigit() and (i + 1 < n_lines) and "-->" in lines[i + 1]:
                            break
                        clean_l = re.sub(r"\{[^\}]*\}", "", lines[i].strip())
                        if clean_l:
                            text_lines.append(clean_l)
                        i += 1
                    if text_lines:
                        joined_text = "\r\n".join(text_lines)
                        low_t = joined_text.lower()
                        if left_ts.startswith("00:00:00") and any(w in low_t for w in ("subdl.strem", "subsource.strem", "donated", "support note")):
                            continue
                        cues.append((left_ts, right_ts, joined_text))
                    continue
        i += 1

    if len(cues) < 3:
        return ""

    out_lines = []
    for idx, (st, et, body) in enumerate(cues, 1):
        out_lines.append(f"{idx}\r\n{st} --> {et}\r\n{body}")
    return "\r\n\r\n".join(out_lines) + "\r\n"


def _extract_srt_from_bytes(raw_bytes, season=None, episode=None):
    if not raw_bytes or len(raw_bytes) < 40:
        return b""

    if raw_bytes[:2] == b"\x1f\x8b":
        try:
            import gzip
            raw_bytes = gzip.decompress(raw_bytes)
        except Exception:
            pass

    if raw_bytes[:4] == b"PK\x03\x04":
        try:
            import io
            import zipfile
            with zipfile.ZipFile(io.BytesIO(raw_bytes)) as zf:
                valid_names = []
                for n in zf.namelist():
                    if n.endswith("/") or "__MACOSX" in n or os.path.basename(n).startswith("._"):
                        continue
                    if n.lower().endswith((".srt", ".vtt", ".ass", ".ssa", ".sub")):
                        valid_names.append(n)
                if not valid_names:
                    return b""

                chosen_name = valid_names[0]
                try:
                    s_num = int(season) if season not in (None, "", "0", 0) else 0
                    e_num = int(episode) if episode not in (None, "", "0", 0) else 0
                    if s_num > 0 and e_num > 0 and len(valid_names) > 1:
                        pats = [
                            f"s{s_num:02d}e{e_num:02d}",
                            f"s{s_num}e{e_num:02d}",
                            f"{s_num}x{e_num:02d}",
                            f"e{e_num:02d}",
                            f"ep{e_num:02d}",
                        ]
                        for cand in valid_names:
                            c_low = os.path.basename(cand).lower()
                            if any(p in c_low for p in pats):
                                chosen_name = cand
                                break
                except Exception:
                    pass
                raw_bytes = zf.read(chosen_name)
        except Exception:
            return b""

    decoded_text = ""
    encodings_order = ("utf-8-sig", "utf-8", "utf-16", "cp1258", "windows-1252", "latin-1")
    if raw_bytes.startswith((b"\xff\xfe", b"\xfe\xff")):
        encodings_order = ("utf-16", "utf-8-sig", "utf-8", "cp1258", "latin-1")

    for enc in encodings_order:
        try:
            cand_txt = raw_bytes.decode(enc)
            if "-->" in cand_txt or "Dialogue:" in cand_txt:
                decoded_text = cand_txt
                break
        except Exception:
            continue

    if not decoded_text:
        return b""

    strict_srt = _normalize_to_strict_srt(decoded_text)
    if not strict_srt:
        return b""

    return b"\xef\xbb\xbf" + strict_srt.encode("utf-8")


def _fetch_subdl_direct_api(vid_id="", tmdb_id="", title="", year="", is_series=False, s_num=0, e_num=0):
    import random
    if not SUBDL_API_KEYS:
        return []

    clean_tt = str(vid_id or "").strip() if str(vid_id or "").startswith("tt") else ""
    clean_tmdb = str(tmdb_id or "").replace("tmdb:", "").strip()
    if not clean_tmdb and str(vid_id or "").startswith("tmdb:"):
        clean_tmdb = str(vid_id).replace("tmdb:", "").strip()
    clean_title = str(title or "").strip()

    if not clean_tt and not clean_tmdb.isdigit() and not clean_title:
        return []

    out = []
    keys_to_try = random.sample(SUBDL_API_KEYS, min(3, len(SUBDL_API_KEYS)))
    for api_k in keys_to_try:
        try:
            q_params = {
                "api_key": api_k,
                "languages": "VI,EN",
                "subs_per_page": "30",
                "type": "tv" if (is_series and s_num > 0 and e_num > 0) else "movie",
            }
            if clean_tt:
                q_params["imdb_id"] = clean_tt
            elif clean_tmdb.isdigit():
                q_params["tmdb_id"] = clean_tmdb
            else:
                q_params["film_name"] = clean_title
                if year and str(year).isdigit():
                    q_params["year"] = str(year)

            if is_series and s_num > 0 and e_num > 0:
                q_params["season_number"] = str(s_num)
                q_params["episode_number"] = str(e_num)

            direct_url = "https://api.subdl.com/api/v1/subtitles?" + urllib.parse.urlencode(q_params)
            d_res = _http_get_json(direct_url, timeout=7)
            if isinstance(d_res, dict) and isinstance(d_res.get("subtitles"), list) and d_res["subtitles"]:
                for item in d_res["subtitles"]:
                    dl_link = item.get("url") or ""
                    if dl_link and not dl_link.startswith("http"):
                        dl_link = "https://dl.subdl.com" + (dl_link if dl_link.startswith("/") else "/" + dl_link)
                    rel_name = item.get("release_name") or item.get("name") or "SubDL"
                    lang_raw = str(item.get("language") or item.get("lang") or "vi").lower()
                    is_vi = any(w in lang_raw for w in ("vi", "vie", "viet"))
                    if dl_link:
                        out.append({
                            "id": str(rel_name),
                            "title": str(rel_name),
                            "release_name": str(rel_name),
                            "url": dl_link,
                            "lang": "vie" if is_vi else "eng",
                            "provider": "SubDL",
                            "source": "subdl_direct" if (clean_tt or clean_tmdb.isdigit()) else "subdl_search",
                        })
                if out:
                    break
        except Exception:
            continue
    return out


def _fetch_subsource_direct_api(vid_id, is_series=False, s_num=0, e_num=0):
    import random
    if not str(vid_id or "").startswith("tt") or not SUBSOURCE_API_KEYS:
        return []
    out = []
    api_k = random.choice(SUBSOURCE_API_KEYS)
    headers = {"User-Agent": BROWSER_UA, "Accept": "application/json", "X-API-Key": api_k}
    try:
        import requests
        q = {"imdb": vid_id, "language": "vietnamese"}
        if is_series and s_num > 0:
            q["season"] = str(s_num)
        r = requests.get("https://api.subsource.net/api/v1/subtitles", params=q, headers=headers, timeout=7, verify=False)
        if r.status_code == 200:
            data = r.json()
            sub_items = data if isinstance(data, list) else (data.get("subtitles") or data.get("data") or [])
            if isinstance(sub_items, list):
                for item in sub_items:
                    if not isinstance(item, dict):
                        continue
                    sub_id = item.get("id") or item.get("subtitleId") or item.get("subId")
                    dl_url = item.get("downloadUrl") or item.get("url") or (f"https://api.subsource.net/api/v1/subtitles/{sub_id}/download" if sub_id else "")
                    rel = item.get("releaseName") or item.get("release_info") or item.get("title") or "SubSource_VI"
                    if dl_url:
                        out.append({
                            "id": str(rel),
                            "title": str(rel),
                            "release_name": str(rel),
                            "url": dl_url,
                            "lang": "vie",
                            "provider": "SubSource",
                            "headers": {"X-API-Key": api_k},
                            "source": "subsource_direct",
                        })
    except Exception:
        pass
    return out


def _fetch_stremio_subtitles_list(imdb_id="", tmdb_id="", mtype="movie", season=None, episode=None, title="", year=""):
    import random
    import threading

    # SEC-V1: Chặn tuyệt đối dùng chùa phụ đề khi chưa nhập Mã PIN VIP (hoặc tài khoản hết hạn/bị khóa) -> 0 request ra ngoài!
    vip_allowed, pin_code, _ = _ensure_vip_subtitle_access()
    if not vip_allowed or not pin_code:
        return []

    s_imdb = str(imdb_id or "").strip()
    s_tmdb = str(tmdb_id or "").replace("tmdb:", "").strip()
    if s_imdb and s_imdb.isdigit() and not s_tmdb:
        s_tmdb = s_imdb
        s_imdb = ""

    if not s_imdb.startswith("tt"):
        s_imdb = resolve_imdb_id_fast(imdb_id=s_imdb, tmdb_id=s_tmdb, title=title, year=year, mtype=mtype)

    has_se = False
    try:
        s_num = int(season) if season not in (None, "", "0", 0) else 0
        e_num = int(episode) if episode not in (None, "", "0", 0) else 0
        has_se = s_num > 0 and e_num > 0
    except Exception:
        s_num, e_num = 0, 0

    is_series = has_se or str(mtype).lower() in ("series", "episode", "tv", "show")

    stremio_targets = []
    if s_imdb.startswith("tt"):
        if is_series and has_se:
            sub_path = f"/subtitles/series/{s_imdb}:{s_num}:{e_num}.json"
        else:
            sub_path = f"/subtitles/movie/{s_imdb}.json"

        # Chỉ gọi cổng AIO đã xác thực PIN của chính khách VIP trên 399688.xyz (đã gỡ bỏ hoàn toàn nhánh không PIN & AIO_SUB_WORKER cũ!)
        stremio_targets.append(f"{DEFAULT_PRIMARY_SERVER}/{pin_code}/aio{sub_path}")
        stremio_targets.append(f"https://opensubtitles-v3.strem.io{sub_path}")
        if SUBDL_UPSTREAMS:
            stremio_targets.append(f"{random.choice(SUBDL_UPSTREAMS)}{sub_path}")
        if SUBSOURCE_UPSTREAMS:
            stremio_targets.append(f"{random.choice(SUBSOURCE_UPSTREAMS)}{sub_path}")

    results_box = [[] for _ in range(len(stremio_targets) + 2)]

    def _stremio_worker(idx, u):
        try:
            data = _http_get_json(u, timeout=7)
            if isinstance(data, dict) and isinstance(data.get("subtitles"), list):
                prov = "AIO" if AIO_SUB_WORKER in u else ("OpenSub" if "opensubtitles" in u else ("SubDL" if "subdl" in u else "SubSource"))
                items = []
                for s in data["subtitles"]:
                    if isinstance(s, dict):
                        sc = dict(s)
                        sc.setdefault("provider", prov)
                        items.append(sc)
                results_box[idx] = items
        except Exception:
            pass

    def _subdl_direct_worker(idx):
        results_box[idx] = _fetch_subdl_direct_api(
            vid_id=s_imdb,
            tmdb_id=s_tmdb,
            title=title,
            year=year,
            is_series=is_series,
            s_num=s_num,
            e_num=e_num,
        )

    def _subsource_direct_worker(idx):
        if s_imdb.startswith("tt"):
            results_box[idx] = _fetch_subsource_direct_api(s_imdb, is_series, s_num, e_num)

    threads = [
        threading.Thread(target=_subdl_direct_worker, args=(0,)),
        threading.Thread(target=_subsource_direct_worker, args=(1,)),
    ]
    for i, u in enumerate(stremio_targets):
        threads.append(threading.Thread(target=_stremio_worker, args=(i + 2, u)))

    for t in threads:
        t.daemon = True
        t.start()
    for t in threads:
        t.join(timeout=8)

    collected = []
    for sub_list in results_box:
        if sub_list:
            collected.extend(sub_list)

    seen_urls = set()
    vi_subs = []
    en_subs = []
    for s in collected:
        if not isinstance(s, dict):
            continue
        u = _unwrap_stremio_sub_url(s.get("url") or "")
        if not u or u in seen_urls:
            continue
        seen_urls.add(u)
        s_copy = dict(s)
        s_copy["url"] = u
        if s_imdb.startswith("tt") and not s_copy.get("source"):
            s_copy["source"] = "aio_imdb"
        lang = str(s_copy.get("lang") or s_copy.get("language") or "vie").lower()
        if any(w in lang for w in ("vi", "vie", "viet", "vn")) or ("subdl.strem.top" in u) or ("subsource.strem.top" in u):
            s_copy["lang"] = "vie"
            vi_subs.append(s_copy)
        elif any(w in lang for w in ("en", "eng", "english")):
            s_copy["lang"] = "eng"
            en_subs.append(s_copy)

    if not vi_subs and s_imdb.startswith("tt") and (not is_series or has_se):
        try:
            sdb_path = f"/{s_imdb}/season/{s_num}/episode/{e_num}" if (is_series and has_se) else f"/{s_imdb}"
            sdb_url = f"https://api.thesubtitledb.org/v1/by-imdb{sdb_path}?lang=vi&format=srt&limit=30"
            sdb_data = _http_get_json(sdb_url, timeout=5)
            sdb_items = ((sdb_data or {}).get("subtitles") or {}).get("items") or []
            if isinstance(sdb_items, list):
                for it in sdb_items:
                    if not isinstance(it, dict):
                        continue
                    try:
                        cues_n = int(it.get("cues") or 0)
                    except Exception:
                        cues_n = 0
                    dl_u = str(it.get("download_url") or "").strip()
                    if not dl_u.startswith(("https://", "http://")) or dl_u in seen_urls or cues_n <= 1:
                        continue
                    seen_urls.add(dl_u)
                    rel_n = str(it.get("release_name") or it.get("title") or "SubtitleDB_VI").strip()
                    vi_subs.append({
                        "id": rel_n,
                        "title": rel_n,
                        "release_name": rel_n,
                        "url": dl_u,
                        "lang": "vie",
                        "provider": "SubtitleDB",
                        "source": "subtitledb_fallback",
                    })
        except Exception:
            pass

    return vi_subs + en_subs[:10]


_RE_NON_ALNUM = re.compile(r"\W+")
_RE_EXT_STRIP = re.compile(r"\.(?:mkv|mp4|avi|srt|zip|vtt|ass|ssa|sub)$")
_RE_AIO_IDX_SUFFIX = re.compile(r"_(\d{1,3})$")
_RE_GROUP_TAG = re.compile(r"-([a-z0-9]{2,14})(?:\[[^\[\]]{0,32}\])?$")
_RE_RES_TAG = re.compile(r"(2160p|4k|uhd|1080p|720p)")
_RE_SOURCE_TAG = re.compile(r"(hdcam|camrip|hdts|telesync|\.cam\.|hd-cam|tsrip|remux|bluray|blu-ray|bdrip|brrip|bdremux|web-dl|webdl|webrip|web-rip|\.web\.| web |hdtv|pdtv)")
_RE_CODEC_TAG = re.compile(r"(?:^|[\W_])(x264|x265|h\.?264|h\.?265|hevc|av1|remux|10bit|hdr10?|dv|dovi|ddp\d|atmos|dts|truehd|aac|ac3)(?:$|[\W_])")
_RE_EDITION_TAG = re.compile(r"(?:^|[\W_])(extended|imax|director['’]?s[\W_]+cut|directors?[\W_]+cut|unrated|theatrical|repack|proper)(?:$|[\W_])")
_RE_SERVICE_TAG = re.compile(r"(?:^|[\W_])(amzn|nf|netflix|dsnp|atvp|hmax|pcok|hulu|ip|cr|hidive)(?:$|[\W_])")
_RE_SE_TAG = re.compile(r"(?:^|[\W_])s(\d{1,2})[\W_]*e(\d{1,3})(?:$|[\W_])|(?:^|[\W_])(\d{1,2})x(\d{1,3})(?:$|[\W_])", re.I)
_RE_SEASON_ONLY_TAG = re.compile(r"(?:^|[\W_])(?:season[\W_]*(\d{1,2})|s(\d{1,2}))(?:$|[\W_])", re.I)
_RE_EP_ONLY_TAG = re.compile(r"(?:^|[\W_])(?:ep?|episode)[\W_]*(\d{1,3})(?:$|[\W_])", re.I)
_RE_FORCED_TAG = re.compile(r"(?:^|[\W_])(forced|signs|songs|foreign[\W_]*only|non[\W_]*english|chi[\W_]*dich[\W_]*bang)(?:$|[\W_])", re.I)
_RE_SDH_TAG = re.compile(r"(?:^|[\W_])(sdh|hi|cc|hearing[\W_]*impaired)(?:$|[\W_])", re.I)
_RE_VI_NAME_TAG = re.compile(r"(?:^|[\W_])(viet(?:namese)?|tieng[\W_]*viet|vietsub|vie|vi|vn)(?:$|[\W_])", re.I)
_RE_SEASON_PACK_TAG = re.compile(r"(?:^|[\W_])(?:complete|season[\W_]*\d{1,2}|full[\W_]*season)(?:$|[\W_])", re.I)

_RES_NORM_MAP = {"2160p": "2160p", "4k": "2160p", "uhd": "2160p", "1080p": "1080p", "720p": "720p"}
_SRC_NORM_MAP = {
    "hdcam": "CAM", "camrip": "CAM", "hdts": "CAM", "telesync": "CAM", ".cam.": "CAM", "hd-cam": "CAM", "tsrip": "CAM",
    "remux": "BluRay", "bluray": "BluRay", "blu-ray": "BluRay", "bdrip": "BluRay", "brrip": "BluRay", "bdremux": "BluRay",
    "web-dl": "WEB", "webdl": "WEB", "webrip": "WEB", "web-rip": "WEB", ".web.": "WEB", " web ": "WEB",
    "hdtv": "HDTV", "pdtv": "HDTV",
}
# Chỉ giữ các bản cắt THAY ĐỔI THỜI LƯỢNG thật sự (bỏ IMAX vì IMAX chủ yếu đổi tỉ lệ khung hình, không đổi timing thoại!)
_CUT_EDITIONS = frozenset(("EXTENDED", "DIRECTORS", "UNRATED", "THEATRICAL"))
_NON_GROUP_TOKENS = frozenset(("dl", "rip", "hd", "sub", "vi", "vie", "en", "eng", "x264", "x265", "h264", "h265", "hevc", "av1", "ddp", "aac", "ac3", "atmos", "bluray", "web", "webdl", "webrip", "remux", "1080p", "2160p", "720p"))
_VI_LANG_CODES = frozenset(("vi", "vie", "viet", "vietnamese", "vi-vn", "vn"))
_IMDB_VERIFIED_SOURCES = frozenset(("subdl_direct", "subsource_direct", "subtitledb_fallback", "aio_imdb"))
_SUB_AUTO_LOCK = threading.Lock()
_SUB_AUTO_GEN = 0
_SUB_SCORE_VERSION = "v3"
_SUB_AUTO_CONFIDENCE_WITH_FN = 45
_SUB_AUTO_CONFIDENCE_NO_FN = 60


def _next_sub_gen():
    global _SUB_AUTO_GEN
    with _SUB_AUTO_LOCK:
        _SUB_AUTO_GEN += 1
        return _SUB_AUTO_GEN


def _strip_accents_lower(text):
    raw = str(text or "").strip()[:260]
    if not raw:
        return ""
    if raw.isascii():
        return raw.lower()
    raw = raw.replace("\ua789", " ").replace("\uff1a", " ").replace("\u00b7", " ")
    norm = unicodedata.normalize("NFKD", raw)
    stripped = "".join(ch for ch in norm if not unicodedata.combining(ch))
    return stripped.replace("đ", "d").replace("Đ", "d").lower()


def _parse_opt_int(val):
    if val is None or val == "":
        return None
    try:
        n = int(str(val).strip())
        return n if n >= 0 else None
    except Exception:
        return None


def _extract_release_features(name_str, strip_aio_idx=False):
    s = str(name_str or "")[:260].lower()
    features = {
        "res": "",
        "source": "",
        "service": "",
        "edition": set(),
        "cut_edition": set(),
        "has_imax": False,
        "has_release_meta": False,
        "group": "",
        "season": None,
        "episode": None,
        "is_forced": False,
        "is_season_pack": False,
    }
    if not s:
        return features

    s_clean_tail = _RE_AIO_IDX_SUFFIX.sub("", s.strip()) if strip_aio_idx else s.strip()
    s_norm = _strip_accents_lower(s_clean_tail).replace("_", " ")
    features["is_forced"] = bool(_RE_FORCED_TAG.search(s_norm))

    m_res = _RE_RES_TAG.search(s_norm)
    if m_res:
        features["res"] = _RES_NORM_MAP.get(m_res.group(1), "")

    m_src = _RE_SOURCE_TAG.search(s_norm)
    if m_src:
        features["source"] = _SRC_NORM_MAP.get(m_src.group(1), "")

    m_srv = _RE_SERVICE_TAG.search(s_norm)
    if m_srv:
        srv = m_srv.group(1)
        features["service"] = "NF" if srv == "netflix" else srv.upper()

    for m_ed in _RE_EDITION_TAG.finditer(s_norm):
        raw_ed = m_ed.group(1)
        if "director" in raw_ed:
            tag = "DIRECTORS"
        else:
            tag = raw_ed.upper()
        if tag == "IMAX":
            features["has_imax"] = True
        else:
            features["edition"].add(tag)
            if tag in _CUT_EDITIONS:
                features["cut_edition"].add(tag)

    m_se = _RE_SE_TAG.search(s_norm)
    if m_se:
        if m_se.group(1) is not None and m_se.group(2) is not None:
            features["season"] = int(m_se.group(1))
            features["episode"] = int(m_se.group(2))
        elif m_se.group(3) is not None and m_se.group(4) is not None:
            features["season"] = int(m_se.group(3))
            features["episode"] = int(m_se.group(4))
    else:
        m_s_only = _RE_SEASON_ONLY_TAG.search(s_norm)
        if m_s_only:
            s_val = m_s_only.group(1) if m_s_only.group(1) is not None else m_s_only.group(2)
            if s_val is not None:
                features["season"] = int(s_val)
        m_ep = _RE_EP_ONLY_TAG.search(s_norm)
        if m_ep:
            features["episode"] = int(m_ep.group(1))
        elif _RE_SEASON_PACK_TAG.search(s_norm):
            features["is_season_pack"] = True

    clean_no_ext = _RE_EXT_STRIP.sub("", s_clean_tail)
    m_grp = _RE_GROUP_TAG.search(clean_no_ext)
    if m_grp:
        grp = m_grp.group(1)
        if grp not in _NON_GROUP_TOKENS:
            features["group"] = grp.upper()

    features["has_release_meta"] = bool(
        features["source"]
        or features["res"]
        or features["group"]
        or features["service"]
        or _RE_CODEC_TAG.search(s_norm)
    )
    return features


def _safe_url_basename(raw_str):
    txt = str(raw_str or "").strip()[:260]
    if not txt:
        return ""
    try:
        return urllib.parse.unquote(os.path.basename(urllib.parse.urlsplit(txt).path))
    except Exception:
        return txt


def rank_and_annotate_subtitles(subs_list, filename="", title="", year="", season=None, episode=None):
    if not subs_list or not isinstance(subs_list, (list, tuple)):
        return []

    clean_fn_raw = _safe_url_basename(filename)
    if _is_meaningless_stream_name(clean_fn_raw):
        clean_fn_raw = "" if _is_meaningless_stream_name(filename) else str(filename or "")[:260]

    file_feat = _extract_release_features(clean_fn_raw, strip_aio_idx=False)
    # Nếu filename chỉ là tên phim trần (vd "Dune (2021)") không có bất kỳ metadata release nào -> chấm theo nhánh title/IMDb!
    use_release_mode = bool(clean_fn_raw and file_feat["has_release_meta"])
    norm_fn = _RE_NON_ALNUM.sub(" ", _strip_accents_lower(clean_fn_raw)).strip() if use_release_mode else ""
    fn_tokens = frozenset(t for t in norm_fn.split() if len(t) > 1) if norm_fn else frozenset()
    fn_matcher = SequenceMatcher(None, b=norm_fn) if norm_fn else None

    target_s = _parse_opt_int(season)
    if target_s is None:
        target_s = file_feat.get("season")
    target_e = _parse_opt_int(episode)
    if target_e is None:
        target_e = file_feat.get("episode")

    norm_title = _RE_NON_ALNUM.sub(" ", _strip_accents_lower(title)).strip()
    title_pat = re.compile(r"\b" + re.escape(norm_title) + r"\b") if norm_title else None
    title_tokens = frozenset(t for t in norm_title.split() if len(t) > 1) if norm_title else frozenset()
    year_str = str(year or "").strip()
    year_pat = re.compile(r"\b" + re.escape(year_str) + r"\b") if (year_str and year_str.isdigit()) else None
    feat_cache = {}

    scored_items = []
    for idx, sub in enumerate(subs_list):
        if not isinstance(sub, dict):
            continue
        raw_label = str(
            sub.get("release_name")
            or sub.get("title")
            or sub.get("SubFileName")
            or sub.get("id")
            or f"Phụ đề #{idx + 1}"
        ).strip()[:260]
        if raw_label.lower().startswith(("http://", "https://")):
            raw_label = _safe_url_basename(raw_label) or raw_label

        is_aio_id_label = (not sub.get("release_name") and not sub.get("title") and bool(sub.get("id")))
        lang_val = str(sub.get("lang") or "").strip().lower()
        is_vi = lang_val in _VI_LANG_CODES
        cache_key = (raw_label, is_aio_id_label)
        sub_feat = feat_cache.get(cache_key)
        if sub_feat is None:
            sub_feat = _extract_release_features(raw_label, strip_aio_idx=is_aio_id_label)
            feat_cache[cache_key] = sub_feat
        clean_label_for_norm = _RE_AIO_IDX_SUFFIX.sub("", raw_label) if is_aio_id_label else raw_label
        norm_sub = _RE_NON_ALNUM.sub(" ", _strip_accents_lower(clean_label_for_norm).replace("_", " ")).strip()

        score = 0.0
        matched_tags = []
        episode_mismatch = False
        edition_mismatch = False
        source_mismatch_hard = False
        is_forced_sub = bool(sub_feat["is_forced"])

        # 1. Hard Season/Episode Guard (phân biệt rõ Season 0 vs None + chặn khác mùa kể cả Season Pack!)
        sub_s = sub_feat.get("season")
        sub_e = sub_feat.get("episode")
        if target_s is not None and sub_s is not None and sub_s != target_s:
            episode_mismatch = True
            score -= 120.0
        elif target_e is not None and target_e > 0:
            if sub_e is not None:
                if sub_e != target_e:
                    episode_mismatch = True
                    score -= 120.0
                else:
                    score += 22.0
                    matched_tags.append(f"S{target_s:02d}E{target_e:02d}" if target_s is not None else f"E{target_e:02d}")
            elif sub_feat.get("is_season_pack"):
                score += 4.0

        # 2. Nhận diện khớp tên phim & năm: khi thiếu filename BẮT BUỘC khớp trọn cụm từ (chặn "A Quiet Place" khớp "Place.Quiet"!)
        has_title_phrase = bool(title_pat and norm_sub and title_pat.search(norm_sub))
        has_title_tokens = False
        if not has_title_phrase and use_release_mode and title_tokens and norm_sub:
            sub_toks_check = frozenset(t for t in norm_sub.split() if len(t) > 1)
            if title_tokens.issubset(sub_toks_check):
                has_title_tokens = True
        has_title_match = has_title_phrase or (use_release_mode and has_title_tokens)
        has_year_match = bool(year_pat and norm_sub and year_pat.search(norm_sub))

        # 3. Chấm điểm khớp bản phát thực tế
        if use_release_mode:
            if file_feat["group"] and sub_feat["group"] and file_feat["group"] == sub_feat["group"]:
                score += 40.0
                matched_tags.append(file_feat["group"])

            if file_feat["source"] and sub_feat["source"]:
                if file_feat["source"] == sub_feat["source"]:
                    score += 30.0
                    matched_tags.append(sub_feat["source"])
                elif file_feat["source"] == "CAM" or sub_feat["source"] == "CAM":
                    source_mismatch_hard = True
                    score -= 60.0
                else:
                    score -= 18.0
            elif sub_feat["source"]:
                if sub_feat["source"] == "CAM":
                    source_mismatch_hard = True
                    score -= 60.0
                else:
                    score += 4.0
                    matched_tags.append(sub_feat["source"])

            if file_feat["service"] and sub_feat["service"] and file_feat["service"] == sub_feat["service"]:
                score += 14.0
                matched_tags.append(sub_feat["service"])

            if file_feat["res"] and sub_feat["res"] and file_feat["res"] == sub_feat["res"]:
                score += 10.0
                matched_tags.append(sub_feat["res"])
            elif sub_feat["res"]:
                matched_tags.append(sub_feat["res"])

            # IMAX chỉ cộng thưởng khi cả 2 cùng xác nhận IMAX (không loại cứng phim IMAX!)
            if file_feat["has_imax"] and sub_feat["has_imax"]:
                score += 6.0
                matched_tags.append("IMAX")

            # Cut Edition Guard (Extended / Director's Cut / Unrated lệch thời lượng thật sự!)
            if file_feat["cut_edition"] or sub_feat["cut_edition"]:
                if file_feat["cut_edition"] == sub_feat["cut_edition"]:
                    score += 28.0
                    matched_tags.extend(sorted(sub_feat["cut_edition"]))
                else:
                    edition_mismatch = True
                    score -= 45.0
            elif file_feat["edition"] and sub_feat["edition"] and file_feat["edition"] == sub_feat["edition"]:
                score += 8.0

            if has_title_match:
                score += 6.0
            if has_year_match:
                score += 4.0

            # Tránh tạo union set & không cộng quick_ratio upper-bound làm similarity thật
            if not episode_mismatch and not source_mismatch_hard and fn_matcher is not None and norm_sub:
                sub_tokens = frozenset(t for t in norm_sub.split() if len(t) > 1)
                if fn_tokens and sub_tokens:
                    common = len(fn_tokens & sub_tokens)
                    union_sz = len(fn_tokens) + len(sub_tokens) - common
                    jaccard = common / float(union_sz) if union_sz else 0.0
                else:
                    jaccard = 0.0
                if jaccard >= 0.15:
                    fn_matcher.set_seq1(norm_sub)
                    if fn_matcher.quick_ratio() >= 0.35:
                        seq_ratio = fn_matcher.ratio()
                        score += (seq_ratio * 0.65 + jaccard * 0.35) * 25.0
                    else:
                        score += jaccard * 20.0
                else:
                    score += jaccard * 20.0
        else:
            # Khi filename rỗng hoặc chỉ là tên phim trần ("Dune (2021)"), chấm theo tên phim + năm + nguồn chuẩn
            base_score = 48.0
            if has_title_match:
                base_score += 20.0
            if has_year_match:
                base_score += 6.0
            if sub_feat["source"] == "CAM":
                source_mismatch_hard = True
                base_score -= 55.0
            elif sub_feat["source"]:
                base_score += 8.0
                matched_tags.append(sub_feat["source"])
            if sub_feat["res"]:
                base_score += 4.0
                matched_tags.append(sub_feat["res"])
            if sub_feat["group"]:
                base_score += 4.0
                matched_tags.append(sub_feat["group"])
            if sub_feat["cut_edition"]:
                base_score -= 10.0
            score += base_score

        if is_forced_sub:
            score -= 35.0
        if sub.get("source") in ("subdl_direct", "subsource_direct"):
            score += 4.0

        pct = max(0, min(99, int(round(score))))
        conf_threshold = _SUB_AUTO_CONFIDENCE_WITH_FN if use_release_mode else _SUB_AUTO_CONFIDENCE_NO_FN
        is_imdb_verified = sub.get("source") in _IMDB_VERIFIED_SOURCES
        # Khi phụ đề đến từ endpoint khớp đúng IMDb/TMDB ID (AIO/SubDL/SubSource/SubtitleDB), vẫn chấp nhận dù title POV đang là Tiếng Việt ("Dune: Hành Tinh Cát").
        # Ngược lại, nguồn tìm theo tên/không có IMDb BẮT BUỘC khớp trọn cụm từ tên phim (chặn "It" vs "Titanic" và "A Quiet Place" vs "Place.Quiet").
        identity_ok = bool(use_release_mode or has_title_phrase or is_imdb_verified)

        # Phân tầng tự nạp (theo đúng yêu cầu mới của chủ dự án: luôn mở Việt chuẩn nhất khi file chưa có Việt nhúng!):
        # - Tier 1: Việt Full đúng mùa/tập, đúng bản cắt, không CAM, đạt ngưỡng khớp tốt
        # - Tier 2: Việt Full đúng mùa/tập (dự phòng khi khác nguồn WEB-DL/BluRay hoặc điểm thấp hơn ngưỡng, xếp bản đúng cắt/phi-CAM trước)
        # - Tier 0: Không đủ điều kiện tự nạp (sai mùa/tập, không phải tiếng Việt, hoặc sai tên phim khi thiếu IMDb)
        auto_tier = 0
        if is_vi and not episode_mismatch and not edition_mismatch and not source_mismatch_hard and not is_forced_sub and identity_ok:
            if pct >= conf_threshold:
                auto_tier = 1
            elif use_release_mode or has_title_match or is_imdb_verified:
                auto_tier = 2
        auto_eligible = bool(auto_tier == 1)

        # Thứ tự ưu tiên: Tier 1 (khớp sát) > Tier 2 (phi-CAM, đúng bản cắt > khác bản cắt > CAM) > Forced VI > English > Sai tập
        tier_rank = 0
        if auto_tier == 1:
            tier_rank = 4
        elif auto_tier == 2:
            if not edition_mismatch and not source_mismatch_hard:
                tier_rank = 3
            elif not source_mismatch_hard:
                tier_rank = 2
            else:
                tier_rank = 1
        elif is_vi and not episode_mismatch:
            tier_rank = 0
        elif not is_vi and not episode_mismatch:
            tier_rank = -1
        else:
            tier_rank = -2

        lang_priority = 1000.0 if is_vi else 0.0
        if auto_tier == 1:
            lang_priority += 200.0
        elif auto_tier == 2:
            lang_priority += 60.0
        elif is_forced_sub:
            lang_priority -= 120.0
        if episode_mismatch:
            lang_priority -= 600.0
        elif edition_mismatch or source_mismatch_hard:
            lang_priority -= 250.0

        # Sử dụng ký hiệu ★ chuẩn font Kodi (không dùng emoji gây lỗi ô vuông ▯)
        if is_vi:
            if episode_mismatch:
                rating_5 = "1"
                prefix = "[COLOR red][Sai tập/Mùa][/COLOR]"
            elif edition_mismatch:
                rating_5 = "2"
                prefix = "[COLOR orange][Khác bản cắt][/COLOR]"
            elif is_forced_sub:
                rating_5 = "2"
                prefix = "[COLOR orange][Forced][/COLOR]"
            elif auto_tier == 1 and pct >= 70:
                rating_5 = "5"
                prefix = "[COLOR springgreen][★ Khớp chuẩn][/COLOR]"
            elif auto_tier == 1:
                rating_5 = "4"
                prefix = "[COLOR yellow][★ Khớp tốt][/COLOR]"
            else:
                rating_5 = "3"
                prefix = "[COLOR deepskyblue][Tiếng Việt][/COLOR]"
        else:
            rating_5 = "3"
            prefix = "[COLOR silver][English][/COLOR]"

        provider_str = sub.get("provider") or ("SubDL" if "subdl" in str(sub.get("url", "")) else "SubSource")
        tag_str = f" • {' '.join(matched_tags)}" if matched_tags else ""
        display_label = f"{prefix} [{provider_str}{tag_str}] {raw_label}"

        item_copy = dict(sub)
        item_copy["match_score"] = lang_priority + score
        item_copy["confidence_pct"] = pct
        item_copy["auto_tier"] = auto_tier
        item_copy["auto_eligible"] = auto_eligible
        item_copy["is_forced"] = is_forced_sub
        item_copy["episode_mismatch"] = episode_mismatch
        item_copy["edition_mismatch"] = edition_mismatch
        item_copy["source_mismatch_hard"] = source_mismatch_hard
        item_copy["rating_5"] = rating_5
        item_copy["display_label"] = display_label
        item_copy["kodi_lang_name"] = "Vietnamese" if is_vi else "English"
        item_copy["kodi_lang_flag"] = "vi" if is_vi else "en"
        item_copy["sync_flag"] = bool(auto_tier == 1 and pct >= 60)
        scored_items.append((tier_rank, lang_priority + score, -idx, item_copy))

    scored_items.sort(reverse=True)
    return [x[3] for x in scored_items]


def _get_player_rpc_metadata():
    import xbmc
    info = {"imdb": "", "tmdb": "", "title": "", "year": "", "season": "", "episode": "", "file": ""}
    try:
        rpc_q = json.dumps({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "Player.GetItem",
            "params": {
                "playerid": 1,
                "properties": ["title", "originaltitle", "tvshowtitle", "year", "imdbnumber", "season", "episode", "uniqueid", "file"],
            },
        })
        res = json.loads(xbmc.executeJSONRPC(rpc_q))
        item = (res.get("result") or {}).get("item") or {}
        uids = item.get("uniqueid") or {}
        if isinstance(uids, dict):
            for k, v in uids.items():
                sv = str(v or "").strip()
                if sv.startswith("tt"):
                    info["imdb"] = sv
                elif "tmdb" in str(k).lower() and sv.isdigit():
                    info["tmdb"] = sv

        raw_imdb = str(item.get("imdbnumber") or "").strip()
        if raw_imdb.startswith("tt") and not info["imdb"]:
            info["imdb"] = raw_imdb
        elif raw_imdb.isdigit() and not info["tmdb"]:
            info["tmdb"] = raw_imdb

        info["title"] = str(item.get("tvshowtitle") or item.get("originaltitle") or item.get("title") or "").strip()
        if item.get("year") and int(item.get("year", 0)) > 1900:
            info["year"] = str(item["year"])
        if item.get("season") and int(item.get("season", -1)) > 0:
            info["season"] = str(item["season"])
        if item.get("episode") and int(item.get("episode", -1)) > 0:
            info["episode"] = str(item["episode"])
        if item.get("file"):
            info["file"] = str(item["file"])
    except Exception:
        pass
    return info


def _get_current_playing_metadata(params=None):
    import xbmc
    import xbmcgui
    win = xbmcgui.Window(10000)
    rpc_meta = _get_player_rpc_metadata()

    playing_path = ""
    try:
        playing_path = xbmc.Player().getPlayingFile()
    except Exception:
        pass
    if not playing_path:
        playing_path = rpc_meta.get("file") or ""

    saved_fn = (win.getProperty("tuankaka.filename") or "").strip()
    url_fn = urllib.parse.unquote(os.path.basename(urllib.parse.urlsplit(playing_path).path)).strip() if playing_path else ""

    # Loại bỏ chuỗi UUID vô nghĩa của TorBox (ví dụ: 95a3f98e-bf43-4ac4-8baf-5f361aee3bab)
    if _is_meaningless_stream_name(url_fn):
        url_fn = ""
    if _is_meaningless_stream_name(saved_fn):
        saved_fn = ""

    filename = saved_fn if len(saved_fn) >= len(url_fn) else (url_fn or saved_fn)

    imdb_id = ""
    tmdb_id = ""
    for cand in (
        rpc_meta.get("imdb"),
        xbmc.getInfoLabel("VideoPlayer.IMDBNumber"),
        win.getProperty("tuankaka.imdb_id"),
        win.getProperty("tuankaka.media_id"),
    ):
        s_cand = str(cand or "").strip()
        if s_cand.startswith("tt") and not imdb_id:
            imdb_id = s_cand
        elif s_cand.startswith("tmdb:") and not tmdb_id:
            tmdb_id = s_cand.replace("tmdb:", "").strip()
        elif s_cand.isdigit() and not tmdb_id:
            tmdb_id = s_cand

    if not tmdb_id:
        tmdb_id = rpc_meta.get("tmdb") or (win.getProperty("tuankaka.tmdb_id") or "").strip()

    manual_q = urllib.parse.unquote(str((params or {}).get("searchstring") or "")).strip()
    title = (
        manual_q
        or rpc_meta.get("title")
        or xbmc.getInfoLabel("VideoPlayer.TVShowTitle")
        or xbmc.getInfoLabel("VideoPlayer.OriginalTitle")
        or xbmc.getInfoLabel("VideoPlayer.Title")
        or win.getProperty("tuankaka.title")
        or ""
    ).strip()
    if _is_meaningless_stream_name(title):
        title = (win.getProperty("tuankaka.title") or "").strip()

    year = (
        rpc_meta.get("year")
        or xbmc.getInfoLabel("VideoPlayer.Year")
        or win.getProperty("tuankaka.year")
        or ""
    ).strip()

    if title and ("." in title or "_" in title):
        m_yr = re.search(r"^(.*?)[._ \((]+((?:19|20)\d{2})[._ \))]", title)
        if m_yr:
            if not filename:
                filename = title
            title = re.sub(r"[._]+", " ", m_yr.group(1)).strip()
            if not year:
                year = m_yr.group(2)

    season = rpc_meta.get("season") or xbmc.getInfoLabel("VideoPlayer.Season") or win.getProperty("tuankaka.season") or ""
    episode = rpc_meta.get("episode") or xbmc.getInfoLabel("VideoPlayer.Episode") or win.getProperty("tuankaka.episode") or ""

    if (not str(season).isdigit() or int(season) <= 0) and (filename or manual_q):
        m_se = re.search(r"[sS](\d{1,2})[._ -]?[eE](\d{1,3})", f"{manual_q} {filename}")
        if m_se:
            season = m_se.group(1)
            episode = m_se.group(2)

    mtype = "series" if (str(season).isdigit() and int(season) > 0 and str(episode).isdigit() and int(episode) > 0) else "movie"

    if manual_q:
        clean_manual_title = re.sub(r"[sS]\d{1,2}[._ -]?[eE]\d{1,3}.*$", "", manual_q).strip()
        resolved_manual_tt = resolve_imdb_id_fast(title=clean_manual_title or manual_q, year=year, mtype=mtype)
        if resolved_manual_tt:
            imdb_id = resolved_manual_tt
            title = clean_manual_title or manual_q

    if not imdb_id:
        imdb_id = resolve_imdb_id_fast(imdb_id=imdb_id, tmdb_id=tmdb_id, title=title, year=year, mtype=mtype)

    return imdb_id, tmdb_id, mtype, season, episode, filename, title, year


def handle_kodi_subtitle_module(argv=None):
    """
    Hàm xử lý giao diện Chọn & Tải Phụ Đề Rời ngay bên trong POV, Torus hoặc Umbrella!
    """
    import xbmcgui
    import xbmcplugin
    import xbmcvfs

    if argv is None:
        argv = sys.argv
    # Nếu vô tình truyền module `sys` vào thay vì `sys.argv`, tự động lấy `argv.argv`
    if hasattr(argv, "argv"):
        argv = argv.argv

    handle = int(argv[1]) if len(argv) > 1 and str(argv[1]).lstrip("-").isdigit() else -1
    qs = str(argv[2]).lstrip("?") if len(argv) > 2 else ""
    params = dict(urllib.parse.parse_qsl(qs))
    action = params.get("action") or "search"

    sub_save_dir = xbmcvfs.translatePath(f"special://userdata/addon_data/{ADDON_ID}/subtitles_selected/")
    os.makedirs(sub_save_dir, exist_ok=True)

    # SEC-V1: Khóa chặt trình chọn Phụ đề VIP khi chưa nhập PIN kích hoạt trong POV (hoặc gói hết hạn/tạm khóa) -> 0 request ra ngoài!
    vip_ok, _, vip_reason = _ensure_vip_subtitle_access()
    if not vip_ok:
        notice_txt = (
            "Phụ đề VIP yêu cầu nhập Mã PIN kích hoạt trong POV"
            if vip_reason == "no_pin"
            else "Gói VIP đã hết hạn hoặc tạm khóa — vui lòng gia hạn để dùng Phụ đề VIP"
        )
        try:
            xbmcgui.Dialog().notification("Phụ đề VIP", notice_txt, xbmcgui.NOTIFICATION_WARNING, 4000)
        except Exception:
            pass
        xbmcplugin.endOfDirectory(handle)
        return True

    if action in ("subvip_download", "download"):
        sub_url = params.get("url", "")
        season = params.get("season", "")
        episode = params.get("episode", "")
        headers_raw = params.get("headers", "{}")
        try:
            extra_headers = json.loads(headers_raw)
        except Exception:
            extra_headers = {}

        raw_bytes = _http_get_bytes(sub_url, extra_headers=extra_headers, timeout=12)
        srt_bytes = _extract_srt_from_bytes(raw_bytes, season=season, episode=episode)

        if srt_bytes and len(srt_bytes) > 60:
            local_file = os.path.join(sub_save_dir, f"SubVIP_Selected_{int(time.time())}.vi.srt")
            try:
                for fn in os.listdir(sub_save_dir):
                    if fn.startswith("SubVIP_Selected_"):
                        try:
                            os.remove(os.path.join(sub_save_dir, fn))
                        except Exception:
                            pass
            except Exception:
                pass

            with open(local_file, "wb") as f:
                f.write(srt_bytes)

            li = xbmcgui.ListItem(label=local_file)
            xbmcplugin.addDirectoryItem(handle, local_file, li, isFolder=False)
        else:
            xbmcgui.Dialog().notification(
                "Phụ đề VIP",
                "Bản phụ đề này lỗi định dạng, vui lòng chọn dòng kế tiếp!",
                xbmcgui.NOTIFICATION_WARNING,
                3500,
            )
        xbmcplugin.endOfDirectory(handle)
        return True

    imdb_id, tmdb_id, mtype, season, episode, filename, title, year = _get_current_playing_metadata(params)
    raw_subs = _fetch_stremio_subtitles_list(
        imdb_id=imdb_id,
        tmdb_id=tmdb_id,
        mtype=mtype,
        season=season,
        episode=episode,
        title=title,
        year=year,
    )

    if not raw_subs:
        xbmcplugin.endOfDirectory(handle)
        return True

    ranked_subs = rank_and_annotate_subtitles(raw_subs, filename=filename, title=title, year=year, season=season, episode=episode)

    for idx, sub in enumerate(ranked_subs):
        sub_url = sub.get("url") or ""
        if not sub_url:
            continue

        display_label = sub.get("display_label") or f"Phụ đề #{idx + 1}"
        rating_str = str(sub.get("rating_5") or "4")
        is_synced = bool(sub.get("sync_flag", False))
        lang_name = sub.get("kodi_lang_name") or "Vietnamese"
        lang_flag = sub.get("kodi_lang_flag") or "vi"
        extra_headers = json.dumps(sub.get("headers") or {})

        li = xbmcgui.ListItem(label=lang_name, label2=display_label)
        li.setArt({"icon": rating_str, "thumb": lang_flag})
        li.setProperty("sync", "true" if is_synced else "false")
        li.setProperty("hearing_imp", "false")

        dl_params = urllib.parse.urlencode({
            "action": "subvip_download",
            "url": sub_url,
            "season": str(season or ""),
            "episode": str(episode or ""),
            "headers": extra_headers,
        })
        plugin_url = f"plugin://{ADDON_ID}/?{dl_params}"
        xbmcplugin.addDirectoryItem(handle, plugin_url, li, isFolder=False)

    xbmcplugin.endOfDirectory(handle)
    return True


def _classify_embedded_vi_streams(tracks, metadata_complete=True):
    """
    Phân loại toàn bộ danh sách phụ đề nhúng (từ JSON-RPC Player.GetProperties).
    CHỈ chấp nhận `index` nguyên không âm hợp lệ từ JSON-RPC (tuyệt đối không thay bằng vị trí mảng!).
    Nếu `metadata_complete=False` (fallback không có cờ isforced/name), không kết luận là Full.
    """
    full_primary = None
    full_sdh = None
    forced_idx = None
    for tr in tracks or []:
        if not isinstance(tr, dict):
            continue
        raw_idx = tr.get("index")
        if raw_idx is None or isinstance(raw_idx, bool):
            continue
        try:
            idx = int(raw_idx)
        except Exception:
            continue
        if idx < 0:
            continue
        lang = str(tr.get("language") or "").strip().lower()
        name_norm = _strip_accents_lower(tr.get("name") or "").replace("_", " ")
        is_vi_lang = lang in _VI_LANG_CODES
        is_vi_name = bool(name_norm and _RE_VI_NAME_TAG.search(name_norm))
        if not is_vi_lang and not is_vi_name:
            continue
        if not metadata_complete:
            # Fallback không có cờ isforced/name → chỉ giữ làm dự phòng, không chặn tìm phụ đề Việt Full ngoài
            if forced_idx is None:
                forced_idx = idx
            continue
        is_forced = bool(tr.get("isforced")) or bool(name_norm and _RE_FORCED_TAG.search(name_norm))
        is_sdh = bool(tr.get("isimpaired")) or bool(name_norm and _RE_SDH_TAG.search(name_norm))
        if is_forced:
            if forced_idx is None:
                forced_idx = idx
        elif is_sdh:
            if full_sdh is None:
                full_sdh = idx
        else:
            if full_primary is None:
                full_primary = idx
    return (full_primary if full_primary is not None else full_sdh), forced_idx


def _rpc_get_active_video_playerid(xbmc):
    try:
        raw = xbmc.executeJSONRPC(json.dumps({"jsonrpc": "2.0", "id": 1, "method": "Player.GetActivePlayers"}))
        res = json.loads(raw).get("result") or []
        for p in res:
            if p.get("type") == "video" and p.get("playerid") is not None:
                return int(p["playerid"])
    except Exception:
        pass
    return 1


def _rpc_get_subtitle_state(xbmc, player=None):
    pid = _rpc_get_active_video_playerid(xbmc)
    tracks = []
    cur_idx = None
    enabled = False
    rpc_ok = False
    metadata_complete = False
    try:
        req = json.dumps({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "Player.GetProperties",
            "params": {"playerid": pid, "properties": ["subtitles", "currentsubtitle", "subtitleenabled"]},
        })
        parsed = json.loads(xbmc.executeJSONRPC(req)) or {}
        if isinstance(parsed, dict) and "result" in parsed and "error" not in parsed:
            rpc_ok = True
            metadata_complete = True
            res = parsed.get("result") or {}
            if isinstance(res.get("subtitles"), list):
                tracks = res["subtitles"]
            cur = res.get("currentsubtitle")
            if isinstance(cur, dict) and cur.get("index") is not None and not isinstance(cur.get("index"), bool):
                try:
                    cur_idx = int(cur["index"])
                except Exception:
                    cur_idx = None
            enabled = bool(res.get("subtitleenabled"))
    except Exception:
        pass
    if not rpc_ok and player is not None:
        try:
            avail = player.getAvailableSubtitleStreams() or []
            tracks = [{"index": i, "language": str(lang or ""), "name": ""} for i, lang in enumerate(avail)]
        except Exception:
            pass
    return {
        "playerid": pid,
        "tracks": tracks,
        "current_index": cur_idx,
        "enabled": enabled,
        "rpc_ok": rpc_ok,
        "metadata_complete": metadata_complete,
    }


def _activate_embedded_subtitle(xbmc, player, playerid, stream_index, guard_fn=None):
    if guard_fn and not guard_fn():
        return False
    applied = False
    try:
        req = json.dumps({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "Player.SetSubtitle",
            "params": {"playerid": int(playerid), "subtitle": int(stream_index), "enable": True},
        })
        res = json.loads(xbmc.executeJSONRPC(req))
        if isinstance(res, dict) and "error" not in res:
            applied = True
    except Exception:
        pass
    if not applied and player is not None:
        if guard_fn and not guard_fn():
            return False
        try:
            player.setSubtitleStream(int(stream_index))
            player.showSubtitles(True)
            applied = True
        except Exception:
            pass
    return applied


def _inspect_embedded_subtitles(xbmc, player, my_gen, playing_file, wait_max_sec=2.6):
    """
    Đợi ngắn bất đồng bộ cho demuxer MKV/MP4 nạp đủ & ổn định cả danh sách track LẪN trạng thái khởi tạo
    (enabled, current_index) trước khi chốt snapshot bảo vệ thao tác tay!
    """
    deadline = time.monotonic() + float(wait_max_sec)
    state = _rpc_get_subtitle_state(xbmc, player)
    prev_sig = None
    stable_ticks = 0
    while time.monotonic() < deadline:
        if _SUB_AUTO_GEN != my_gen:
            return None
        try:
            if player is not None and not player.isPlayingVideo():
                return None
            if playing_file and player is not None:
                cur_f = player.getPlayingFile() or ""
                if not cur_f or cur_f != playing_file:
                    return None
        except Exception:
            return None
        full_try, _ = _classify_embedded_vi_streams(state["tracks"], metadata_complete=state["metadata_complete"])
        if full_try is not None:
            break
        cur_sig = (len(state["tracks"]), bool(state["enabled"]), state["current_index"])
        if cur_sig == prev_sig:
            stable_ticks += 1
            if len(state["tracks"]) > 0 and stable_ticks >= 1:
                break
            if len(state["tracks"]) == 0 and stable_ticks >= 5:
                break
        else:
            stable_ticks = 0
            prev_sig = cur_sig
        xbmc.sleep(300)
        state = _rpc_get_subtitle_state(xbmc, player)

    full_idx, forced_idx = _classify_embedded_vi_streams(state["tracks"], metadata_complete=state["metadata_complete"])
    state["full_vi_index"] = full_idx
    state["forced_vi_index"] = forced_idx
    return state


def _apply_external_subtitle_and_confirm(xbmc, player, target_path, guard_fn, my_gen, playing_file):
    """Gắn file phụ đề rời và BẮT BUỘC xác nhận Kodi đã thực sự nạp track phụ đề ngoài trước khi báo thành công (fail-closed)."""
    if not guard_fn():
        return False
    prev_state = _rpc_get_subtitle_state(xbmc, player)
    if not prev_state["rpc_ok"] or _SUB_AUTO_GEN != my_gen:
        return False
    prev_cnt = len(prev_state["tracks"])
    prev_cur = prev_state["current_index"]
    prev_enabled = bool(prev_state["enabled"])
    prev_indices = {tr.get("index") for tr in (prev_state["tracks"] or []) if isinstance(tr, dict) and tr.get("index") is not None}
    target_base = os.path.basename(str(target_path or "")).lower()
    target_stem = re.sub(r"(?:\.vi)?\.srt$", "", target_base)
    exact_names = {n for n in (target_base, target_stem, f"{target_stem}.vi") if n}

    def _find_track(tracks_list, idx_val):
        if idx_val is None:
            return None
        for tr in tracks_list or []:
            if isinstance(tr, dict) and tr.get("index") == idx_val:
                return tr
        return None

    def _matches_target(tr, allow_generic_label=False):
        if not isinstance(tr, dict):
            return False
        nm = str(tr.get("name") or "").strip().lower()
        lg = str(tr.get("language") or "").strip().lower()
        nm_stripped = re.sub(r"^\(?\s*external\s*\)?[\s:_-]*", "", nm).strip()
        if nm in exact_names or (nm_stripped and nm_stripped in exact_names):
            return True
        if allow_generic_label and nm in ("", "external", "(external)") and (lg in _VI_LANG_CODES or lg == ""):
            return True
        return False

    prev_had_exact_target = any(_matches_target(tr, allow_generic_label=False) for tr in (prev_state["tracks"] or []))

    if not guard_fn():
        return False
    player.setSubtitles(target_path)

    confirmed_idx = None
    confirmed_name = ""
    confirmed_exact_only = False
    saw_enabled = prev_enabled
    for _ in range(6):
        xbmc.sleep(150)
        if _SUB_AUTO_GEN != my_gen:
            return False
        try:
            if not player.isPlayingVideo() or (player.getPlayingFile() or "") != playing_file:
                return False
        except Exception:
            return False
        st = _rpc_get_subtitle_state(xbmc, player)
        if _SUB_AUTO_GEN != my_gen:
            return False
        if not st["rpc_ok"]:
            continue
        tracks = st["tracks"] or []
        cur_idx = st["current_index"]
        cur_enabled = bool(st["enabled"])
        if saw_enabled and not cur_enabled:
            return False
        if cur_enabled:
            saw_enabled = True
        cur_track = _find_track(tracks, cur_idx)
        cur_nm = str((cur_track or {}).get("name") or "").strip().lower()
        is_new_track = (cur_idx is not None and cur_idx not in prev_indices)

        # Trường hợp 1: Kodi gắn thêm track mới (len tăng)
        if len(tracks) > prev_cnt:
            if is_new_track and _matches_target(cur_track, allow_generic_label=True):
                confirmed_idx = cur_idx
                confirmed_name = cur_nm
                confirmed_exact_only = _matches_target(cur_track, allow_generic_label=False)
                break
            if not is_new_track and _matches_target(cur_track, allow_generic_label=False) and not prev_had_exact_target:
                confirmed_idx = cur_idx
                confirmed_name = cur_nm
                confirmed_exact_only = True
                break
            # Kodi đôi khi tăng len(tracks) trước khi kịp chuyển current_index sang track mới -> tiếp tục poll trong giới hạn
            if cur_idx == prev_cur:
                continue
            return False
        # Trường hợp 2: Thay thế đúng slot ngoài khớp tên file đích mà trước đó chưa có
        if _matches_target(cur_track, allow_generic_label=False) and not prev_had_exact_target and cur_enabled:
            confirmed_idx = cur_idx
            confirmed_name = cur_nm
            confirmed_exact_only = True
            break
        # Trường hợp 3: Số track không đổi nhưng người dùng tự chuyển track khác -> hủy ngay!
        if cur_idx != prev_cur:
            return False

    if confirmed_idx is None or _SUB_AUTO_GEN != my_gen:
        return False

    def _verify_final_state(require_enabled=False):
        if _SUB_AUTO_GEN != my_gen:
            return None
        if not player.isPlayingVideo() or (player.getPlayingFile() or "") != playing_file:
            return None
        st_v = _rpc_get_subtitle_state(xbmc, player)
        if not st_v["rpc_ok"] or _SUB_AUTO_GEN != my_gen:
            return None
        if not player.isPlayingVideo() or (player.getPlayingFile() or "") != playing_file:
            return None
        if st_v["current_index"] != confirmed_idx:
            return None
        tr_v = _find_track(st_v["tracks"], confirmed_idx)
        nm_v = str((tr_v or {}).get("name") or "").strip().lower()
        if nm_v != confirmed_name or not _matches_target(tr_v, allow_generic_label=(not confirmed_exact_only)):
            return None
        if saw_enabled and not st_v["enabled"]:
            return None
        if require_enabled and not st_v["enabled"]:
            return None
        return st_v

    try:
        st_final = _verify_final_state(require_enabled=False)
        if st_final is None:
            return False
        if st_final["enabled"]:
            return True
        if _SUB_AUTO_GEN != my_gen or not player.isPlayingVideo() or (player.getPlayingFile() or "") != playing_file:
            return False
        player.showSubtitles(True)
        for _ in range(2):
            xbmc.sleep(100)
            if _verify_final_state(require_enabled=True) is not None:
                return True
        return False
    except Exception:
        return False


def _is_playback_session_valid(xbmc, player, my_gen, playing_file, init_cur_idx, init_enabled):
    """Fail-closed: đối chiếu generation + file trước VÀ sau JSON-RPC, đồng thời hủy nếu khách tự đổi/tắt phụ đề."""
    if _SUB_AUTO_GEN != my_gen:
        return False
    if not playing_file or player is None:
        return False
    try:
        if not player.isPlayingVideo():
            return False
        now_file = player.getPlayingFile() or ""
        if not now_file or now_file != playing_file:
            return False
        cur_state = _rpc_get_subtitle_state(xbmc, player)
        if _SUB_AUTO_GEN != my_gen:
            return False
        if not player.isPlayingVideo() or (player.getPlayingFile() or "") != playing_file:
            return False
        if not cur_state["rpc_ok"]:
            return False
        if bool(cur_state["enabled"]) != bool(init_enabled):
            return False
        if cur_state["current_index"] != init_cur_idx:
            return False
    except Exception:
        return False
    return True


def _prune_sub_cache_dir(sub_dir, max_files=40):
    try:
        files = [
            os.path.join(sub_dir, fn)
            for fn in os.listdir(sub_dir)
            if fn.startswith("SubVIP_") and fn.endswith(".srt")
        ]
        if len(files) <= max_files:
            return
        files.sort(key=lambda p: os.path.getmtime(p))
        for old_p in files[: len(files) - max_files]:
            try:
                os.remove(old_p)
            except Exception:
                pass
    except Exception:
        pass


def auto_load_stremio_subtitles(
    player=None,
    imdb_id="",
    tmdb_id="",
    mtype="movie",
    season=None,
    episode=None,
    filename="",
    poster="",
    title="",
    year="",
    session_gen=None,
    expected_file="",
):
    if session_gen is None:
        my_gen = _next_sub_gen()
        save_playing_context(imdb_id=imdb_id, tmdb_id=tmdb_id, mtype=mtype, season=season, episode=episode, filename=filename, title=title, year=year)
    else:
        my_gen = int(session_gen)
        if _SUB_AUTO_GEN != my_gen:
            return True

    if not AUTO_DOWNLOAD_SUB_ON_PLAY:
        return True

    try:
        xbmc, _, xbmcgui, xbmcvfs, addon, profile, _ = _get_kodi_objs()
    except Exception:
        return False

    if player is None:
        player = xbmc.Player()

    playing_file = str(expected_file or "").strip()
    if not playing_file:
        try:
            playing_file = player.getPlayingFile() or ""
        except Exception:
            playing_file = ""
    if not playing_file:
        return True

    # Giữ nguyên tên bản phát thực tế (tránh bị mất bởi link UUID TorBox!)
    win = xbmcgui.Window(10000)
    eff_fn = str(filename or "").strip()
    if _is_meaningless_stream_name(eff_fn):
        eff_fn = (win.getProperty("tuankaka.filename") or "").strip()
    if _is_meaningless_stream_name(eff_fn) and playing_file:
        cand_url_fn = _safe_url_basename(playing_file).strip()
        if not _is_meaningless_stream_name(cand_url_fn):
            eff_fn = cand_url_fn
    if _is_meaningless_stream_name(eff_fn):
        eff_fn = ""
    eff_has_release_meta = bool(eff_fn and _extract_release_features(eff_fn, strip_aio_idx=False)["has_release_meta"])

    # BƯỚC 1: Quét TOÀN BỘ track phụ đề nhúng trong file phim trước (kể cả track #14/#20 hoặc nhãn und tên "Tiếng Việt")
    emb = _inspect_embedded_subtitles(xbmc, player, my_gen, playing_file, wait_max_sec=2.6)
    if emb is None:
        return True
    init_cur_idx = emb.get("current_index")
    init_enabled = bool(emb.get("enabled"))
    full_vi_idx = emb.get("full_vi_index")
    forced_vi_idx = emb.get("forced_vi_index")
    guard_ok = lambda: _is_playback_session_valid(xbmc, player, my_gen, playing_file, init_cur_idx, init_enabled)

    if full_vi_idx is not None:
        if _activate_embedded_subtitle(xbmc, player, emb.get("playerid", 1), full_vi_idx, guard_fn=guard_ok):
            xbmc.log(f"[DebridVIP-Sub] Embedded VI Full enabled (idx={full_vi_idx}, 0 downloads)", xbmc.LOGINFO)
            try:
                xbmcgui.Dialog().notification("Phụ đề Tiếng Việt", "Đã bật phụ đề Việt có sẵn trong phim", poster or xbmcgui.NOTIFICATION_INFO, 2500)
            except Exception:
                pass
        return True

    # BƯỚC 2: Chỉ dùng cache bền vững khi có tên bản phát thực tế đáng tin cậy (có metadata release, tránh plain title/UUID!)
    sub_dir = os.path.join(profile, "subtitles_vip")
    cached_path = ""
    if eff_has_release_meta:
        try:
            os.makedirs(sub_dir, exist_ok=True)
            id_ns = f"{mtype}_{imdb_id or ''}_{tmdb_id or ''}_{season if season is not None else ''}_{episode if episode is not None else ''}"
            clean_tag = "".join(c for c in id_ns if c.isalnum() or c == "_")[:64]
            rel_hash = hashlib.md5(f"{_SUB_SCORE_VERSION}|{eff_fn.lower()}".encode("utf-8", errors="ignore")).hexdigest()[:12]
            cached_path = os.path.join(sub_dir, f"SubVIP_{clean_tag}_{rel_hash}.vi.srt")
            if os.path.exists(cached_path) and os.path.getsize(cached_path) > 100:
                if _apply_external_subtitle_and_confirm(xbmc, player, cached_path, guard_ok, my_gen, playing_file):
                    xbmc.log("[DebridVIP-Sub] Loaded release-hashed VI cache", xbmc.LOGINFO)
                    try:
                        xbmcgui.Dialog().notification("Phụ đề VIP", "Đã nạp lại phụ đề Việt khớp bản phát", poster or xbmcgui.NOTIFICATION_INFO, 2200)
                    except Exception:
                        pass
                return True
        except OSError:
            cached_path = ""

    # BƯỚC 3: File phim chưa có Việt đầy đủ → tải & chọn bản Việt khớp nhất (Tier 1 ưu tiên → Tier 2 dự phòng tốt nhất)
    ranked = []
    auto_candidates = []
    download_failed = False
    try:
        subs = _fetch_stremio_subtitles_list(
            imdb_id=imdb_id,
            tmdb_id=tmdb_id,
            mtype=mtype,
            season=season,
            episode=episode,
            title=title,
            year=year,
        )
        if not guard_ok():
            xbmc.log("[DebridVIP-Sub] Aborted after fetch (session changed or manual sub override)", xbmc.LOGINFO)
            return True

        # Quét nhanh track nhúng thêm 1 lần nữa đề phòng demuxer nạp muộn trước khi tải file ngoài
        late_emb = _rpc_get_subtitle_state(xbmc, player)
        late_full, late_forced = _classify_embedded_vi_streams(late_emb["tracks"], metadata_complete=late_emb["metadata_complete"])
        if late_full is not None:
            if _activate_embedded_subtitle(xbmc, player, late_emb.get("playerid", 1), late_full, guard_fn=guard_ok):
                xbmc.log(f"[DebridVIP-Sub] Late embedded VI Full enabled (idx={late_full})", xbmc.LOGINFO)
                try:
                    xbmcgui.Dialog().notification("Phụ đề Tiếng Việt", "Đã bật phụ đề Việt có sẵn trong phim", poster or xbmcgui.NOTIFICATION_INFO, 2500)
                except Exception:
                    pass
            return True
        if forced_vi_idx is None and late_forced is not None:
            forced_vi_idx = late_forced

        ranked = rank_and_annotate_subtitles(subs, filename=eff_fn, title=title, year=year, season=season, episode=episode) if subs else []
        # Tier 1 (khớp chuẩn bản phát) trước, nối tiếp Tier 2 (bản Việt Full tốt nhất còn lại) để luôn tự nạp Vietsub khi có!
        tier1 = [s for s in ranked if s.get("auto_tier") == 1]
        tier2 = [s for s in ranked if s.get("auto_tier") == 2]
        auto_candidates = tier1 + tier2

        os.makedirs(sub_dir, exist_ok=True)
        for sub_item in auto_candidates[:5]:
            if not guard_ok():
                xbmc.log("[DebridVIP-Sub] Aborted before download (session changed)", xbmc.LOGINFO)
                return True
            sub_url = str(sub_item.get("url") or "").strip()
            if not sub_url.startswith(("https://", "http://")):
                continue
            try:
                raw_bytes = _http_get_bytes(sub_url, extra_headers=sub_item.get("headers"), timeout=8)
                srt_bytes = _extract_srt_from_bytes(raw_bytes, season=season, episode=episode)
                if srt_bytes and len(srt_bytes) > 100:
                    # Chỉ ghi vào cache bền vững nếu đạt Tier 1 & có metadata release thực tế
                    use_cache_file = bool(cached_path and sub_item.get("auto_tier") == 1)
                    target_path = cached_path if use_cache_file else os.path.join(sub_dir, f"SubVIP_ephem_{my_gen}.vi.srt")
                    tmp_path = f"{target_path}.tmp.{my_gen}"
                    with open(tmp_path, "wb") as f:
                        f.write(srt_bytes)
                    os.replace(tmp_path, target_path)
                    _prune_sub_cache_dir(sub_dir, max_files=40)
                    # Kiểm tra lại track nhúng lần cuối & phiên NGAY SAU I/O trước khi setSubtitles
                    if not _apply_external_subtitle_and_confirm(xbmc, player, target_path, guard_ok, my_gen, playing_file):
                        xbmc.log("[DebridVIP-Sub] Aborted right before setSubtitles (session changed)", xbmc.LOGINFO)
                        return True
                    prov = str(sub_item.get("provider") or "VIP")
                    is_t1 = (sub_item.get("auto_tier") == 1)
                    xbmc.log(f"[DebridVIP-Sub] Loaded external VI (tier={sub_item.get('auto_tier')}, prov={prov})", xbmc.LOGINFO)
                    toast_msg = (
                        f"Đã nạp phụ đề Việt khớp bản phát ({prov})"
                        if is_t1
                        else f"Đã nạp Việt khớp nhất ({prov}) — mở Phụ đề VIP nếu cần đổi bản"
                    )
                    try:
                        xbmcgui.Dialog().notification("Phụ đề VIP", toast_msg, poster or xbmcgui.NOTIFICATION_INFO, 2800)
                    except Exception:
                        pass
                    return True
                download_failed = True
            except Exception:
                download_failed = True
                continue
    except Exception:
        download_failed = bool(auto_candidates)

    # BƯỚC 4: Không có bản Việt Full hợp lệ → dự phòng Forced nhúng (nếu có) + thông báo rõ ràng
    if guard_ok():
        if forced_vi_idx is not None:
            _activate_embedded_subtitle(xbmc, player, emb.get("playerid", 1), forced_vi_idx, guard_fn=guard_ok)
        if download_failed and auto_candidates:
            try:
                xbmcgui.Dialog().notification("Phụ đề VIP", "Lỗi tải phụ đề mạng — mở Phụ đề VIP để chọn lại", poster or xbmcgui.NOTIFICATION_INFO, 3500)
            except Exception:
                pass
    return True


def auto_load_stremio_subtitles_async(imdb_id="", tmdb_id="", mtype="movie", season=None, episode=None, filename="", player=None, poster="", title="", year=""):
    my_gen = _next_sub_gen()
    save_playing_context(imdb_id=imdb_id, tmdb_id=tmdb_id, mtype=mtype, season=season, episode=episode, filename=filename, title=title, year=year)
    if not AUTO_DOWNLOAD_SUB_ON_PLAY:
        return None
    expected_file = ""
    try:
        if player is not None:
            expected_file = player.getPlayingFile() or ""
        else:
            xbmc, _, _, _, _, _, _ = _get_kodi_objs()
            expected_file = xbmc.Player().getPlayingFile() or ""
    except Exception:
        expected_file = ""
    t = threading.Thread(
        target=auto_load_stremio_subtitles,
        kwargs={
            "player": player,
            "imdb_id": imdb_id,
            "tmdb_id": tmdb_id,
            "mtype": mtype,
            "season": season,
            "episode": episode,
            "filename": filename,
            "poster": poster,
            "title": title,
            "year": year,
            "session_gen": my_gen,
            "expected_file": expected_file,
        },
    )
    t.daemon = True
    t.start()
    return t
