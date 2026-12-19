from flask import Flask, request, send_from_directory, redirect, jsonify, render_template_string, session, url_for
from werkzeug.utils import secure_filename
from pathlib import Path
from datetime import datetime, timezone, timedelta
import json
import threading
import shutil
import time
import uuid
import sqlite3
import secrets
import mimetypes
import urllib.parse
import urllib.request
from functools import wraps
from werkzeug.security import generate_password_hash, check_password_hash

app = Flask(__name__)

BASE_DIR = Path(__file__).parent
UPLOAD_FOLDER = BASE_DIR / "uploads"
MESSAGES_FILE = BASE_DIR / "messages.json"
DB_FILE = BASE_DIR / "accounts.db"
SECRET_FILE = BASE_DIR / "secret_key.txt"
FILES_META_FILE = BASE_DIR / "files_meta.json"
FAMILY_ALBUM_DIR = BASE_DIR / "family_album_private"
FAMILY_ALBUM_DIR.mkdir(exist_ok=True)

if SECRET_FILE.exists():
    SECRET_KEY = SECRET_FILE.read_text(encoding="utf-8").strip()
else:
    SECRET_KEY = secrets.token_hex(32)
    SECRET_FILE.write_text(SECRET_KEY, encoding="utf-8")
app.secret_key = SECRET_KEY
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"

UPLOAD_FOLDER.mkdir(exist_ok=True)
app.config["MAX_CONTENT_LENGTH"] = 100 * 1024 * 1024

lock = threading.Lock()
online_users = {}
ONLINE_TIMEOUT = 20

# Built-in administrator account. Change these only if you also update the credentials you use to log in.
ADMIN_USERNAME = "KhaneOwner"
ADMIN_PASSWORD = "Khane1405"


def db_connect():
    conn = sqlite3.connect(DB_FILE)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    with db_connect() as conn:
        conn.execute("""
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                username TEXT NOT NULL UNIQUE COLLATE NOCASE,
                password_hash TEXT NOT NULL,
                created_at TEXT NOT NULL,
                is_admin INTEGER NOT NULL DEFAULT 0
            )
        """)
        columns = {row[1] for row in conn.execute("PRAGMA table_info(users)")}
        if "is_admin" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN is_admin INTEGER NOT NULL DEFAULT 0")
        if "approved" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN approved INTEGER NOT NULL DEFAULT 1")
        if "last_login" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN last_login TEXT")
        if "session_version" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN session_version INTEGER NOT NULL DEFAULT 1")
        if "must_change_password" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN must_change_password INTEGER NOT NULL DEFAULT 0")
        if "role" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN role TEXT NOT NULL DEFAULT 'user'")
        if "admin_permissions" not in columns:
            conn.execute("ALTER TABLE users ADD COLUMN admin_permissions TEXT NOT NULL DEFAULT '[]'")
        conn.execute("UPDATE users SET role='superadmin' WHERE is_admin=1 AND role='user'")
        conn.execute("CREATE TABLE IF NOT EXISTS site_settings (key TEXT PRIMARY KEY, value TEXT NOT NULL)")
        defaults = {"site_enabled":"1", "feature_chat":"1", "feature_files":"1", "feature_profile":"1", "feature_family_album":"1", "feature_private_chat":"1", "feature_storage":"1", "feature_prayer_times":"1"}
        for key, value in defaults.items():
            conn.execute("INSERT OR IGNORE INTO site_settings(key,value) VALUES(?,?)", (key,value))
        conn.execute("CREATE TABLE IF NOT EXISTS suggestions (id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER, display_name TEXT NOT NULL, body TEXT NOT NULL, created_at TEXT NOT NULL, status TEXT NOT NULL DEFAULT 'new')")
        conn.execute("CREATE TABLE IF NOT EXISTS upcoming_features (id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT NOT NULL, created_at TEXT NOT NULL)")
        conn.execute("CREATE TABLE IF NOT EXISTS admin_announcements (id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT NOT NULL, body TEXT NOT NULL, kind TEXT NOT NULL, created_at TEXT NOT NULL)")
        announcement_columns = {row[1] for row in conn.execute("PRAGMA table_info(admin_announcements)")}
        if "recipient_user_id" not in announcement_columns:
            conn.execute("ALTER TABLE admin_announcements ADD COLUMN recipient_user_id INTEGER")
        conn.execute("CREATE TABLE IF NOT EXISTS announcement_reads (announcement_id INTEGER NOT NULL, user_id INTEGER NOT NULL, read_at TEXT NOT NULL, PRIMARY KEY(announcement_id,user_id))")
        conn.execute("""CREATE TABLE IF NOT EXISTS login_attempts (
            username TEXT NOT NULL, ip TEXT NOT NULL, failures INTEGER NOT NULL DEFAULT 0,
            locked_until TEXT, PRIMARY KEY(username, ip))""")
        conn.execute("""CREATE TABLE IF NOT EXISTS admin_audit (
            id INTEGER PRIMARY KEY AUTOINCREMENT, admin_id INTEGER, action TEXT NOT NULL,
            target TEXT, details TEXT, created_at TEXT NOT NULL)""")
        conn.execute("""CREATE TABLE IF NOT EXISTS registration_notifications (
            id INTEGER PRIMARY KEY AUTOINCREMENT, user_id INTEGER NOT NULL UNIQUE,
            created_at TEXT NOT NULL, reviewed_at TEXT, reviewed_by INTEGER, decision TEXT)""")
        conn.execute("""
            CREATE TABLE IF NOT EXISTS private_messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                sender_id INTEGER NOT NULL,
                recipient_id INTEGER NOT NULL,
                text TEXT NOT NULL,
                created_at TEXT NOT NULL,
                read_at TEXT
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS user_bans (
                user_id INTEGER PRIMARY KEY,
                reason TEXT NOT NULL,
                created_at TEXT NOT NULL,
                expires_at TEXT NOT NULL,
                created_by INTEGER
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS family_album_settings (
                id INTEGER PRIMARY KEY CHECK (id=1),
                password_hash TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS family_album_access (
                user_id INTEGER PRIMARY KEY,
                failed_attempts INTEGER NOT NULL DEFAULT 0,
                banned_until TEXT,
                reason TEXT
            )
        """)
        # One-time owner migration: remove previous administrator accounts and create the new owner.
        migration = conn.execute("SELECT value FROM site_settings WHERE key='owner_migration_v1'").fetchone()
        if not migration:
            owner = conn.execute("SELECT id FROM users WHERE username=? COLLATE NOCASE", (ADMIN_USERNAME,)).fetchone()
            old_admin_ids = [r[0] for r in conn.execute("SELECT id FROM users WHERE (is_admin=1 OR role IN ('admin','superadmin')) AND username<>? COLLATE NOCASE", (ADMIN_USERNAME,)).fetchall()]
            for old_id in old_admin_ids:
                conn.execute("DELETE FROM users WHERE id=?", (old_id,))
            if owner:
                conn.execute("UPDATE users SET password_hash=?,is_admin=1,role='superadmin',admin_permissions='[]',approved=1,must_change_password=1,session_version=session_version+1 WHERE id=?", (generate_password_hash(ADMIN_PASSWORD), owner["id"]))
            else:
                conn.execute("INSERT INTO users (username,password_hash,created_at,is_admin,approved,role,must_change_password) VALUES (?,?,?,?,1,'superadmin',1)", (ADMIN_USERNAME,generate_password_hash(ADMIN_PASSWORD),datetime.now().isoformat(timespec="seconds"),1))
            conn.execute("INSERT INTO site_settings(key,value) VALUES('owner_migration_v1','1')")
        else:
            admin = conn.execute("SELECT id FROM users WHERE role='superadmin' OR is_admin=1 LIMIT 1").fetchone()
            if not admin:
                conn.execute("INSERT INTO users (username,password_hash,created_at,is_admin,approved,role,must_change_password) VALUES (?,?,?,?,1,'superadmin',1)", (ADMIN_USERNAME,generate_password_hash(ADMIN_PASSWORD),datetime.now().isoformat(timespec="seconds"),1))
        conn.commit()


init_db()


def login_required(func):
    @wraps(func)
    def wrapper(*args, **kwargs):
        user_id = session.get("user_id")
        if not user_id:
            return redirect(url_for("login"))
        with db_connect() as conn:
            exists = conn.execute("SELECT id FROM users WHERE id=?", (user_id,)).fetchone()
        if not exists:
            session.clear()
            return redirect(url_for("login"))
        with db_connect() as conn:
            account = conn.execute("SELECT session_version,must_change_password FROM users WHERE id=?", (user_id,)).fetchone()
        if not account or session.get("session_version") != account["session_version"]:
            session.clear()
            return redirect(url_for("login"))
        if account["must_change_password"] and request.endpoint not in {"change_password", "logout"}:
            return redirect(url_for("change_password", required=1))
        # A site-wide ban blocks all authenticated pages, but the user may still log out.
        if request.endpoint != "logout":
            with db_connect() as conn:
                ban = conn.execute(
                    "SELECT reason, expires_at FROM user_bans WHERE user_id=?", (user_id,)
                ).fetchone()
                if ban:
                    try:
                        expiry = datetime.fromisoformat(ban["expires_at"])
                    except ValueError:
                        expiry = datetime.min
                    if expiry > datetime.now():
                        return render_template_string(BANNED_PAGE, reason=ban["reason"], expires=expiry.strftime("%Y-%m-%d %H:%M")), 403
                    conn.execute("DELETE FROM user_bans WHERE user_id=?", (user_id,))
                    conn.commit()
        return func(*args, **kwargs)
    return wrapper


def current_user():
    if "user_id" not in session:
        return None
    with db_connect() as conn:
        return conn.execute(
            "SELECT id, username FROM users WHERE id = ?", (session["user_id"],)
        ).fetchone()


GALLERY_EXTENSIONS = {".jpg", ".jpeg", ".png", ".gif", ".webp", ".bmp"}
USER_QUOTA_BYTES = 500 * 1024 * 1024  # 500 MB per account


def read_file_metadata():
    try:
        data = json.loads(FILES_META_FILE.read_text(encoding="utf-8")) if FILES_META_FILE.exists() else {}
        return data if isinstance(data, dict) else {}
    except (ValueError, OSError):
        return {}


def save_file_metadata(data):
    FILES_META_FILE.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")


def user_storage_bytes(user_id):
    total = 0
    for filename, info in read_file_metadata().items():
        path = UPLOAD_FOLDER / filename
        if info.get("user_id") == user_id and path.is_file():
            try:
                total += path.stat().st_size
            except OSError:
                pass
    return total


def format_bytes(value):
    value = float(value)
    for unit in ("B", "KB", "MB", "GB"):
        if value < 1024 or unit == "GB":
            return f"{value:.1f} {unit}" if unit != "B" else f"{int(value)} B"
        value /= 1024


def user_role(user_id=None):
    uid = user_id or session.get("user_id")
    if not uid:
        return "user", []
    with db_connect() as conn:
        row = conn.execute("SELECT role,admin_permissions,is_admin FROM users WHERE id=?", (uid,)).fetchone()
    if not row:
        return "user", []
    role = row["role"] or ("superadmin" if row["is_admin"] else "user")
    try:
        perms = json.loads(row["admin_permissions"] or "[]")
    except ValueError:
        perms = []
    return role, perms if isinstance(perms,list) else []

def admin_required(func):
    @wraps(func)
    @login_required
    def wrapper(*args, **kwargs):
        role, _ = user_role()
        if role != "superadmin":
            return "این بخش فقط برای مدیر اصلی است.", 403
        return func(*args, **kwargs)
    return wrapper

def permission_required(permission):
    def decorator(func):
        @wraps(func)
        @login_required
        def wrapper(*args, **kwargs):
            role, perms = user_role()
            if role == "superadmin" or (role == "admin" and permission in perms):
                return func(*args, **kwargs)
            return "دسترسی لازم را ندارید.", 403
        return wrapper
    return decorator

def site_feature_required(feature):
    def decorator(func):
        @wraps(func)
        @login_required
        def wrapper(*args, **kwargs):
            role, _ = user_role()
            with db_connect() as conn:
                values = dict(conn.execute("SELECT key,value FROM site_settings").fetchall())
            if role == "superadmin":
                return func(*args, **kwargs)
            if values.get("site_enabled", "1") != "1" or values.get("feature_"+feature, "1") != "1":
                return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;text-align:center;padding:50px'><h2>⏸ این بخش موقتاً غیرفعال است</h2><p>مدیر شبکه دسترسی به این قابلیت را موقتاً بسته است.</p><a style='color:#7dd3fc' href='/'>بازگشت</a></body></html>"), 503
            return func(*args, **kwargs)
        return wrapper
    return decorator


def family_album_status(user_id):
    with db_connect() as conn:
        row = conn.execute("SELECT failed_attempts,banned_until,reason FROM family_album_access WHERE user_id=?", (user_id,)).fetchone()
        setting = conn.execute("SELECT password_hash FROM family_album_settings WHERE id=1").fetchone()
    if row and row["banned_until"]:
        try:
            expiry = datetime.fromisoformat(row["banned_until"])
            if expiry > datetime.now():
                return {"banned": True, "until": expiry, "reason": row["reason"] or "تلاش‌های ناموفق برای ورود"}, bool(setting)
            # After the 24-hour lock expires, grant a fresh set of attempts.
            with db_connect() as conn:
                conn.execute("UPDATE family_album_access SET failed_attempts=0,banned_until=NULL,reason=NULL WHERE user_id=?", (user_id,))
                conn.commit()
            row = None
        except ValueError:
            pass
    return {"banned": False, "attempts": row["failed_attempts"] if row else 0}, bool(setting)


def family_album_unlocked():
    expiry = session.get("family_album_unlocked_until")
    if not expiry:
        return False
    try:
        if datetime.fromisoformat(expiry) > datetime.now():
            return True
    except ValueError:
        pass
    session.pop("family_album_unlocked_until", None)
    return False


BANNED_PAGE = r"""
<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>دسترسی محدود شده</title><style>body{margin:0;min-height:100vh;display:grid;place-items:center;background:#0b1120;color:#fff;font-family:Tahoma;padding:18px}.box{max-width:430px;background:#172238;border:1px solid #293b56;border-radius:16px;padding:24px;text-align:center}.reason{background:#263750;padding:12px;border-radius:9px;line-height:2}button{padding:11px 18px;border:0;border-radius:8px;background:#2563eb;color:#fff;font:inherit;cursor:pointer;margin-top:12px}</style></head><body><main class="box"><h2>⛔ دسترسی شما موقتاً محدود شده</h2><p>دلیل محرومیت:</p><div class="reason">{{ reason }}</div><p>پایان محرومیت: {{ expires }}</p><form method="post" action="/logout"><button type="submit">خروج از حساب</button></form></main></body></html>
"""


LOGIN_PAGE = r"""
<!DOCTYPE html><html lang="fa" dir="rtl"><head>
<meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>ورود به شبکه</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#0b1120;color:#fff;font-family:Tahoma;display:flex;min-height:100vh;align-items:center;justify-content:center;padding:18px}
.card{width:100%;max-width:390px;background:#172238;border:1px solid #293b56;border-radius:16px;padding:24px}
h2{color:#38bdf8;text-align:center}input{width:100%;padding:13px;margin:8px 0;border:0;border-radius:8px;font-family:Tahoma}
button{width:100%;padding:12px;margin-top:10px;border:0;border-radius:8px;background:#2563eb;color:#fff;font-family:Tahoma;font-size:15px;cursor:pointer}
.switch{background:#475569}.error{color:#fca5a5;text-align:center;font-size:13px;min-height:20px}.error.success{color:#86efac}
.note{color:#94a3b8;font-size:12px;line-height:1.8}
</style></head><body><div class="card">
<h2>شبکه هوشمند من</h2><p style="text-align:center">برای ورود یا ساخت حساب اقدام کنید</p>
<div id="error" class="error {{ 'success' if success else '' }}">{{ error }}</div>
<form id="loginForm" method="POST" action="/login">
<input name="username" maxlength="30" placeholder="نام کاربری" required autocomplete="username">
<input name="password" type="password" placeholder="رمز عبور" required autocomplete="current-password">
<button type="submit">ورود</button></form>
<form id="registerForm" method="POST" action="/register" style="display:none">
<input name="username" maxlength="30" placeholder="نام کاربری دلخواه" required autocomplete="username">
<input name="password" type="password" minlength="8" placeholder="رمز عبور (حداقل ۸ نویسه)" required autocomplete="new-password">
<button type="submit">ثبت‌نام</button></form>
<button class="switch" onclick="toggleForms()" type="button" id="switchBtn">حساب ندارم، ثبت‌نام</button>
<p class="note">ثبت‌نام‌های جدید پس از تأیید مدیر فعال می‌شوند.</p><p class="note">حساب‌ها و سوابق روی همین رایانه و در شبکه محلی ذخیره می‌شوند. رمز عبور به‌صورت هش‌شده نگهداری می‌شود.</p>
</div><script>
let registering=false;
function toggleForms(){
 registering=!registering;
 document.getElementById('loginForm').style.display=registering?'none':'block';
 document.getElementById('registerForm').style.display=registering?'block':'none';
 document.getElementById('switchBtn').textContent=registering?'قبلاً حساب ساخته‌ام، ورود':'حساب ندارم، ثبت‌نام';
 document.getElementById('error').textContent='';
}
</script></body></html>
"""


@app.route("/login", methods=["GET", "POST"])
def login():
    if session.get("user_id"):
        return redirect("/")
    error = ""
    if request.method == "POST":
        username = str(request.form.get("username", "")).strip()
        password = str(request.form.get("password", ""))
        ip = request.remote_addr or "unknown"
        now = datetime.now()
        with db_connect() as conn:
            attempt = conn.execute("SELECT failures,locked_until FROM login_attempts WHERE username=? AND ip=?", (username.lower(), ip)).fetchone()
            if attempt and attempt["locked_until"]:
                try:
                    locked = datetime.fromisoformat(attempt["locked_until"])
                except ValueError:
                    locked = now
                if locked > now:
                    error = "به‌دلیل تلاش‌های ناموفق، ورود موقتاً محدود شده است. چند دقیقه دیگر دوباره تلاش کنید."
            user = None if error else conn.execute(
                "SELECT id,password_hash,approved,session_version,must_change_password FROM users WHERE username=? COLLATE NOCASE", (username,)
            ).fetchone()
            if not error and user and check_password_hash(user["password_hash"], password):
                if not user["approved"]:
                    error = "درخواست ثبت‌نام شما هنوز توسط مدیر تأیید نشده است."
                else:
                    conn.execute("DELETE FROM login_attempts WHERE username=? AND ip=?", (username.lower(), ip))
                    conn.execute("UPDATE users SET last_login=? WHERE id=?", (now.isoformat(timespec="seconds"), user["id"]))
                    conn.commit()
                    session.clear()
                    session["user_id"] = user["id"]
                    session["session_version"] = user["session_version"]
                    if user["must_change_password"]:
                        return redirect(url_for("change_password", required=1))
                    return redirect("/")
            elif not error:
                failures = (attempt["failures"] if attempt else 0) + 1
                locked_until = (now + __import__('datetime').timedelta(minutes=5)).isoformat(timespec="seconds") if failures >= 5 else None
                conn.execute("INSERT INTO login_attempts(username,ip,failures,locked_until) VALUES(?,?,?,?) ON CONFLICT(username,ip) DO UPDATE SET failures=excluded.failures,locked_until=excluded.locked_until", (username.lower(), ip, failures, locked_until))
                conn.commit()
                error = "نام کاربری یا رمز عبور اشتباه است."
    return render_template_string(LOGIN_PAGE, error=error)


@app.route("/register", methods=["POST"])
def register():
    username = str(request.form.get("username", "")).strip()
    password = str(request.form.get("password", ""))
    if len(username) < 3 or len(username) > 30 or not username.replace("_", "").isalnum():
        return render_template_string(LOGIN_PAGE, error="نام کاربری باید ۳ تا ۳۰ نویسه و فقط شامل حروف، عدد یا زیرخط باشد."), 400
    if len(password) < 8 or len(password) > 128:
        return render_template_string(LOGIN_PAGE, error="رمز عبور باید بین ۸ تا ۱۲۸ نویسه باشد."), 400
    try:
        with db_connect() as conn:
            cur = conn.execute(
                "INSERT INTO users (username,password_hash,created_at,is_admin,approved) VALUES (?,?,?,?,0)",
                (username, generate_password_hash(password), datetime.now().isoformat(timespec="seconds"), 0)
            )
            user_id = cur.lastrowid
            conn.execute("INSERT INTO registration_notifications(user_id,created_at) VALUES(?,?)", (user_id, datetime.now().isoformat(timespec="seconds")))
            conn.commit()
    except sqlite3.IntegrityError:
        return render_template_string(LOGIN_PAGE, error="این نام کاربری قبلاً ثبت شده است."), 409
    return render_template_string(LOGIN_PAGE, error="درخواست ثبت‌نام ثبت شد. پس از تأیید مدیر می‌توانید وارد شوید.", success=True), 202


@app.route("/account/password", methods=["GET", "POST"])
@login_required
def change_password():
    error = ""
    success = ""
    if request.method == "POST":
        current = request.form.get("current_password", "")
        new = request.form.get("new_password", "")
        confirm = request.form.get("confirm_password", "")
        with db_connect() as conn:
            user = conn.execute("SELECT password_hash FROM users WHERE id=?", (session["user_id"],)).fetchone()
            if not user or not check_password_hash(user["password_hash"], current):
                error = "رمز فعلی درست نیست."
            elif len(new) < 8 or len(new) > 128:
                error = "رمز جدید باید بین ۸ تا ۱۲۸ نویسه باشد."
            elif new != confirm:
                error = "تکرار رمز جدید با رمز واردشده یکسان نیست."
            elif check_password_hash(user["password_hash"], new):
                error = "رمز جدید باید با رمز فعلی متفاوت باشد."
            else:
                conn.execute("UPDATE users SET password_hash=?,must_change_password=0,session_version=session_version+1 WHERE id=?", (generate_password_hash(new), session["user_id"]))
                conn.commit()
                session.clear()
                success = "رمز عبور تغییر کرد. برای ادامه دوباره وارد شوید."
    return render_template_string(r'''<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>تغییر رمز</title><style>body{background:#0b1120;color:#fff;font-family:Tahoma;display:grid;place-items:center;min-height:100vh;padding:18px}.box{width:100%;max-width:420px;background:#172238;padding:22px;border-radius:15px}input,button{box-sizing:border-box;width:100%;padding:12px;margin:8px 0;border:0;border-radius:8px;font:inherit}input{background:#0b1426;color:white;border:1px solid #40516b}button{background:#2563eb;color:white}.err{color:#fca5a5}.ok{color:#86efac}a{color:#7dd3fc}</style></head><body><main class="box"><h2>تغییر رمز عبور</h2>{% if required %}<p>برای امنیت حساب، قبل از ادامه باید رمز موقت خود را تغییر دهید.</p>{% endif %}<p class="err">{{error}}</p><p class="ok">{{success}}</p>{% if not success %}<form method="post"><input type="password" name="current_password" placeholder="رمز فعلی یا موقت" required autocomplete="current-password"><input type="password" name="new_password" minlength="8" maxlength="128" placeholder="رمز جدید (حداقل ۸ نویسه)" required autocomplete="new-password"><input type="password" name="confirm_password" minlength="8" maxlength="128" placeholder="تکرار رمز جدید" required autocomplete="new-password"><button>ذخیره رمز جدید</button></form>{% endif %}<a href="/">بازگشت به صفحه اصلی</a></main></body></html>''', error=error, success=success, required=request.args.get("required") == "1")


@app.route("/account/logout-all", methods=["POST"])
@login_required
def logout_all_devices():
    with db_connect() as conn:
        conn.execute("UPDATE users SET session_version=session_version+1 WHERE id=?", (session["user_id"],))
        conn.commit()
    session.clear()
    return redirect(url_for("login"))

@app.route("/logout", methods=["POST"])
@login_required
def logout():
    session.clear()
    return redirect("/login")


@app.route("/profile")
@site_feature_required("profile")
@login_required
def profile():
    user = current_user()
    messages = read_messages()
    own_messages = [m for m in messages if m.get("user_id") == user["id"]]
    try:
        metadata = json.loads(FILES_META_FILE.read_text(encoding="utf-8")) if FILES_META_FILE.exists() else {}
    except (ValueError, OSError):
        metadata = {}
    own_files = []
    for filename, info in metadata.items():
        if info.get("user_id") == user["id"] and (UPLOAD_FOLDER / filename).is_file():
            own_files.append({"name": filename, "time": info.get("time", "")})
    own_files.sort(key=lambda x: x["time"], reverse=True)
    own_messages.reverse()
    return render_template_string(r"""
    <!DOCTYPE html><html lang="fa" dir="rtl"><head><meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1"><title>حساب من</title>
    <style>
    body{background:#0b1120;color:#fff;font-family:Tahoma;padding:18px;margin:0}
    .wrap{max-width:850px;margin:auto}.box{background:#172238;border:1px solid #293b56;border-radius:13px;padding:16px;margin:14px 0}
    a{color:#7dd3fc}li{margin:12px 0;overflow-wrap:anywhere}.muted{color:#94a3b8;font-size:12px}
    </style></head><body><div class="wrap">
    <h2>👤 حساب کاربری: {{ user["username"] }}</h2>
    <div class="box"><h3>📁 فایل‌های ارسال‌شده من ({{ own_files|length }})</h3>
    {% if own_files %}<ul>{% for f in own_files %}<li>{{ f.name }} <span class="muted">{{ f.time }}</span> | <a href="{{ url_for('download', name=f.name) }}">دانلود</a></li>{% endfor %}</ul>
    {% else %}<p>هنوز فایلی با این حساب ارسال نکرده‌اید.</p>{% endif %}</div>
    <div class="box"><h3>💬 پیام‌های من ({{ own_messages|length }})</h3>
    {% if own_messages %}<ul>{% for m in own_messages %}<li>{{ m.text }} <span class="muted">{{ m.time }}</span></li>{% endfor %}</ul>
    {% else %}<p>هنوز پیامی با این حساب ارسال نکرده‌اید.</p>{% endif %}</div>
    <div class="box"><h3>امنیت حساب</h3><p><a href="/account/password">تغییر رمز عبور</a></p><form method="post" action="/account/logout-all" onsubmit="return confirm('از تمام دستگاه‌ها خارج شوید؟')"><button>خروج از تمام دستگاه‌ها</button></form></div><p><a href="/">صفحه اصلی</a> | <a href="/chat">پیام‌رسان</a> | <a href="/files">مرکز فایل‌ها</a></p>
    </div></body></html>
    """, user=user, own_files=own_files, own_messages=own_messages)


def read_messages():
    try:
        if MESSAGES_FILE.exists():
            data = json.loads(MESSAGES_FILE.read_text(encoding="utf-8"))
            if isinstance(data, list):
                return data
    except (ValueError, OSError):
        pass
    return []


def save_messages(messages):
    MESSAGES_FILE.write_text(
        json.dumps(messages[-200:], ensure_ascii=False, indent=2),
        encoding="utf-8"
    )




def gregorian_to_jalali(gy, gm, gd):
    g_d_m = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    gy2 = gy + 1 if gm > 2 else gy

    days = (
        355666 + 365 * gy
        + (gy2 + 3) // 4
        - (gy2 + 99) // 100
        + (gy2 + 399) // 400
        + gd + g_d_m[gm - 1]
    )

    jy = -1595 + 33 * (days // 12053)
    days %= 12053
    jy += 4 * (days // 1461)
    days %= 1461

    if days > 365:
        jy += (days - 1) // 365
        days = (days - 1) % 365

    if days < 186:
        jm = 1 + days // 31
        jd = 1 + days % 31
    else:
        jm = 7 + (days - 186) // 30
        jd = 1 + (days - 186) % 30

    return jy, jm, jd


def persian_date(date_obj):
    jy, jm, jd = gregorian_to_jalali(
        date_obj.year, date_obj.month, date_obj.day
    )
    return f"{jy:04d}/{jm:02d}/{jd:02d}"
PRAYER_CACHE_FILE = BASE_DIR / "prayer_times_cache.json"

@app.route("/prayer-times")
@site_feature_required("prayer_times")
@login_required
def prayer_times_page():
    tehran_now = datetime.now(timezone(timedelta(hours=3, minutes=30)))
    api_date = tehran_now.strftime("%d-%m-%Y")
    cached = None
    try:
        if PRAYER_CACHE_FILE.exists():
            cached = json.loads(PRAYER_CACHE_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        cached = None

    data = None
    fresh = False
    cache_current = bool(cached and cached.get("date") == api_date)
    if not cache_current:
        query = urllib.parse.urlencode({"city": "Mashhad", "country": "Iran", "method": 7, "timezonestring": "Asia/Tehran"})
        url = f"https://api.aladhan.com/v1/timingsByCity/{api_date}?{query}"
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "KhaneNet/1.0", "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=8) as response:
                payload = json.loads(response.read().decode("utf-8"))
            if payload.get("code") == 200 and isinstance(payload.get("data", {}).get("timings"), dict):
                data = {
                    "date": api_date,
                    "timings": payload["data"]["timings"],
                    "gregorian": payload["data"].get("date", {}).get("gregorian", {}).get("date", ""),
                    "hijri": payload["data"].get("date", {}).get("hijri", {}).get("date", ""),
                    "updated_at": tehran_now.strftime("%Y-%m-%d %H:%M")
                }
                PRAYER_CACHE_FILE.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
                fresh = True
        except Exception:
            data = None
    if data is None and cached:
        data = cached

    labels = [
        ("Fajr", "اذان صبح"), ("Sunrise", "طلوع آفتاب"),
        ("Dhuhr", "اذان ظهر"), ("Asr", "اذان عصر"),
        ("Sunset", "غروب آفتاب"), ("Maghrib", "اذان مغرب"),
        ("Isha", "اذان عشا"), ("Midnight", "نیمه‌شب شرعی")
    ]
    return render_template_string('''<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>اوقات شرعی مشهد</title><style>body{margin:0;background:#101827;color:#f8fafc;font-family:Tahoma;padding:18px}.wrap{max-width:620px;margin:auto}.box{background:#1e293b;padding:18px;border-radius:16px;margin:12px 0}.times{display:grid;grid-template-columns:1fr 1fr;gap:10px}.item{background:#26364f;padding:14px;border-radius:12px;display:flex;justify-content:space-between;gap:8px}.time{font-weight:bold;color:#7dd3fc;direction:ltr}.muted{color:#aab8cc;font-size:13px;line-height:1.8}a{color:#7dd3fc}@media(max-width:420px){.times{grid-template-columns:1fr}}</style></head><body><main class="wrap"><h2>🕌 اوقات شرعی مشهد</h2><section class="box"><p>شهر: مشهد، ایران</p><p>تاریخ شمسی دستگاه: {{ local_date }}</p>{% if data %}<p>تاریخ میلادی: {{data.gregorian or '---'}} | تاریخ قمری: {{data.hijri or '---'}}</p><div class="times">{% for key,label in labels %}<div class="item"><span>{{label}}</span><span class="time">{{data.timings.get(key,'---')[:5]}}</span></div>{% endfor %}</div><p class="muted">{% if fresh %}اطلاعات امروز از سرویس محاسبه اوقات شرعی دریافت و ذخیره شد.{% elif cache_current %}اوقات شرعی امروز از حافظه ذخیره‌شده نمایش داده می‌شود.{% else %}اتصال به اینترنت برقرار نشد؛ زمان‌های ذخیره‌شده نمایش داده می‌شوند و ممکن است مربوط به روز دیگری باشند.{% endif %}</p><p class="muted">روش محاسبه: مؤسسه ژئوفیزیک دانشگاه تهران (روش ۷). ممکن است با جدول رسمی محل یا مسجد چند دقیقه اختلاف داشته باشد.</p>{% else %}<p>برای دریافت اوقات شرعی امروز، اتصال اینترنت روی لپ‌تاپ سرور لازم است. هنوز اطلاعاتی برای نمایش ذخیره نشده است.</p>{% endif %}<p><a href="/">بازگشت به صفحه اصلی</a></p></section></main></body></html>''', data=data, labels=labels, fresh=fresh, cache_current=cache_current, local_date=persian_date(tehran_now))


@app.route("/")
@login_required
def home():
    role, _ = user_role()
    with db_connect() as conn:
        settings = dict(conn.execute("SELECT key,value FROM site_settings").fetchall())
        upcoming = conn.execute("SELECT id,title FROM upcoming_features ORDER BY id DESC").fetchall()
        unread = conn.execute("SELECT COUNT(*) FROM admin_announcements a WHERE a.recipient_user_id=? AND NOT EXISTS (SELECT 1 FROM announcement_reads r WHERE r.announcement_id=a.id AND r.user_id=?)", (session["user_id"], session["user_id"])).fetchone()[0]
    html = (BASE_DIR / "index.html").read_text(encoding="utf-8")
    html = html.replace("<!--DYNAMIC_ROLE_CARDS-->", "<a class='card' href='/control'><h3>صفحه کنترل</h3><p>ابزارهای مجاز ادمین</p></a>" if role in ("admin","superadmin") else "")
    html = html.replace("<!--DYNAMIC_SUPERADMIN_CARD-->", "<a class='card' href='/admin'><h3>پنل مدیریت</h3><p>تنظیمات مدیر اصلی</p></a>" if role == "superadmin" else "")
    if settings.get("site_enabled", "1") != "1" and role != "superadmin":
        html = html.replace("شبکه محلی فعال", "سایت موقتاً غیرفعال")
        html = html.replace("فعال و در دسترس", "غیرفعال توسط مدیر")
    html = html.replace("<!--UPCOMING_FEATURES-->", "".join(f"<div class='card'><h3>{__import__('html').escape(x['title'])}</h3><p>به‌زودی...</p></div>" for x in upcoming))
    html = html.replace("<!--USER_NOTICE_CARD-->", "")
    html = html.replace("<!--UNREAD_COUNT-->", str(unread))
    return html


@app.route("/files")
@site_feature_required("files")
@login_required
def files():
    try:
        metadata = json.loads(FILES_META_FILE.read_text(encoding="utf-8")) if FILES_META_FILE.exists() else {}
    except (ValueError, OSError):
        metadata = {}
    file_list = [name for name, info in metadata.items()
                 if info.get("user_id") == session["user_id"] and (UPLOAD_FOLDER / name).is_file()]
    used_bytes = user_storage_bytes(session["user_id"])
    quota_bytes = USER_QUOTA_BYTES
    return render_template_string("""
    <!DOCTYPE html>
    <html lang="fa" dir="rtl">
    <head>
      <meta charset="UTF-8">
      <meta name="viewport" content="width=device-width, initial-scale=1">
      <title>مرکز فایل‌ها</title>
      <style>
        body{background:#101827;color:white;font-family:Tahoma;padding:25px}
        .box{background:#1e293b;padding:20px;border-radius:12px;margin-bottom:20px}
        button{background:#2563eb;color:white;padding:10px 20px;border:0;border-radius:8px}
        a{color:#60a5fa}
      </style>
    </head>
    <body>
      <h2>📁 مرکز فایل‌ها</h2>
      <div class="box">
        <h3>فضای حساب شما</h3>
        <p>{{ used_text }} از 500 MB مصرف شده است.</p>
        <div style="height:12px;background:#334155;border-radius:20px;overflow:hidden"><div style="height:100%;width:{{ percent }}%;background:#38bdf8"></div></div>
      </div>
      <div class="box">
        <h3>ارسال فایل</h3>
        <form action="/upload" method="POST" enctype="multipart/form-data">
          <input type="file" name="file" required><br><br>
          <button type="submit">آپلود فایل</button>
        </form>
      </div>
      <div class="box">
        <h3>فایل‌های موجود</h3>
        {% if file_list %}
          {% for name in file_list %}
            <p>📄 {{ name }} <a href="{{ url_for('download', name=name) }}">دانلود</a>
            <form style="display:inline" method="POST" action="{{ url_for('delete_own_file', name=name) }}" onsubmit="return confirm('این فایل حذف شود؟')"><button type="submit" style="background:#b91c1c;color:white;border:0;border-radius:6px;padding:6px 9px">حذف</button></form></p>
          {% endfor %}
        {% else %}
          <p>هنوز فایلی ارسال نشده است.</p>
        {% endif %}
      </div>
      <a href="/gallery">گالری تصاویر</a> | <a href="/storage">مدیریت فضا</a> | <a href="/">بازگشت به صفحه اصلی</a>
    </body>
    </html>
    """, file_list=file_list, used_text=format_bytes(used_bytes), percent=min(100, round(used_bytes / quota_bytes * 100, 1)))


@app.route("/upload", methods=["POST"])
@site_feature_required("files")
@login_required
def upload():
    if "file" not in request.files:
        return "فایلی انتخاب نشده است.", 400
    file = request.files["file"]
    if not file.filename:
        return "فایلی انتخاب نشده است.", 400
    filename = secure_filename(file.filename)
    if not filename:
        return "نام فایل معتبر نیست.", 400
    original = filename
    suffix = Path(filename).suffix
    stem = Path(filename).stem
    if (UPLOAD_FOLDER / filename).exists():
        filename = f"{stem}_{uuid.uuid4().hex[:8]}{suffix}"
    file.stream.seek(0, 2)
    incoming_size = file.stream.tell()
    file.stream.seek(0)
    if user_storage_bytes(session["user_id"]) + incoming_size > USER_QUOTA_BYTES:
        return "سهمیه ۵۰۰ مگابایتی حساب شما پر شده است. ابتدا بعضی فایل‌ها را حذف کنید.", 413
    file.save(UPLOAD_FOLDER / filename)
    metadata = read_file_metadata()
    metadata[filename] = {
        "user_id": session["user_id"],
        "username": current_user()["username"],
        "time": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "original_name": original
    }
    save_file_metadata(metadata)
    return redirect("/files")


@app.route("/delete-file/<path:name>", methods=["POST"])
@site_feature_required("files")
@login_required
def delete_own_file(name):
    filename = secure_filename(name)
    if not filename or filename != name:
        return "نام فایل نامعتبر است.", 400
    metadata = read_file_metadata()
    info = metadata.get(filename)
    if not info or info.get("user_id") != session["user_id"]:
        return "به این فایل دسترسی ندارید.", 403
    try:
        (UPLOAD_FOLDER / filename).unlink(missing_ok=True)
    except OSError:
        return "حذف فایل انجام نشد.", 500
    metadata.pop(filename, None)
    save_file_metadata(metadata)
    return redirect("/files")


@app.route("/download/<path:name>")
@site_feature_required("files")
@login_required
def download(name):
    filename = secure_filename(name)
    if not filename or filename != name:
        return "نام فایل نامعتبر است.", 400
    try:
        metadata = json.loads(FILES_META_FILE.read_text(encoding="utf-8")) if FILES_META_FILE.exists() else {}
    except (ValueError, OSError):
        metadata = {}
    info = metadata.get(filename)
    if not info or info.get("user_id") != session["user_id"]:
        return "این فایل متعلق به حساب شما نیست یا دسترسی ندارد.", 403
    return send_from_directory(UPLOAD_FOLDER, filename, as_attachment=True)


@app.route("/chat")
@site_feature_required("chat")
@login_required
def chat():
    return render_template_string(r"""
<!DOCTYPE html>
<html lang="fa" dir="rtl">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>پیام‌رسان داخلی</title>
<style>
  *{box-sizing:border-box}
  body{background:#101827;color:white;font-family:Tahoma;padding:15px;margin:0}
  .box{background:#1e293b;padding:15px;border-radius:12px;margin-bottom:15px}
  input{width:100%;padding:12px;margin:5px 0;border-radius:8px;border:0}
  button{background:#2563eb;color:white;padding:9px 12px;border:0;border-radius:8px;cursor:pointer}
  button.secondary{background:#475569}
  button.danger{background:#b91c1c}
  #messages{height:48vh;min-height:260px;overflow-y:auto}
  .message{background:#334155;padding:11px;margin:9px 0;border-radius:9px;overflow-wrap:anywhere}
  .time{color:#cbd5e1;font-size:11px;margin-top:7px}
  .actions{display:flex;gap:6px;flex-wrap:wrap;margin-top:9px}
  .actions button{width:auto;font-size:12px}
  .reply-preview{background:#1e293b;border-right:3px solid #60a5fa;padding:7px;margin:7px 0;border-radius:5px;font-size:12px}
  #onlineList{font-size:13px;color:#bbf7d0}
  #replyBar{display:none;background:#334155;padding:9px;border-radius:8px;margin-bottom:8px}
  #replyBar button{float:left}
  .muted{color:#94a3b8;font-size:12px}
</style>
</head>
<body>
<h2>💬 پیام‌رسان داخلی</h2>

<div class="box">
  <input id="username" maxlength="30" value="{{ current_username }}" readonly>
  <div class="muted">با حساب کاربری خود وارد شده‌اید.</div>
</div>

<div class="box">
  <strong>🟢 کاربران آنلاین</strong>
  <div id="onlineList">در حال بررسی...</div>
</div>

<div class="box" id="messages">در حال دریافت پیام‌ها...</div>

<div class="box">
  <div id="replyBar">
    <span id="replyText"></span>
    <button class="secondary" onclick="cancelReply()">لغو</button>
  </div>
  <input id="message" placeholder="پیام خود را بنویسید">
  <button onclick="sendMessage()" style="width:100%">ارسال پیام</button>
</div>

<a href="/" style="color:#60a5fa">بازگشت به صفحه اصلی</a>

<script>
const messagesBox = document.getElementById("messages");
const usernameInput = document.getElementById("username");
usernameInput.value = {{ current_username|tojson }};
let replyTo = null;
let knownMessages = [];

usernameInput.addEventListener("change", () => {
  heartbeat();
});

function cancelReply() {
  replyTo = null;
  document.getElementById("replyBar").style.display = "none";
}

function startReply(item) {
  replyTo = item.id;
  document.getElementById("replyText").textContent = "پاسخ به " + item.name + ": " + item.text;
  document.getElementById("replyBar").style.display = "block";
  document.getElementById("message").focus();
}

async function sendMessage() {
  const name = usernameInput.value.trim();
  const text = document.getElementById("message").value.trim();
  if (!name || !text) {
    alert("نام و متن پیام را وارد کنید.");
    return;
  }
  const response = await fetch("/api/messages", {
    method: "POST",
    headers: {"Content-Type":"application/json"},
    body: JSON.stringify({text, reply_to:replyTo})
  });
  if (response.ok) {
    document.getElementById("message").value = "";
    cancelReply();
    loadMessages();
  } else {
    alert("ارسال پیام ناموفق بود.");
  }
}

async function editMessage(item) {
  const updated = prompt("متن جدید پیام را وارد کنید:", item.text);
  if (updated === null || !updated.trim()) return;
  const response = await fetch("/api/messages/" + encodeURIComponent(item.id), {
    method:"PATCH",
    headers:{"Content-Type":"application/json"},
    body:JSON.stringify({text:updated.trim()})
  });
  if (!response.ok) alert("ویرایش پیام انجام نشد.");
  loadMessages();
}

async function deleteMessage(item) {
  if (!confirm("این پیام حذف شود؟")) return;
  const response = await fetch("/api/messages/" + encodeURIComponent(item.id), {
    method:"DELETE",
    headers:{"Content-Type":"application/json"},
    body:JSON.stringify({})
  });
  if (!response.ok) alert("حذف پیام انجام نشد.");
  loadMessages();
}

function renderMessages(data) {
  messagesBox.replaceChildren();
  if (!data.length) {
    messagesBox.textContent = "هنوز پیامی ارسال نشده است.";
    return;
  }
  data.forEach(item => {
    const div = document.createElement("div");
    div.className = "message";

    const title = document.createElement("strong");
    title.textContent = item.name + (item.edited ? " (ویرایش‌شده)" : "") + ": ";
    const text = document.createElement("span");
    text.textContent = item.text;
    div.append(title, text);

    if (item.reply_text) {
      const preview = document.createElement("div");
      preview.className = "reply-preview";
      preview.textContent = "در پاسخ به " + item.reply_name + ": " + item.reply_text;
      div.appendChild(preview);
    }

    const time = document.createElement("div");
    time.className = "time";
    time.textContent = item.time;
    div.appendChild(time);

    const actions = document.createElement("div");
    actions.className = "actions";

    const copy = document.createElement("button");
    copy.className = "secondary";
    copy.textContent = "📋 کپی";
    copy.onclick = async () => {
      try {
        await navigator.clipboard.writeText(item.text);
      } catch(e) {
        const area = document.createElement("textarea");
        area.value = item.text;
        document.body.appendChild(area);
        area.select();
        document.execCommand("copy");
        area.remove();
      }
      copy.textContent = "✓ کپی شد";
      setTimeout(() => copy.textContent = "📋 کپی", 1200);
    };
    actions.appendChild(copy);

    const reply = document.createElement("button");
    reply.className = "secondary";
    reply.textContent = "↩ پاسخ";
    reply.onclick = () => startReply(item);
    actions.appendChild(reply);

    if (item.user_id === {{ session_user_id|tojson }}) {
      const edit = document.createElement("button");
      edit.textContent = "✏️ ویرایش";
      edit.onclick = () => editMessage(item);
      actions.appendChild(edit);

      const del = document.createElement("button");
      del.className = "danger";
      del.textContent = "🗑 حذف";
      del.onclick = () => deleteMessage(item);
      actions.appendChild(del);
    }

    div.appendChild(actions);
    messagesBox.appendChild(div);
  });
  messagesBox.scrollTop = messagesBox.scrollHeight;
}

async function loadMessages() {
  try {
    const response = await fetch("/api/messages");
    const data = await response.json();
    if (JSON.stringify(data) !== JSON.stringify(knownMessages)) {
      knownMessages = data;
      renderMessages(data);
    }
  } catch(e) {
    messagesBox.textContent = "ارتباط با سرور برقرار نشد.";
  }
}

async function heartbeat() {
  const name = usernameInput.value.trim();
  if (!name) return;
  try {
    await fetch("/api/presence", {
      method:"POST",
      headers:{"Content-Type":"application/json"},
      body:JSON.stringify({})
    });
    const response = await fetch("/api/presence");
    const users = await response.json();
    const list = document.getElementById("onlineList");
    list.replaceChildren();
    if (!users.length) {
      list.textContent = "فعلاً کاربری آنلاین نیست.";
    } else {
      users.forEach(user => {
        const row = document.createElement("div");
        row.textContent = "🟢 " + user.name;
        list.appendChild(row);
      });
    }
  } catch(e) {
    document.getElementById("onlineList").textContent = "وضعیت آنلاین در دسترس نیست.";
  }
}

loadMessages();
heartbeat();
setInterval(loadMessages, 2000);
setInterval(heartbeat, 5000);
window.addEventListener("beforeunload", () => {
  // حضور کاربر با گذشت مهلت خودکار منقضی می‌شود.
});
</script>
</body>
</html>
""", current_username=current_user()["username"], session_user_id=session["user_id"])


@app.route("/api/messages", methods=["GET", "POST"])
@site_feature_required("chat")
@login_required
def api_messages():
    if request.method == "GET":
        with lock:
            return jsonify(read_messages())

    data = request.get_json(silent=True) or {}
    name = str(data.get("name", "")).strip()[:30]
    message_text = str(data.get("text", "")).strip()[:1000]
    user = current_user()
    user_id = user["id"]
    name = user["username"]
    reply_to = data.get("reply_to")

    if not message_text:
        return jsonify({"status": "error", "message": "اطلاعات ناقص است"}), 400

    with lock:
        messages = read_messages()
        reply_name = ""
        reply_text = ""
        if reply_to:
            for old in messages:
                if old.get("id") == reply_to:
                    reply_name = old.get("name", "")
                    reply_text = old.get("text", "")[:180]
                    break

        messages.append({
            "id": uuid.uuid4().hex,
            "owner_id": str(user_id),
            "user_id": user_id,
            "name": name,
            "text": message_text,
            "time": datetime.now().strftime("%H:%M:%S"),
            "reply_to": reply_to,
            "reply_name": reply_name,
            "reply_text": reply_text,
            "edited": False
        })
        save_messages(messages)

    return jsonify({"status": "success"})


@app.route("/api/messages/<message_id>", methods=["PATCH", "DELETE"])
@site_feature_required("chat")
@login_required
def modify_message(message_id):
    data = request.get_json(silent=True) or {}
    user_id = session["user_id"]

    with lock:
        messages = read_messages()
        target = next((m for m in messages if m.get("id") == message_id), None)
        if not target:
            return jsonify({"status": "not_found"}), 404
        if target.get("user_id") != user_id:
            return jsonify({"status": "forbidden"}), 403

        if request.method == "PATCH":
            new_text = str(data.get("text", "")).strip()[:1000]
            if not new_text:
                return jsonify({"status": "error"}), 400
            target["text"] = new_text
            target["edited"] = True
            target["time"] = datetime.now().strftime("%H:%M:%S")
        else:
            messages.remove(target)

        save_messages(messages)

    return jsonify({"status": "success"})


@app.route("/api/presence", methods=["GET", "POST"])
@site_feature_required("chat")
@login_required
def presence():
    now = time.time()
    with lock:
        expired = [key for key, value in online_users.items()
                   if now - value["last_seen"] > ONLINE_TIMEOUT]
        for key in expired:
            online_users.pop(key, None)

        if request.method == "POST":
            user = current_user()
            owner_id = str(user["id"])
            name = user["username"]
            online_users[owner_id] = {"name": name, "last_seen": now}

        users = [{"name": value["name"]} for value in online_users.values()]
        return jsonify(users)


@app.route("/family-photos", methods=["GET", "POST"])
@site_feature_required("family_album")
@login_required
def family_photos():
    user_id = session["user_id"]
    status, configured = family_album_status(user_id)
    if status["banned"]:
        return render_template_string(r"""<!doctype html><html lang="fa" dir="rtl"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>آلبوم قفل است</title><style>body{background:#0b1020;color:#fff;font-family:Tahoma;display:grid;place-items:center;min-height:100vh;padding:18px}.box{max-width:440px;background:#17243d;padding:25px;border-radius:16px;text-align:center;line-height:2}a{color:#7dc4ff}</style><div class="box"><h2>🔒 دسترسی آلبوم موقتاً بسته است</h2><p>به دلیل چند تلاش ناموفق یا محرومیت مدیر، دسترسی شما محدود شده است.</p><p>پایان محرومیت: <b>{{ until }}</b></p><p>دلیل: {{ reason }}</p><a href="/">بازگشت به صفحه اصلی</a></div></html>""", until=status["until"].strftime("%Y/%m/%d - %H:%M"), reason=status["reason"]), 403

    if not configured:
        return render_template_string(r"""<!doctype html><html lang="fa" dir="rtl"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>آلبوم خانوادگی</title><style>body{background:#0b1020;color:#fff;font-family:Tahoma;display:grid;place-items:center;min-height:100vh;padding:18px}.box{max-width:440px;background:#17243d;padding:25px;border-radius:16px;text-align:center;line-height:2}a{color:#7dc4ff}</style><div class="box"><h2>آلبوم خانوادگی هنوز قفل‌گذاری نشده</h2><p>مدیر شبکه باید ابتدا رمز مشترک آلبوم را در پنل مدیریت تعیین کند.</p><a href="/">بازگشت</a></div></html>""")

    if not family_album_unlocked():
        error = ""
        if request.method == "POST":
            supplied = request.form.get("password", "")
            with db_connect() as conn:
                setting = conn.execute("SELECT password_hash FROM family_album_settings WHERE id=1").fetchone()
                row = conn.execute("SELECT failed_attempts FROM family_album_access WHERE user_id=?", (user_id,)).fetchone()
                attempts = row["failed_attempts"] if row else 0
                if setting and check_password_hash(setting["password_hash"], supplied):
                    conn.execute("INSERT INTO family_album_access(user_id,failed_attempts,banned_until,reason) VALUES(?,0,NULL,NULL) ON CONFLICT(user_id) DO UPDATE SET failed_attempts=0,banned_until=NULL,reason=NULL", (user_id,))
                    conn.commit()
                    session["family_album_unlocked_until"] = datetime.fromtimestamp(datetime.now().timestamp() + 15*60).isoformat(timespec="seconds")
                    return redirect(url_for("family_photos"))
                attempts += 1
                if attempts > 3:
                    until = datetime.fromtimestamp(datetime.now().timestamp() + 24*60*60).isoformat(timespec="seconds")
                    conn.execute("INSERT INTO family_album_access(user_id,failed_attempts,banned_until,reason) VALUES(?,?,?,?) ON CONFLICT(user_id) DO UPDATE SET failed_attempts=excluded.failed_attempts,banned_until=excluded.banned_until,reason=excluded.reason", (user_id, attempts, until, "بیش از سه بار وارد کردن رمز اشتباه"))
                    conn.commit()
                    return redirect(url_for("family_photos"))
                conn.execute("INSERT INTO family_album_access(user_id,failed_attempts,banned_until,reason) VALUES(?,?,NULL,NULL) ON CONFLICT(user_id) DO UPDATE SET failed_attempts=excluded.failed_attempts", (user_id, attempts))
                conn.commit()
                error = f"رمز اشتباه است. {3-attempts} فرصت دیگر باقی مانده است."
        return render_template_string(r"""<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>ورود به آلبوم خانوادگی</title><style>*{box-sizing:border-box}body{margin:0;background:#0b1020;color:#fff;font-family:Tahoma;display:grid;place-items:center;min-height:100vh;padding:18px}.box{width:100%;max-width:390px;background:#17243d;border:1px solid #293b56;border-radius:17px;padding:25px;text-align:center}.lock{font-size:42px}input,button{width:100%;padding:13px;border:0;border-radius:9px;margin-top:12px;font:inherit}input{background:#0b1426;color:white;border:1px solid #40516b}button{background:#2563eb;color:white;cursor:pointer}.error{color:#fca5a5;font-size:13px}a{color:#7dc4ff}</style></head><body><main class="box"><div class="lock">🔐</div><h2>عکس‌های خانوادگی</h2><p>برای مشاهده آلبوم، رمز مشترک خانواده را وارد کنید.</p><form method="post"><input type="password" name="password" placeholder="رمز آلبوم" required autofocus><button>باز کردن آلبوم</button></form><p class="error">{{ error }}</p><p><a href="/">بازگشت به صفحه اصلی</a></p></main></body></html>""", error=error)

    if request.method == "POST":
        uploaded = request.files.get("photo")
        if uploaded and uploaded.filename:
            filename = secure_filename(uploaded.filename)
            if not filename or Path(filename).suffix.lower() not in GALLERY_EXTENSIONS:
                return "فقط فایل‌های تصویری مجاز هستند.", 400
            stem, suffix = Path(filename).stem, Path(filename).suffix.lower()
            target = FAMILY_ALBUM_DIR / filename
            counter = 1
            while target.exists():
                target = FAMILY_ALBUM_DIR / f"{stem}_{counter}{suffix}"
                counter += 1
            uploaded.save(target)
            return redirect(url_for("family_photos"))

    photos = sorted([f.name for f in FAMILY_ALBUM_DIR.iterdir() if f.is_file() and f.suffix.lower() in GALLERY_EXTENSIONS])
    return render_template_string(r"""<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>عکس‌های خانوادگی</title><style>*{box-sizing:border-box}body{margin:0;padding:18px;background:#0b1020;color:#eef4ff;font-family:Tahoma}.wrap{max-width:1100px;margin:auto}.top,.upload{background:#17243d;padding:16px;border-radius:13px;margin-bottom:16px}.top{display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap}.muted{color:#9aabc4;font-size:12px}a{color:#7dc4ff}.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(170px,1fr));gap:13px}.tile{background:#17243d;border-radius:12px;overflow:hidden}.tile img{width:100%;height:180px;object-fit:cover;display:block;cursor:pointer}.tile p{padding:8px;font-size:12px;overflow-wrap:anywhere}input,button{padding:10px;border-radius:8px;border:0;font:inherit}button{background:#2563eb;color:white}.viewer{display:none;position:fixed;inset:0;background:#000e;align-items:center;justify-content:center;padding:15px}.viewer img{max-width:95vw;max-height:85vh;object-fit:contain}.viewer button{position:absolute;top:15px;left:15px}</style></head><body><main class="wrap"><section class="top"><div><h2>🔐 عکس‌های خانوادگی</h2><p class="muted">این بخش فقط با رمز مشترک قابل مشاهده است. قفل دسترسی پس از ۱۵ دقیقه دوباره فعال می‌شود.</p></div><a href="/">صفحه اصلی</a></section><section class="upload"><form method="post" enctype="multipart/form-data"><label>افزودن عکس: <input type="file" name="photo" accept="image/*" required></label> <button>بارگذاری عکس</button></form></section>{% if photos %}<div class="grid">{% for name in photos %}<div class="tile"><img loading="lazy" src="{{ url_for('family_photo_file',name=name) }}" onclick="viewPhoto(this.src)" alt="عکس خانوادگی"><p>{{ name }}</p></div>{% endfor %}</div>{% else %}<section class="top">هنوز عکسی به آلبوم اضافه نشده است.</section>{% endif %}</main><div class="viewer" id="viewer" onclick="this.style.display='none'"><button>بستن ✕</button><img id="large" alt="عکس"></div><script>function viewPhoto(src){document.getElementById('large').src=src;document.getElementById('viewer').style.display='flex'}</script></body></html>""", photos=photos)


@app.route("/family-photos/image/<path:name>")
@site_feature_required("family_album")
@login_required
def family_photo_file(name):
    status, configured = family_album_status(session["user_id"])
    filename = secure_filename(name)
    if status["banned"] or not configured or not family_album_unlocked() or not filename or filename != name or Path(filename).suffix.lower() not in GALLERY_EXTENSIONS:
        return "دسترسی مجاز نیست.", 403
    if not (FAMILY_ALBUM_DIR / filename).is_file():
        return "تصویر پیدا نشد.", 404
    return send_from_directory(FAMILY_ALBUM_DIR, filename, as_attachment=False)


@app.route("/gallery")
@site_feature_required("files")
@login_required
def gallery():
    metadata = read_file_metadata()
    images = []
    for filename, info in metadata.items():
        path = UPLOAD_FOLDER / filename
        if path.is_file() and Path(filename).suffix.lower() in GALLERY_EXTENSIONS:
            images.append({"name": filename, "owner": info.get("username", "کاربر"), "time": info.get("time", "")})
    images.sort(key=lambda x: x["time"], reverse=True)
    return render_template_string(r'''<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>گالری تصاویر</title><style>
    *{box-sizing:border-box}body{margin:0;padding:18px;background:#0b1020;color:#eef4ff;font-family:Tahoma}.wrap{max-width:1100px;margin:auto}.top{display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap}.muted{color:#91a2bd;font-size:12px}a{color:#7dc4ff}.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(170px,1fr));gap:14px;margin-top:20px}.tile{background:#17243d;border:1px solid #293b56;border-radius:14px;overflow:hidden}.tile img{width:100%;height:155px;object-fit:cover;display:block;cursor:pointer}.info{padding:10px;font-size:12px;overflow-wrap:anywhere}.empty{padding:28px;background:#17243d;border-radius:14px;text-align:center}.viewer{display:none;position:fixed;inset:0;background:#000e;z-index:5;align-items:center;justify-content:center;padding:18px}.viewer img{max-width:95vw;max-height:85vh;object-fit:contain}.viewer button{position:absolute;top:15px;left:15px;padding:10px 15px;border:0;border-radius:9px;background:#334155;color:white}
    </style></head><body><main class="wrap"><div class="top"><div><h2>🖼️ گالری تصاویر</h2><p class="muted">تصاویر ارسال‌شده به شبکه</p></div><a href="/">بازگشت به صفحه اصلی</a></div>
    {% if images %}<div class="grid">{% for item in images %}<article class="tile"><img loading="lazy" src="{{ url_for('gallery_image', name=item.name) }}" alt="{{ item.name }}" onclick="showImage(this.src)"><div class="info"><b>{{ item.name }}</b><p class="muted">ارسال‌کننده: {{ item.owner }}<br>{{ item.time }}</p></div></article>{% endfor %}</div>{% else %}<div class="empty">هنوز تصویری در شبکه بارگذاری نشده است.</div>{% endif %}</main><div class="viewer" id="viewer" onclick="this.style.display='none'"><button>بستن ✕</button><img id="large" alt="تصویر بزرگ"></div><script>function showImage(src){document.getElementById('large').src=src;document.getElementById('viewer').style.display='flex'}</script></body></html>''', images=images)


@app.route("/gallery/image/<path:name>")
@site_feature_required("files")
@login_required
def gallery_image(name):
    filename = secure_filename(name)
    if not filename or filename != name or Path(filename).suffix.lower() not in GALLERY_EXTENSIONS:
        return "تصویر معتبر نیست.", 404
    metadata = read_file_metadata()
    if filename not in metadata or not (UPLOAD_FOLDER / filename).is_file():
        return "تصویر پیدا نشد.", 404
    return send_from_directory(UPLOAD_FOLDER, filename, as_attachment=False)


@app.route("/storage")
@site_feature_required("storage")
@login_required
def storage():
    used = user_storage_bytes(session["user_id"])
    percent = min(100, round(used / USER_QUOTA_BYTES * 100, 1))
    return render_template_string(r'''<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>مدیریت فضا</title><style>body{background:#0b1020;color:#eef4ff;font-family:Tahoma;padding:20px}.box{max-width:700px;margin:20px auto;background:#17243d;padding:22px;border-radius:15px}a{color:#7dc4ff}.bar{height:16px;background:#334155;border-radius:20px;overflow:hidden}.fill{height:100%;background:linear-gradient(90deg,#38bdf8,#9274ff)}</style></head><body><div class="box"><h2>💾 فضای ذخیره‌سازی من</h2><h3>{{ used }} از 500 MB</h3><div class="bar"><div class="fill" style="width:{{ percent }}%"></div></div><p>{{ percent }}٪ از سهمیه حساب استفاده شده است.</p><p>سهمیه هر حساب: ۵۰۰ مگابایت</p><a href="/files">مدیریت فایل‌ها</a> | <a href="/">صفحه اصلی</a></div></body></html>''', used=format_bytes(used), percent=percent)


@app.route("/private-chat")
@site_feature_required("private_chat")
@login_required
def private_chat():
    with db_connect() as conn:
        users = conn.execute("SELECT id, username FROM users WHERE id != ? ORDER BY username", (session["user_id"],)).fetchall()
    return render_template_string(r'''<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>گفت‌وگوی خصوصی</title><style>
    *{box-sizing:border-box}body{margin:0;padding:16px;background:#0b1020;color:#eef4ff;font-family:Tahoma}.wrap{max-width:850px;margin:auto}.box{background:#17243d;padding:16px;border-radius:14px;margin:12px 0}select,input{width:100%;padding:12px;border:0;border-radius:8px;margin:7px 0;font:inherit}button{padding:11px 16px;border:0;border-radius:8px;background:#2563eb;color:white;font:inherit;cursor:pointer}#msgs{height:50vh;min-height:260px;overflow:auto}.msg{padding:11px;background:#263750;border-radius:9px;margin:9px 0;overflow-wrap:anywhere}.muted{color:#9aabc4;font-size:11px}a{color:#7dc4ff}
    </style></head><body><main class="wrap"><h2>✉️ گفت‌وگوی خصوصی</h2><div class="box"><label>انتخاب مخاطب</label><select id="peer"><option value="">یک کاربر انتخاب کنید</option>{% for u in users %}<option value="{{ u.id }}">{{ u.username }}</option>{% endfor %}</select><div id="msgs">برای شروع، یک مخاطب انتخاب کنید.</div><input id="txt" maxlength="1000" placeholder="پیام خصوصی..."><button onclick="sendDM()" style="width:100%">ارسال پیام</button></div><a href="/">بازگشت به صفحه اصلی</a></main><script>
    const peer=document.getElementById('peer'), box=document.getElementById('msgs');let last='';async function loadDM(){if(!peer.value){box.textContent='برای شروع، یک مخاطب انتخاب کنید.';return}try{let r=await fetch('/api/private-messages?peer='+encodeURIComponent(peer.value));let d=await r.json();let sig=JSON.stringify(d);if(sig===last)return;last=sig;box.replaceChildren();if(!d.length){box.textContent='هنوز پیامی بین شما ردوبدل نشده است.';return}d.forEach(m=>{let el=document.createElement('div');el.className='msg';let b=document.createElement('b');b.textContent=m.mine?'شما: ':m.sender+': ';let t=document.createElement('span');t.textContent=m.text;let tm=document.createElement('div');tm.className='muted';tm.textContent=m.time;el.append(b,t,tm);box.append(el)});box.scrollTop=box.scrollHeight}catch(e){box.textContent='ارتباط با سرور برقرار نشد.'}}async function sendDM(){if(!peer.value){alert('ابتدا مخاطب را انتخاب کنید.');return}let text=document.getElementById('txt').value.trim();if(!text)return;let r=await fetch('/api/private-messages',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({peer_id:peer.value,text})});if(r.ok){document.getElementById('txt').value='';last='';loadDM()}else alert('ارسال پیام ناموفق بود.')}peer.addEventListener('change',()=>{last='';loadDM()});loadDM();setInterval(loadDM,2500);
    </script></body></html>''', users=users)


@app.route("/api/private-messages", methods=["GET", "POST"])
@site_feature_required("private_chat")
@login_required
def api_private_messages():
    me = session["user_id"]
    if request.method == "GET":
        try:
            peer = int(request.args.get("peer", "0"))
        except ValueError:
            return jsonify([])
        with db_connect() as conn:
            rows = conn.execute('''SELECT pm.*, u.username AS sender FROM private_messages pm JOIN users u ON u.id=pm.sender_id\n                WHERE (sender_id=? AND recipient_id=?) OR (sender_id=? AND recipient_id=?) ORDER BY pm.id LIMIT 300''', (me, peer, peer, me)).fetchall()
            conn.execute("UPDATE private_messages SET read_at=? WHERE sender_id=? AND recipient_id=? AND read_at IS NULL", (datetime.now().isoformat(timespec="seconds"), peer, me))
        return jsonify([{"id":r["id"],"sender":r["sender"],"text":r["text"],"time":r["created_at"],"mine":r["sender_id"]==me} for r in rows])
    data = request.get_json(silent=True) or {}
    try:
        peer = int(data.get("peer_id", 0))
    except (ValueError, TypeError):
        return jsonify({"error":"مخاطب نامعتبر"}), 400
    text_value = str(data.get("text", "")).strip()[:1000]
    if peer == me or not text_value:
        return jsonify({"error":"اطلاعات نامعتبر"}), 400
    with db_connect() as conn:
        exists = conn.execute("SELECT id FROM users WHERE id=?", (peer,)).fetchone()
        if not exists:
            return jsonify({"error":"کاربر پیدا نشد"}), 404
        conn.execute("INSERT INTO private_messages(sender_id,recipient_id,text,created_at) VALUES(?,?,?,?)", (me, peer, text_value, datetime.now().strftime("%Y-%m-%d %H:%M:%S")))
        conn.commit()
    return jsonify({"status":"success"})


@app.route("/manifest.webmanifest")
def pwa_manifest():
    return send_from_directory(BASE_DIR,"manifest.webmanifest",mimetype="application/manifest+json")

@app.route("/sw.js")
def pwa_service_worker():
    response=send_from_directory(BASE_DIR,"sw.js",mimetype="application/javascript")
    response.headers["Service-Worker-Allowed"]="/"
    response.headers["Cache-Control"]="no-cache"
    return response

@app.route("/control")
@login_required
def admin_control():
    role, perms = user_role()
    if role not in ("admin", "superadmin"):
        return "این صفحه فقط برای ادمین‌هاست.", 403
    return render_template_string("""<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><title>صفحه کنترل</title><style>body{background:#0b1020;color:#eef4ff;font-family:Tahoma;padding:20px}.box{background:#17243d;padding:18px;border-radius:12px;margin:12px auto;max-width:760px}a{color:#7dd3fc}</style><main class='box'><h2>صفحه کنترل ادمین</h2><p>نقش: {{ 'مدیر اصلی' if role=='superadmin' else 'ادمین محدود' }}</p><ul>{% if role=='superadmin' or 'users' in perms %}<li><a href='/admin/users-view'>مشاهده نام کاربران</a></li>{% endif %}{% if role=='superadmin' or 'files' in perms %}<li><a href='/files'>مرکز فایل‌ها</a></li><li><a href='/admin/file-tools'>ابزار مدیریت فایل</a></li>{% endif %}{% if role=='superadmin' or 'chat' in perms %}<li><a href='/chat'>پیام‌رسان</a></li><form method='post' action='/admin/chat/clear' onsubmit="return confirm('تمام پیام‌های عمومی پاک شوند؟')"><button>پاک کردن پیام‌های گروهی</button></form>{% endif %}{% if role=='superadmin' or 'suggestions' in perms %}<li><a href='/admin/suggestions'>مشاهده پیشنهادها</a></li>{% endif %}{% if role=='superadmin' or 'announcements' in perms %}<li><a href='/admin/send-announcement'>ارسال پیام خصوصی</a></li>{% endif %}{% if role=='superadmin' or 'upcoming' in perms %}<li><a href='/admin/upcoming-tools'>مدیریت قابلیت‌های آینده</a></li>{% endif %}{% if role=='superadmin' or 'site_settings' in perms %}<li><a href='/admin/site-settings'>کنترل قابلیت‌های سایت</a></li>{% endif %}</ul><a href='/'>بازگشت</a></main></html>""", role=role, perms=perms)

@app.route("/admin/file-tools")
@permission_required("files")
def admin_file_tools():
    metadata=read_file_metadata(); rows=[]
    for filename,info in metadata.items():
        path=UPLOAD_FOLDER/filename
        if path.is_file(): rows.append({"name":filename,"owner":info.get("username","نامشخص"),"size":format_bytes(path.stat().st_size)})
    return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><h2>مدیریت فایل‌ها</h2>{% for f in rows %}<p>{{f.name}} | {{f.owner}} | {{f.size}} <form style='display:inline' method='post' action='/admin/file/{{f.name}}/delete'><button>حذف</button></form></p>{% else %}<p>فایلی وجود ندارد.</p>{% endfor %}<a href='/control' style='color:#7dd3fc'>بازگشت</a></body></html>",rows=rows)

@app.route("/admin/users-view")
@permission_required("users")
def admin_users_view():
    with db_connect() as conn:
        rows=conn.execute("SELECT username FROM users ORDER BY username").fetchall()
    return render_template_string("<html lang='fa' dir='rtl'><meta charset='utf-8'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><h2>نام کاربران</h2>{% for r in rows %}<p>{{r.username}}</p>{% endfor %}<a href='/control'>بازگشت</a></body></html>", rows=rows)

@app.route("/suggest", methods=["POST"])
@login_required
def submit_suggestion():
    name=request.form.get("name", "").strip()[:60]
    body=request.form.get("body", "").strip()[:2000]
    if not name or not body: return "نام و متن پیشنهاد الزامی است.",400
    with db_connect() as conn:
        conn.execute("INSERT INTO suggestions(user_id,display_name,body,created_at) VALUES(?,?,?,?)",(session["user_id"],name,body,datetime.now().isoformat(timespec="seconds")))
    return redirect("/suggestions")

@app.route("/suggestions")
@login_required
def suggestions_page():
    with db_connect() as conn:
        mine=conn.execute("SELECT display_name,body,created_at FROM suggestions WHERE user_id=? ORDER BY id DESC LIMIT 30", (session["user_id"],)).fetchall()
    return render_template_string("""<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><title>پیشنهادها</title><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><main style='max-width:650px;margin:auto;background:#17243d;padding:20px;border-radius:16px'><h2>ثبت پیشنهاد</h2><p>ایده‌ها و درخواست‌هایت را برای بهتر شدن شبکه ارسال کن.</p><form method='post' action='/suggest'><input name='name' maxlength='60' placeholder='نام شما' required style='width:100%;padding:12px;margin:8px 0'><textarea name='body' maxlength='2000' placeholder='پیشنهاد شما' required style='width:100%;padding:12px;margin:8px 0;min-height:120px'></textarea><button style='padding:12px 18px'>ثبت پیشنهاد</button></form><h3>پیشنهادهای قبلی من</h3>{% for item in mine %}<article style='background:#24344e;padding:12px;border-radius:10px;margin:10px 0'><b>{{item.display_name}}</b><p>{{item.body}}</p><small>{{item.created_at}}</small></article>{% else %}<p>هنوز پیشنهادی ثبت نکرده‌ای.</p>{% endfor %}<p><a href='/' style='color:#7dd3fc'>بازگشت به صفحه اصلی</a></p></main></body></html>""", mine=mine)

@app.route("/announcements")
@login_required
def announcements():
    with db_connect() as conn:
        rows=conn.execute("SELECT a.*,(r.user_id IS NOT NULL) AS is_read FROM admin_announcements a LEFT JOIN announcement_reads r ON r.announcement_id=a.id AND r.user_id=? WHERE a.recipient_user_id=? ORDER BY a.id DESC",(session["user_id"],session["user_id"])).fetchall()
        conn.execute("INSERT OR IGNORE INTO announcement_reads(announcement_id,user_id,read_at) SELECT id,?,? FROM admin_announcements WHERE recipient_user_id=?",(session["user_id"],datetime.now().isoformat(timespec="seconds"),session["user_id"]))
    return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><h2>اعلان‌های مدیر</h2>{% for a in rows %}<article style='background:#17243d;padding:16px;border-radius:12px;margin:12px 0'><b>{{a.title}} | {{ '⚠ هشدار' if a.kind=='warning' else 'پیام معمولی' }}</b><p>{{a.body}}</p><small>{{a.created_at}}</small></article>{% else %}<p>اعلانی وجود ندارد.</p>{% endfor %}<a href='/' style='color:#7dd3fc'>بازگشت</a></body></html>",rows=rows)

@app.route("/admin/site-settings", methods=["GET","POST"])
@permission_required("site_settings")
def update_site_settings():
    keys=["site_enabled","feature_chat","feature_files","feature_profile","feature_family_album","feature_private_chat","feature_storage","feature_prayer_times"]
    if request.method == "POST":
        with db_connect() as conn:
            for key in keys:
                value="1" if request.form.get(key)=="on" else "0"
                conn.execute("INSERT INTO site_settings(key,value) VALUES(?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",(key,value))
            conn.commit()
        record_admin_action("site_settings_updated")
        return redirect("/control")
    with db_connect() as conn:
        settings=dict(conn.execute("SELECT key,value FROM site_settings").fetchall())
    labels=[("site_enabled","کل سایت فعال باشد"),("feature_chat","پیام‌رسان"),("feature_files","مرکز فایل‌ها"),("feature_profile","حساب کاربری"),("feature_family_album","آلبوم خانوادگی"),("feature_private_chat","گفت‌وگوی خصوصی"),("feature_storage","فضای ذخیره‌سازی"),("feature_prayer_times","اوقات شرعی")]
    return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><main style='max-width:650px;margin:auto;background:#17243d;padding:20px;border-radius:16px'><h2>کنترل قابلیت‌های سایت</h2><form method='post'>{% for key,label in labels %}<p><label><input type='checkbox' name='{{key}}' {% if settings.get(key,'1')=='1' %}checked{% endif %}> {{label}}</label></p>{% endfor %}<button>ذخیره تغییرات</button></form><a href='/control' style='color:#7dd3fc'>بازگشت</a></main></body></html>", settings=settings, labels=labels)

@app.route("/admin/admin-role", methods=["POST"])
@admin_required
def create_limited_admin():
    username=request.form.get("username","").strip()
    password=request.form.get("main_password","")
    permissions=[x for x in request.form.getlist("permissions") if x in ("users","files","chat","suggestions","announcements","upcoming","site_settings")]
    with db_connect() as conn:
        me=conn.execute("SELECT password_hash FROM users WHERE id=?",(session["user_id"],)).fetchone()
        if not me or not check_password_hash(me["password_hash"],password): return "رمز مدیر اصلی اشتباه است.",403
        target=conn.execute("SELECT id FROM users WHERE username=? COLLATE NOCASE",(username,)).fetchone()
        if not target: return "کاربر موردنظر پیدا نشد.",404
        conn.execute("UPDATE users SET is_admin=1,role='admin',admin_permissions=? WHERE id=?",(json.dumps(permissions),target["id"]))
        conn.commit()
    record_admin_action("limited_admin_created",username,",".join(permissions))
    return redirect("/admin")

@app.route("/admin/admin-role/<int:user_id>/revoke", methods=["POST"])
@admin_required
def revoke_limited_admin(user_id):
    with db_connect() as conn:
        conn.execute("UPDATE users SET is_admin=0,role='user',admin_permissions='[]' WHERE id=? AND role='admin'",(user_id,)); conn.commit()
    record_admin_action("limited_admin_revoked",user_id)
    return redirect("/admin")

@app.route("/admin/announcement", methods=["POST"])
@permission_required("announcements")
def send_admin_announcement():
    title=request.form.get("title", "").strip()[:100]
    body=request.form.get("body", "").strip()[:2000]
    kind=request.form.get("kind", "normal")
    recipient_raw=request.form.get("recipient_user_id", "").strip()
    if kind not in ("normal", "warning") or not title or not body or not recipient_raw:
        return "عنوان، متن، نوع پیام و انتخاب یک کاربر الزامی است.", 400
    try:
        recipient_id=int(recipient_raw)
    except ValueError:
        return "کاربر انتخاب‌شده معتبر نیست.", 400
    with db_connect() as conn:
        recipient=conn.execute("SELECT id FROM users WHERE id=? AND approved=1", (recipient_id,)).fetchone()
        if not recipient:
            return "کاربر انتخاب‌شده وجود ندارد یا حساب او تأیید نشده است.", 404
        conn.execute("INSERT INTO admin_announcements(title,body,kind,created_at,recipient_user_id) VALUES(?,?,?,?,?)", (title,body,kind,datetime.now().isoformat(timespec="seconds"),recipient_id))
        conn.commit()
    record_admin_action("announcement_sent", str(recipient_id), kind)
    return redirect("/admin")

@app.route("/admin/upcoming", methods=["POST"])
@permission_required("upcoming")
def add_upcoming_feature():
    title=request.form.get("title","").strip()[:100]
    if title:
        with db_connect() as conn: conn.execute("INSERT INTO upcoming_features(title,created_at) VALUES(?,?)",(title,datetime.now().isoformat(timespec="seconds"))); conn.commit()
    return redirect("/admin")

@app.route("/admin/upcoming/<int:item_id>/edit", methods=["POST"])
@permission_required("upcoming")
def edit_upcoming_feature(item_id):
    title=request.form.get("title", "").strip()[:100]
    if not title: return "نام قابلیت الزامی است.",400
    with db_connect() as conn: conn.execute("UPDATE upcoming_features SET title=? WHERE id=?",(title,item_id)); conn.commit()
    return redirect("/admin")

@app.route("/admin/upcoming/<int:item_id>/delete", methods=["POST"])
@permission_required("upcoming")
def delete_upcoming_feature(item_id):
    with db_connect() as conn: conn.execute("DELETE FROM upcoming_features WHERE id=?",(item_id,)); conn.commit()
    return redirect("/admin")

@app.route("/admin/chat/clear", methods=["POST"])
@permission_required("chat")
def clear_group_chat():
    save_messages([])
    record_admin_action("group_chat_cleared")
    return redirect("/admin")

@app.route("/api/admin/notifications")
@admin_required
def admin_notifications():
    with db_connect() as conn:
        rows = conn.execute("SELECT n.id,n.created_at,u.username FROM registration_notifications n JOIN users u ON u.id=n.user_id WHERE n.reviewed_at IS NULL ORDER BY n.id DESC").fetchall()
    return jsonify({"count": len(rows), "requests": [{"id": r["id"], "username": r["username"], "created_at": r["created_at"]} for r in rows]})


@app.route("/admin")
@admin_required
def admin_panel():
    now = datetime.now()
    with db_connect() as conn:
        users = conn.execute('''SELECT u.id,u.username,u.created_at,u.is_admin,u.approved,u.last_login,
            b.reason AS ban_reason,b.expires_at AS ban_expires
            FROM users u LEFT JOIN user_bans b ON b.user_id=u.id ORDER BY u.id''').fetchall()
        private_count = conn.execute("SELECT COUNT(*) FROM private_messages").fetchone()[0]
        album_bans = conn.execute("SELECT a.user_id,a.reason,a.banned_until,u.username FROM family_album_access a JOIN users u ON u.id=a.user_id WHERE a.banned_until IS NOT NULL AND a.banned_until > ? ORDER BY u.username", (datetime.now().isoformat(timespec="seconds"),)).fetchall()
        album_setting = conn.execute("SELECT password_hash FROM family_album_settings WHERE id=1").fetchone()
        pending_requests = conn.execute("SELECT n.id,n.created_at,u.id AS user_id,u.username FROM registration_notifications n JOIN users u ON u.id=n.user_id WHERE n.reviewed_at IS NULL ORDER BY n.created_at").fetchall()
        audit_rows = conn.execute("SELECT a.action,a.target,a.details,a.created_at,u.username AS admin_name FROM admin_audit a LEFT JOIN users u ON u.id=a.admin_id ORDER BY a.id DESC LIMIT 30").fetchall()
    msgs = read_messages()
    metadata = read_file_metadata()
    total_bytes = sum((UPLOAD_FOLDER / n).stat().st_size for n in metadata if (UPLOAD_FOLDER / n).is_file())
    admin_files = []
    for filename, info in metadata.items():
        path = UPLOAD_FOLDER / filename
        if path.is_file():
            admin_files.append({"name": filename, "owner": info.get("username", "نامشخص"), "size": format_bytes(path.stat().st_size)})
    user_rows = []
    for u in users:
        active = False
        expires_label = ""
        if u["ban_expires"]:
            try:
                expiry = datetime.fromisoformat(u["ban_expires"])
                active = expiry > now
                expires_label = expiry.strftime("%Y-%m-%d %H:%M")
            except ValueError:
                pass
        user_rows.append({"id":u["id"],"username":u["username"],"created_at":u["created_at"],"is_admin":u["is_admin"],"approved":u["approved"],"last_login":u["last_login"],"ban_active":active,"ban_reason":u["ban_reason"],"ban_expires":expires_label})
    with db_connect() as conn:
        settings=dict(conn.execute("SELECT key,value FROM site_settings").fetchall())
        upcoming=conn.execute("SELECT id,title FROM upcoming_features ORDER BY id DESC").fetchall()
        suggestions=conn.execute("SELECT display_name,body,created_at FROM suggestions ORDER BY id DESC LIMIT 100").fetchall()
        limited_admins=conn.execute("SELECT id,username FROM users WHERE role='admin' ORDER BY username").fetchall()
        announcement_history=conn.execute("SELECT a.title,a.body,a.kind,a.created_at,u.username AS recipient_name FROM admin_announcements a LEFT JOIN users u ON u.id=a.recipient_user_id ORDER BY a.id DESC LIMIT 50").fetchall()
        announcement_recipients=conn.execute("SELECT id,username FROM users WHERE approved=1 ORDER BY username COLLATE NOCASE").fetchall()
        admin_candidates=conn.execute("SELECT id,username FROM users WHERE approved=1 AND role='user' ORDER BY username COLLATE NOCASE").fetchall()
    return render_template_string(r'''<!doctype html><html lang="fa" dir="rtl"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>پنل مدیریت</title><style>
    *{box-sizing:border-box}body{background:#0b1020;color:#eef4ff;font-family:Tahoma;padding:16px}.wrap{max-width:1100px;margin:auto}.box{background:#17243d;padding:16px;border-radius:13px;margin:13px 0;overflow:auto}table{width:100%;border-collapse:collapse;min-width:760px}td,th{padding:10px;border-bottom:1px solid #334155;text-align:right;font-size:12px;vertical-align:top}button{background:#b91c1c;color:white;border:0;padding:8px 11px;border-radius:7px;cursor:pointer;font:inherit}.ok{background:#2563eb}a{color:#7dc4ff}input,select,textarea{background:#0f1b30;color:#fff;border:1px solid #40516b;border-radius:7px;padding:8px;font:inherit;max-width:100%}.banform{display:grid;grid-template-columns:70px 90px;gap:6px;min-width:210px}.banform textarea{grid-column:1/-1;width:100%;min-height:48px}.banform button{grid-column:1/-1}.state{color:#fca5a5}.free{color:#86efac}.muted{color:#9aabc4;font-size:11px;line-height:1.8}.actions{display:flex;gap:7px;flex-wrap:wrap}
    </style></head><body><main class="wrap"><h2>🛡️ پنل مدیریت شبکه</h2><p>کاربران: {{ users|length }} | پیام‌های عمومی: {{ msg_count }} | پیام‌های خصوصی: {{ private_count }} | حجم فایل‌ها: {{ total }}</p><section class="box"><h3>🔔 درخواست‌های ثبت‌نام <span class="state">{{ pending_requests|length }} درخواست در انتظار</span></h3>{% for r in pending_requests %}<div style="padding:12px;border-bottom:1px solid #334155"><strong>{{r.username}}</strong><div class="muted">زمان درخواست: {{r.created_at}}</div><div class="actions"><form method="post" action="/admin/registration/{{r.user_id}}/approve"><button class="ok">تأیید ثبت‌نام</button></form><form method="post" action="/admin/registration/{{r.user_id}}/reject" onsubmit="return confirm('درخواست این حساب رد و حساب حذف شود؟')"><button>رد درخواست</button></form></div></div>{% else %}<p class="muted">درخواست بررسی‌نشده‌ای وجود ندارد.</p>{% endfor %}</section><section class="box"><h3>مدیریت کاربران و محرومیت‌ها</h3><p class="muted">محرومیت کلی، دسترسی کاربر به بخش‌های نیازمند ورود را تا پایان زمان تعیین‌شده می‌بندد. مدیران از این بخش قابل محروم‌سازی نیستند.</p><table><tr><th>نام کاربری</th><th>تاریخ عضویت</th><th>نقش</th><th>وضعیت حساب</th><th>آخرین ورود</th><th>وضعیت محرومیت</th><th>مدیریت محرومیت</th><th>عملیات</th></tr>{% for u in users %}<tr><td>{{ u.username }}</td><td>{{ u.created_at }}</td><td>{{ 'مدیر' if u.is_admin else 'کاربر' }}</td><td>{{ 'تأییدشده' if u.approved else 'در انتظار' }}</td><td>{{ u.last_login or 'هنوز وارد نشده' }}</td><td>{% if u.ban_active %}<span class="state">محروم تا {{ u.ban_expires }}</span><div class="muted">دلیل: {{ u.ban_reason }}</div>{% else %}<span class="free">مجاز</span>{% endif %}</td><td>{% if u.id != me and not u.is_admin %}{% if u.ban_active %}<form method="post" action="/admin/user/{{u.id}}/unban" onsubmit="return confirm('محرومیت این کاربر لغو شود؟')"><button class="ok">لغو محرومیت</button></form>{% else %}<form class="banform" method="post" action="/admin/user/{{u.id}}/ban"><input type="number" name="duration" min="1" max="87600" value="24" required aria-label="مدت"><select name="unit"><option value="minutes">دقیقه</option><option value="hours" selected>ساعت</option><option value="days">روز</option></select><textarea name="reason" maxlength="300" placeholder="دلیل محرومیت را بنویسید..." required></textarea><button type="submit" onclick="return confirm('این کاربر برای مدت تعیین‌شده محروم شود؟')">ثبت محرومیت</button></form>{% endif %}{% else %}-{% endif %}</td><td>{% if u.id != me %}<div class="actions"><form method="post" action="/admin/user/{{u.id}}/reset-password"><button class="ok">رمز موقت</button></form><form method="post" action="/admin/user/{{u.id}}/logout-all"><button>خروج از دستگاه‌ها</button></form></div>{% endif %}{% if u.id != me and not u.is_admin %}<form method="post" action="/admin/user/{{u.id}}/delete" onsubmit="return confirm('حساب و پیام‌های خصوصی این کاربر حذف شود؟')"><button>حذف کاربر</button></form>{% else %}-{% endif %}</td></tr>{% endfor %}</table></section><section class="box"><h3>🔐 تنظیمات آلبوم عکس‌های خانوادگی</h3><p class="muted">وضعیت رمز مشترک: {{ 'تنظیم شده' if album_password_set else 'هنوز تنظیم نشده' }}. با تغییر رمز، رمز قبلی بلافاصله نامعتبر می‌شود.</p><form method="post" action="/admin/family-album/password"><input type="password" name="password" minlength="6" maxlength="128" placeholder="رمز جدید آلبوم (حداقل ۶ نویسه)" required><button class="ok">ذخیره رمز آلبوم</button></form><h3>محرومیت‌های مخصوص آلبوم</h3><p class="muted">این محرومیت فقط آلبوم خانوادگی را می‌بندد و روی سایر قسمت‌های سایت اثری ندارد. برای هر کاربر می‌توانید زمان و دلیل جداگانه تعیین کنید.</p><table><tr><th>کاربر</th><th>وضعیت</th><th>مدیریت</th></tr>{% for b in album_bans %}<tr><td>{{ b.username }}</td><td>تا {{ b.banned_until }}<div class="muted">دلیل: {{ b.reason }}</div></td><td><form method="post" action="/admin/family-album/{{b.user_id}}/unban"><button class="ok">لغو محرومیت آلبوم</button></form></td></tr>{% else %}<tr><td colspan="3">محرومیت فعالی در آلبوم وجود ندارد.</td></tr>{% endfor %}</table><h3>محروم‌سازی کاربر از آلبوم</h3><form method="post" action="/admin/family-album/ban" class="banform"><select name="user_id" required>{% for u in users %}{% if not u.is_admin %}<option value="{{u.id}}">{{u.username}}</option>{% endif %}{% endfor %}</select><input type="number" name="duration" min="1" max="87600" value="24" required><select name="unit"><option value="minutes">دقیقه</option><option value="hours" selected>ساعت</option><option value="days">روز</option></select><textarea name="reason" maxlength="300" placeholder="دلیل محرومیت" required></textarea><button>ثبت محرومیت آلبوم</button></form></section><section class="box"><h3>مدیریت فایل‌ها</h3><table><tr><th>نام فایل</th><th>مالک</th><th>حجم</th><th>عملیات</th></tr>{% for f in admin_files %}<tr><td>{{ f.name }}</td><td>{{ f.owner }}</td><td>{{ f.size }}</td><td><form method="post" action="/admin/file/{{f.name}}/delete" onsubmit="return confirm('این فایل برای همیشه حذف شود؟')"><button>حذف فایل</button></form></td></tr>{% else %}<tr><td colspan="4">فایلی وجود ندارد.</td></tr>{% endfor %}</table></section><section class="box"><h3>مدیریت پیام‌های عمومی</h3>{% for m in messages %}<p>{{ m.name }}: {{ m.text }} <form style="display:inline" method="post" action="/admin/message/{{m.id}}/delete"><button>حذف پیام</button></form></p>{% else %}<p>پیامی وجود ندارد.</p>{% endfor %}</section><section class="box"><h3>کنترل کل سایت و قابلیت‌ها</h3><form method="post" action="/admin/site-settings">{% for key,label in [('site_enabled','کل سایت فعال باشد'),('feature_chat','پیام‌رسان'),('feature_files','مرکز فایل‌ها'),('feature_profile','حساب کاربری'),('feature_family_album','آلبوم خانوادگی'),('feature_private_chat','گفت‌وگوی خصوصی'),('feature_storage','فضای ذخیره‌سازی'),('feature_prayer_times','اوقات شرعی')] %}<label style="display:block;margin:10px 0"><input type="checkbox" name="{{key}}" {% if settings.get(key,'1')=='1' %}checked{% endif %}> {{label}}</label>{% endfor %}<button class="ok">ذخیره وضعیت قابلیت‌ها</button></form></section><section class="box"><h3>افزودن ادمین محدود</h3><form method="post" action="/admin/admin-role"><label>انتخاب از کاربران ثبت‌شده</label><select name="username" required><option value="">انتخاب کاربر...</option>{% for candidate in admin_candidates %}<option value="{{candidate.username}}">{{candidate.username}}</option>{% endfor %}</select><input type="password" name="main_password" placeholder="رمز مدیر اصلی برای تأیید" required><p><label><input type="checkbox" name="permissions" value="users"> مشاهده نام کاربران</label> <label><input type="checkbox" name="permissions" value="files"> مدیریت فایل‌ها</label> <label><input type="checkbox" name="permissions" value="chat"> مدیریت پیام‌رسان</label> <label><input type="checkbox" name="permissions" value="suggestions"> مشاهده پیشنهادها</label> <label><input type="checkbox" name="permissions" value="announcements"> ارسال پیام خصوصی به کاربران</label> <label><input type="checkbox" name="permissions" value="upcoming"> مدیریت قابلیت‌های آینده</label> <label><input type="checkbox" name="permissions" value="site_settings"> کنترل روشن/خاموش قابلیت‌ها</label></p><button class="ok">ثبت ادمین</button></form></section><section class="box"><h3>ارسال پیام یا هشدار خصوصی</h3><p class="muted">هر پیام فقط برای کاربری که انتخاب می‌کنی ارسال می‌شود.</p><form method="post" action="/admin/announcement"><label>انتخاب گیرنده</label><select name="recipient_user_id" required><option value="">انتخاب کاربر...</option>{% for recipient in announcement_recipients %}<option value="{{recipient.id}}">{{recipient.username}}</option>{% endfor %}</select><input name="title" placeholder="عنوان" required><textarea name="body" placeholder="متن پیام" required></textarea><select name="kind"><option value="normal">پیام معمولی</option><option value="warning">هشدار</option></select><button class="ok">ارسال برای کاربر انتخاب‌شده</button></form></section><section class="box"><h3>تاریخچه پیام‌ها و هشدارهای ارسال‌شده</h3>{% for a in announcement_history %}<p><b>{{a.title}}</b> ({{ 'هشدار' if a.kind=='warning' else 'پیام معمولی' }})<br>گیرنده: {{a.recipient_name or 'اعلان قدیمی'}}<br>{{a.body}}<br><small>{{a.created_at}}</small></p>{% else %}<p>هنوز پیامی ارسال نشده است.</p>{% endfor %}</section><section class="box"><h3>قابلیت‌های آینده</h3><form method="post" action="/admin/upcoming"><input name="title" placeholder="نام قابلیت آینده" required><button class="ok">افزودن</button></form>{% for item in upcoming %}<form method="post" action="/admin/upcoming/{{item.id}}/edit" style="margin:8px 0"><input name="title" value="{{item.title}}" required><button class="ok">ویرایش</button><button formmethod="post" formaction="/admin/upcoming/{{item.id}}/delete" onclick="return confirm('حذف شود؟')">حذف</button> <span>به‌زودی...</span></form>{% endfor %}</section><section class="box"><h3>پیشنهادهای کاربران</h3>{% for x in suggestions %}<p><b>{{x.display_name}}</b>: {{x.body}} <small>{{x.created_at}}</small></p>{% else %}<p>پیشنهادی ثبت نشده است.</p>{% endfor %}</section><section class="box"><h3>مدیریت ادمین‌های محدود</h3>{% for a in limited_admins %}<p>{{a.username}} <form style="display:inline" method="post" action="/admin/admin-role/{{a.id}}/revoke"><button>لغو ادمینی</button></form></p>{% else %}<p>ادمین محدود وجود ندارد.</p>{% endfor %}</section><section class="box"><h3>پاک‌سازی پیام‌های عمومی</h3><form method="post" action="/admin/chat/clear" onsubmit="return confirm('تمام پیام‌های گروهی پاک شوند؟ این کار قابل بازگشت نیست.')"><button>حذف همه پیام‌های عمومی</button></form></section><section class="box" style="border:1px solid #b45309"><h3>شروع مجدد کامل شبکه</h3><p>این عملیات حساب‌ها، رمزها، پیام‌ها، فایل‌ها، عکس‌های آلبوم، پیشنهادها، اعلان‌ها و تنظیمات را پاک می‌کند. کد برنامه و فایل‌های اصلی سایت حذف نمی‌شوند. عملیات برگشت‌ناپذیر است.</p><form method="post" action="/admin/reset-all" onsubmit="return confirm('همه اطلاعات شبکه برای همیشه پاک شود؟')"><input type="password" name="main_password" placeholder="رمز فعلی مدیر اصلی" required><input name="confirm_phrase" placeholder="برای تأیید بنویس: شروع مجدد از اول" required><button style="background:#b91c1c">پاک‌سازی کامل و شروع مجدد</button></form></section><section class="box"><h3>📜 تاریخچه اقدامات مدیریتی</h3>{% for a in audit_rows %}<p class="muted">{{a.created_at}} | {{a.admin_name or 'مدیر حذف‌شده'}} | {{a.action}} | {{a.target or ''}} | {{a.details or ''}}</p>{% else %}<p class="muted">هنوز اقدامی ثبت نشده است.</p>{% endfor %}</section><p><a href="/">بازگشت به صفحه اصلی</a></p></main><script>const pendingAtLoad={{ pending_requests|length }};setInterval(async()=>{try{const r=await fetch('/api/admin/notifications',{cache:'no-store'});if(r.ok){const d=await r.json();if(d.count!==pendingAtLoad)location.reload();}}catch(e){}},8000);</script></body></html>''', users=user_rows, msg_count=len(msgs), private_count=private_count, total=format_bytes(total_bytes), messages=msgs[-100:][::-1], admin_files=admin_files, me=session["user_id"], album_bans=album_bans, album_password_set=bool(album_setting), pending_requests=pending_requests, audit_rows=audit_rows, settings=settings, upcoming=upcoming, suggestions=suggestions, limited_admins=limited_admins, announcement_history=announcement_history, announcement_recipients=announcement_recipients, admin_candidates=admin_candidates)



@app.route("/admin/suggestions")
@permission_required("suggestions")
def admin_suggestions_page():
    with db_connect() as conn:
        rows=conn.execute("SELECT display_name,body,created_at FROM suggestions ORDER BY id DESC LIMIT 200").fetchall()
    return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><main style='max-width:700px;margin:auto'><h2>پیشنهادهای کاربران</h2>{% for x in rows %}<article style='background:#17243d;padding:14px;border-radius:12px;margin:10px 0'><b>{{x.display_name}}</b><p>{{x.body}}</p><small>{{x.created_at}}</small></article>{% else %}<p>پیشنهادی ثبت نشده است.</p>{% endfor %}<a href='/control' style='color:#7dd3fc'>بازگشت</a></main></body></html>", rows=rows)

@app.route("/admin/send-announcement")
@permission_required("announcements")
def admin_send_announcement_page():
    with db_connect() as conn:
        recipients=conn.execute("SELECT id,username FROM users WHERE approved=1 ORDER BY username COLLATE NOCASE").fetchall()
    return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><main style='max-width:650px;margin:auto;background:#17243d;padding:20px;border-radius:16px'><h2>ارسال پیام خصوصی یا هشدار</h2><form method='post' action='/admin/announcement'><select name='recipient_user_id' required><option value=''>انتخاب کاربر</option>{% for u in recipients %}<option value='{{u.id}}'>{{u.username}}</option>{% endfor %}</select><input name='title' placeholder='عنوان' required><textarea name='body' placeholder='متن پیام' required></textarea><select name='kind'><option value='normal'>پیام معمولی</option><option value='warning'>هشدار</option></select><button>ارسال</button></form><a href='/control' style='color:#7dd3fc'>بازگشت</a></main></body></html>", recipients=recipients)

@app.route("/admin/upcoming-tools")
@permission_required("upcoming")
def admin_upcoming_tools_page():
    with db_connect() as conn:
        rows=conn.execute("SELECT id,title FROM upcoming_features ORDER BY id DESC").fetchall()
    return render_template_string("<!doctype html><html lang='fa' dir='rtl'><meta charset='utf-8'><meta name='viewport' content='width=device-width,initial-scale=1'><body style='background:#0b1020;color:white;font-family:Tahoma;padding:20px'><main style='max-width:650px;margin:auto;background:#17243d;padding:20px;border-radius:16px'><h2>قابلیت‌های آینده</h2><form method='post' action='/admin/upcoming'><input name='title' placeholder='نام قابلیت' required><button>افزودن</button></form>{% for x in rows %}<form method='post' action='/admin/upcoming/{{x.id}}/edit'><input name='title' value='{{x.title}}' required><button>ویرایش</button><button formmethod='post' formaction='/admin/upcoming/{{x.id}}/delete'>حذف</button></form>{% endfor %}<a href='/control' style='color:#7dd3fc'>بازگشت</a></main></body></html>", rows=rows)

@app.route("/admin/reset-all", methods=["POST"])
@admin_required
def reset_all_server_data():
    phrase=request.form.get("confirm_phrase", "").strip()
    password=request.form.get("main_password", "")
    with db_connect() as conn:
        row=conn.execute("SELECT password_hash FROM users WHERE id=?", (session["user_id"],)).fetchone()
    if not row or not check_password_hash(row["password_hash"], password):
        return "رمز مدیر اصلی اشتباه است.", 403
    if phrase != "شروع مجدد از اول":
        return "عبارت تأیید اشتباه است.", 400
    # Remove only application data. Python code, HTML, PWA assets and project files remain untouched.
    for folder in (UPLOAD_FOLDER, FAMILY_ALBUM_DIR):
        if folder.exists():
            shutil.rmtree(folder)
        folder.mkdir(parents=True, exist_ok=True)
    for file_path in (MESSAGES_FILE, FILES_META_FILE, PRAYER_CACHE_FILE):
        try:
            if file_path.exists(): file_path.unlink()
        except OSError:
            pass
    for suffix in ("", "-wal", "-shm"):
        db_path=Path(str(DB_FILE)+suffix)
        try:
            if db_path.exists(): db_path.unlink()
        except OSError:
            pass
    try:
        if SECRET_FILE.exists(): SECRET_FILE.unlink()
    except OSError:
        pass
    new_secret=secrets.token_hex(32)
    SECRET_FILE.write_text(new_secret, encoding="utf-8")
    app.secret_key=new_secret
    init_db()
    online_users.clear()
    session.clear()
    return redirect(url_for("login"))

def record_admin_action(action, target=None, details=None):
    with db_connect() as conn:
        conn.execute("INSERT INTO admin_audit(admin_id,action,target,details,created_at) VALUES(?,?,?,?,?)", (session.get("user_id"), action, str(target) if target is not None else None, details, datetime.now().isoformat(timespec="seconds")))
        conn.commit()


@app.route("/admin/registration/<int:user_id>/approve", methods=["POST"])
@admin_required
def admin_approve_registration(user_id):
    with db_connect() as conn:
        row = conn.execute("SELECT username,approved FROM users WHERE id=? AND is_admin=0", (user_id,)).fetchone()
        if not row:
            return "درخواست پیدا نشد.", 404
        conn.execute("UPDATE users SET approved=1 WHERE id=?", (user_id,))
        conn.execute("UPDATE registration_notifications SET reviewed_at=?,reviewed_by=?,decision='approved' WHERE user_id=? AND reviewed_at IS NULL", (datetime.now().isoformat(timespec="seconds"), session["user_id"], user_id))
        conn.execute("INSERT INTO admin_audit(admin_id,action,target,details,created_at) VALUES(?,?,?,?,?)", (session["user_id"], "تأیید ثبت‌نام", row["username"], "حساب فعال شد", datetime.now().isoformat(timespec="seconds")))
        conn.commit()
    return redirect(url_for("admin_panel"))


@app.route("/admin/registration/<int:user_id>/reject", methods=["POST"])
@admin_required
def admin_reject_registration(user_id):
    with db_connect() as conn:
        row = conn.execute("SELECT username,approved FROM users WHERE id=? AND is_admin=0", (user_id,)).fetchone()
        if not row or row["approved"]:
            return "درخواست قابل رد کردن نیست.", 404
        conn.execute("DELETE FROM registration_notifications WHERE user_id=?", (user_id,))
        conn.execute("DELETE FROM users WHERE id=?", (user_id,))
        conn.execute("INSERT INTO admin_audit(admin_id,action,target,details,created_at) VALUES(?,?,?,?,?)", (session["user_id"], "رد ثبت‌نام", row["username"], "درخواست رد و حساب حذف شد", datetime.now().isoformat(timespec="seconds")))
        conn.commit()
    return redirect(url_for("admin_panel"))


@app.route("/admin/user/<int:user_id>/reset-password", methods=["POST"])
@admin_required
def admin_reset_user_password(user_id):
    temp_password = secrets.token_urlsafe(9)
    with db_connect() as conn:
        row = conn.execute("SELECT username,is_admin FROM users WHERE id=?", (user_id,)).fetchone()
        if not row or user_id == session["user_id"]:
            return "حساب موردنظر پیدا نشد یا امکان بازنشانی آن وجود ندارد.", 400
        conn.execute("UPDATE users SET password_hash=?,must_change_password=1,session_version=session_version+1 WHERE id=?", (generate_password_hash(temp_password), user_id))
        conn.execute("INSERT INTO admin_audit(admin_id,action,target,details,created_at) VALUES(?,?,?,?,?)", (session["user_id"], "بازنشانی رمز", row["username"], "رمز موقت صادر شد", datetime.now().isoformat(timespec="seconds")))
        conn.commit()
    return render_template_string("<html lang='fa' dir='rtl'><meta charset='utf-8'><body style='font-family:Tahoma;background:#0b1120;color:white;padding:25px'><h2>رمز موقت کاربر</h2><p>نام کاربری: {{username}}</p><p>رمز موقت: <strong style='font-size:22px'>{{password}}</strong></p><p>این رمز فقط همین‌جا نمایش داده می‌شود و کاربر پس از ورود مجبور به تغییر آن است.</p><a style='color:#7dd3fc' href='/admin'>بازگشت به پنل مدیریت</a></body></html>", username=row["username"], password=temp_password)


@app.route("/admin/user/<int:user_id>/logout-all", methods=["POST"])
@admin_required
def admin_logout_user_devices(user_id):
    with db_connect() as conn:
        row = conn.execute("SELECT username FROM users WHERE id=?", (user_id,)).fetchone()
        if row:
            conn.execute("UPDATE users SET session_version=session_version+1 WHERE id=?", (user_id,))
            conn.execute("INSERT INTO admin_audit(admin_id,action,target,details,created_at) VALUES(?,?,?,?,?)", (session["user_id"], "خروج از همه دستگاه‌ها", row["username"], "نشست‌های قبلی باطل شدند", datetime.now().isoformat(timespec="seconds")))
        conn.commit()
    return redirect(url_for("admin_panel"))


@app.route("/admin/user/<int:user_id>/ban", methods=["POST"])
@admin_required
def admin_ban_user(user_id):
    duration_raw = request.form.get("duration", "").strip()
    unit = request.form.get("unit", "hours")
    reason = request.form.get("reason", "").strip()[:300]
    try:
        duration = int(duration_raw)
    except (TypeError, ValueError):
        return "مدت محرومیت نامعتبر است.", 400
    multipliers = {"minutes": 60, "hours": 3600, "days": 86400}
    if duration < 1 or duration > 87600 or unit not in multipliers or not reason:
        return "مدت یا دلیل محرومیت نامعتبر است.", 400
    with db_connect() as conn:
        target = conn.execute("SELECT id,is_admin FROM users WHERE id=?", (user_id,)).fetchone()
        if not target or target["is_admin"] or user_id == session["user_id"]:
            return "امکان محروم‌سازی این حساب وجود ندارد.", 400
        created = datetime.now()
        expires = created.timestamp() + duration * multipliers[unit]
        expires_at = datetime.fromtimestamp(expires).isoformat(timespec="seconds")
        conn.execute("INSERT OR REPLACE INTO user_bans(user_id,reason,created_at,expires_at,created_by) VALUES(?,?,?,?,?)", (user_id, reason, created.isoformat(timespec="seconds"), expires_at, session["user_id"]))
        conn.commit()
    record_admin_action("محروم‌سازی کاربر", user_id, f"{duration} {unit}: {reason}")
    return redirect(url_for("admin_panel"))


@app.route("/admin/user/<int:user_id>/unban", methods=["POST"])
@admin_required
def admin_unban_user(user_id):
    with db_connect() as conn:
        conn.execute("DELETE FROM user_bans WHERE user_id=?", (user_id,))
        conn.commit()
    record_admin_action("لغو محرومیت کاربر", user_id)
    return redirect(url_for("admin_panel"))

@app.route("/admin/family-album/password", methods=["POST"])
@admin_required
def admin_set_family_album_password():
    password = request.form.get("password", "")
    if len(password) < 6 or len(password) > 128:
        return "رمز باید بین ۶ تا ۱۲۸ نویسه باشد.", 400
    with db_connect() as conn:
        conn.execute("INSERT INTO family_album_settings(id,password_hash) VALUES(1,?) ON CONFLICT(id) DO UPDATE SET password_hash=excluded.password_hash", (generate_password_hash(password),))
        conn.commit()
    record_admin_action("تغییر رمز آلبوم خانوادگی")
    return redirect(url_for("admin_panel"))


@app.route("/admin/family-album/ban", methods=["POST"])
@admin_required
def admin_ban_from_family_album():
    try:
        user_id = int(request.form.get("user_id", ""))
        duration = int(request.form.get("duration", ""))
    except (TypeError, ValueError):
        return "کاربر یا مدت محرومیت نامعتبر است.", 400
    unit = request.form.get("unit", "hours")
    reason = request.form.get("reason", "").strip()[:300]
    multipliers = {"minutes":60, "hours":3600, "days":86400}
    if duration < 1 or duration > 87600 or unit not in multipliers or not reason:
        return "مدت یا دلیل محرومیت نامعتبر است.", 400
    with db_connect() as conn:
        target = conn.execute("SELECT id,is_admin FROM users WHERE id=?", (user_id,)).fetchone()
        if not target or target["is_admin"]:
            return "این حساب قابل محروم‌سازی نیست.", 400
        expires = datetime.fromtimestamp(datetime.now().timestamp()+duration*multipliers[unit]).isoformat(timespec="seconds")
        conn.execute("INSERT INTO family_album_access(user_id,failed_attempts,banned_until,reason) VALUES(?,0,?,?) ON CONFLICT(user_id) DO UPDATE SET banned_until=excluded.banned_until,reason=excluded.reason", (user_id, expires, reason))
        conn.commit()
    record_admin_action("محروم‌سازی از آلبوم", user_id, f"{duration} {unit}: {reason}")
    return redirect(url_for("admin_panel"))


@app.route("/admin/family-album/<int:user_id>/unban", methods=["POST"])
@admin_required
def admin_unban_family_album(user_id):
    with db_connect() as conn:
        conn.execute("UPDATE family_album_access SET banned_until=NULL,reason=NULL,failed_attempts=0 WHERE user_id=?", (user_id,))
        conn.commit()
    record_admin_action("لغو محرومیت آلبوم", user_id)
    return redirect(url_for("admin_panel"))


@app.route("/admin/user/<int:user_id>/delete", methods=["POST"])
@admin_required
def admin_delete_user(user_id):
    if user_id == session["user_id"]:
        return "نمی‌توانید حساب خودتان را حذف کنید.", 400
    with db_connect() as conn:
        row = conn.execute("SELECT is_admin FROM users WHERE id=?", (user_id,)).fetchone()
        if not row or row["is_admin"]:
            return "کاربر پیدا نشد یا امکان حذف این حساب وجود ندارد.", 400
        conn.execute("DELETE FROM private_messages WHERE sender_id=? OR recipient_id=?", (user_id, user_id))
        conn.execute("DELETE FROM user_bans WHERE user_id=?", (user_id,))
        conn.execute("DELETE FROM registration_notifications WHERE user_id=?", (user_id,))
        conn.execute("DELETE FROM family_album_access WHERE user_id=?", (user_id,))
        conn.execute("DELETE FROM users WHERE id=?", (user_id,))
        conn.commit()
    record_admin_action("حذف حساب کاربر", user_id)
    with lock:
        public_messages = [m for m in read_messages() if m.get("user_id") != user_id]
        save_messages(public_messages)
    metadata = read_file_metadata()
    for filename, info in list(metadata.items()):
        if info.get("user_id") == user_id:
            try:
                (UPLOAD_FOLDER / filename).unlink(missing_ok=True)
            except OSError:
                pass
            metadata.pop(filename, None)
    save_file_metadata(metadata)
    record_admin_action("حذف فایل", filename)
    return redirect(url_for("admin_panel"))


@app.route("/admin/file/<path:name>/delete", methods=["POST"])
@permission_required("files")
def admin_delete_file(name):
    filename = secure_filename(name)
    if not filename or filename != name:
        return "نام فایل نامعتبر است.", 400
    metadata = read_file_metadata()
    if filename not in metadata:
        return "فایل پیدا نشد.", 404
    try:
        (UPLOAD_FOLDER / filename).unlink(missing_ok=True)
    except OSError:
        return "حذف فایل انجام نشد.", 500
    metadata.pop(filename, None)
    save_file_metadata(metadata)
    return redirect(url_for("admin_panel"))


@app.route("/admin/message/<message_id>/delete", methods=["POST"])
@permission_required("chat")
def admin_delete_message(message_id):
    with lock:
        messages = [m for m in read_messages() if m.get("id") != message_id]
        save_messages(messages)
    record_admin_action("حذف پیام عمومی", message_id)
    return redirect(url_for("admin_panel"))


if __name__ == "__main__":
    print("Server is starting...")
    app.run(host="0.0.0.0", port=8000, debug=False)
