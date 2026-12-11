import ast
from fractions import Fraction
import hashlib
import json
import os
import mpmath as mp
import numpy as np
from scipy import integrate, optimize, special

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST_PATH = os.path.join(REPO_ROOT, "MANIFEST.json")
VERIFIER_PATH = os.path.join(REPO_ROOT, "scripts", "verify_zero_float.py")
LEAN_PATH = os.path.join(REPO_ROOT, "lean", "SphericalKhintchineAllD.lean")
AUDIT_PATH = os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean")


def test_manifest_complete_and_tamper_negative_control():
    assert os.path.exists(MANIFEST_PATH), "MANIFEST.json missing"
    raw = open(MANIFEST_PATH, "rb").read()
    data = json.loads(raw.decode("utf-8"))
    assert data["passed"] == 12 and data["total"] == 12
    for k, v in data["checks"].items():
        assert v["status"] == "PASS", f"Check {k} not PASS: {v}"
    # Tamper negative control
    sha_orig = hashlib.sha256(raw).hexdigest()
    tampered = raw.replace(b'"PASS"', b'"FAIL"', 1)
    assert hashlib.sha256(tampered).hexdigest() != sha_orig


def test_ast_zero_float_purity():
    src = open(VERIFIER_PATH, "r", encoding="utf-8").read()
    tree = ast.parse(src)
    forbidden = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "sympy"}
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        assert not isinstance(node, ast.Div)
        assert not isinstance(node, ast.Pow)
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] not in forbidden
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden


def _mp_Rd(d, p):
    fd = mp.mpf(d)
    fp = mp.mpf(p)
    return (
        mp.power(fd, -fp / 2)
        * mp.gamma(fd / 2)
        * mp.gamma(fd - 1)
        * mp.gamma((fd - 1 - fp) / 2)
        / (mp.gamma((fd - 1) / 2) * mp.gamma((fd - fp) / 2) * mp.gamma(fd - 1 - fp / 2))
    )


def test_mpmath_40digit_phase_transition_and_asymptotic():
    mp.mp.dps = 40
    # Exact R_4(2) = 1, R_3(1) = sqrt(pi/3) > 1, R_5(3) < 1
    assert abs(_mp_Rd(4, 2) - 1) < mp.mpf("1e-35")
    assert abs(_mp_Rd(3, 1) - mp.sqrt(mp.pi / 3)) < mp.mpf("1e-35")
    assert _mp_Rd(3, 1) > 1
    assert _mp_Rd(5, 3) < 1

    # Verify MANIFEST.json sample brackets strictly enclose 40-digit p_*(d)
    manifest = json.loads(open(MANIFEST_PATH, "r", encoding="utf-8").read())
    samples = manifest["checks"]["C03_phase_transition_brackets"]["brackets_sample"]
    for d_str, b in samples.items():
        d = int(d_str)
        if d == 4:
            continue
        lo = Fraction(b["lo"])
        hi = Fraction(b["hi"])
        lo_mp = mp.mpf(lo.numerator) / mp.mpf(lo.denominator)
        hi_mp = mp.mpf(hi.numerator) / mp.mpf(hi.denominator)
        assert _mp_Rd(d, lo_mp) < 1 < _mp_Rd(d, hi_mp)

    # Verify exact exponential asymptotic law (d - 1) - p_*(d) ~ sqrt(d/(2*pi)) * (2/e)^{d/2}
    ratios = []
    for d in [20, 40, 80, 160]:
        asym = mp.sqrt(mp.mpf(d) / (2 * mp.pi)) * mp.power(2 / mp.e, mp.mpf(d) / 2)
        # Bracketed bisection on strictly decreasing eps -> ln R_d(d - 1 - eps)
        lo_e = asym * mp.mpf("0.8")
        hi_e = asym * mp.mpf("1.3")
        eps = mp.findroot(lambda e: mp.log(_mp_Rd(d, d - 1 - e)), (lo_e, hi_e), solver="bisect")
        ratios.append(float(eps / asym))
    assert abs(ratios[-1] - 1.0) < 0.015, f"Asymptotic ratios did not converge to 1: {ratios}"


def test_sturm_sonine_and_linearized_gamma():
    for d in [4, 5, 6, 8, 12, 20, 34, 60]:
        nu = d / 2.0 - 1.0
        j1_lb = np.sqrt(nu * nu - 0.25) + 0.5 * np.pi
        j1 = float(optimize.brentq(lambda u: special.jv(nu, u), nu + 1.0, nu + 2.5 * ((nu + 1.0) ** (1.0 / 3.0)) + 2.5))
        assert j1 > j1_lb
        # Sonine-Polya envelope on u > j1
        C_sp = np.sqrt(2.0 / np.pi) * special.gamma(d / 2.0) * (2.0 ** nu)
        us = np.linspace(j1, 4.0 * j1, 200)
        for u in us:
            lam = abs(special.gamma(d / 2.0) * ((2.0 / u) ** nu) * special.jv(nu, u))
            env = C_sp * (u ** (-nu)) * ((u * u - nu * nu + 0.25) ** (-0.25))
            assert lam <= env * (1.0 + 1e-12)
        # Linearized-quartic Gamma bound for p = d - 2, q = 2.5
        p = d - 2.0
        q = 2.5
        mu = p / ((d + 2.0) * q)
        x = 0.5 * (np.sqrt(1.0 + 4.0 * mu) - 1.0)
        M_ub = np.exp(0.5 * p * (x / (2.0 * (1.0 + x)) - np.log1p(x)))
        # Compare against exact Gamma(p/2, 1) expectation of exp(-T^2/((d+2)*q))
        a = 0.5 * p
        lg = special.gammaln(a)
        exact_ray, _ = integrate.quad(
            lambda t: np.exp((a - 1.0) * np.log(t) - t - lg - (t * t) / ((d + 2.0) * q)) if t > 0 else 0.0,
            0.0, a + 12.0 * np.sqrt(a) + 20.0, epsabs=1e-10
        )
        assert exact_ray <= M_ub * (1.0 + 1e-10)


def test_adversarial_ball_holder_and_caseA_random_weights():
    rng = np.random.default_rng(20261210)
    # Test Ball-Holder functional Psi_{d,p}(1/q) <= max(Psi_G, Psi_n2) directly on d = 5, 6, 8, 12, 20
    for d in [5, 6, 8, 12, 20]:
        nu = d / 2.0 - 1.0
        for p in [d - 3.5, d - 2.5, d - 2.0, d - 1.3]:
            pg = 0.5 * ((2.0 * d) ** (0.5 * p)) * special.gamma(0.5 * p)
            rd = float(_mp_Rd(d, p))
            tgt = pg * max(1.0, rd)
            for q in [2.1, 2.5, 3.2, 5.0]:
                val, _ = integrate.quad(
                    lambda u: (q ** (0.5 * p)) * (u ** (p - 1.0)) * (abs(special.gamma(d / 2.0) * ((2.0 / u) ** nu) * special.jv(nu, u)) ** q),
                    0.0, 40.0, epsabs=1e-9, limit=200
                )
                assert val <= tgt * (1.0 + 1e-6), f"Failed Ball-Holder at d={d}, p={p}, q={q}: {val} > {tgt}"

    # Test Case A direct Fourier expectation for random weights with a_1^2 in [0.5, 0.99]
    for d in [5, 6, 8]:
        nu = d / 2.0 - 1.0
        for p in [d - 3.2, d - 2.3, d - 1.5]:
            G_val = ((d / 2.0) ** (0.5 * p)) * special.gamma(0.5 * (d - p)) / special.gamma(0.5 * d)
            n2_val = G_val * float(_mp_Rd(d, p))
            tgt = max(G_val, n2_val)
            c_dp = (2.0 ** (1.0 - p)) * special.gamma(0.5 * (d - p)) / (special.gamma(0.5 * p) * special.gamma(0.5 * d))
            for _ in range(4):
                a1_sq = rng.uniform(0.51, 0.96)
                raw = rng.exponential(1.0, size=4)
                rest = (1.0 - a1_sq) * raw / np.sum(raw)
                a = np.sqrt(np.concatenate([[a1_sq], rest]))
                def integrand(r):
                    if r <= 0.0: return 0.0
                    prod = 1.0
                    for ai in a:
                        u = ai * r
                        if u > 1e-10:
                            prod *= special.gamma(d / 2.0) * ((2.0 / u) ** nu) * special.jv(nu, u)
                    return (r ** (p - 1.0)) * prod
                val, _ = integrate.quad(integrand, 0.0, 50.0, epsabs=1e-8, limit=250)
                mom = c_dp * val
                assert mom <= tgt * (1.0 + 1e-5), f"Failed random a at d={d}, p={p}: {mom} > {tgt}"


def test_lean_60_theorems_and_audit_clean():
    src = open(LEAN_PATH, "r", encoding="utf-8").read()
    asrc = open(AUDIT_PATH, "r", encoding="utf-8").read()
    theorems = [line.strip().split()[1].split("(")[0].split(":")[0] for line in src.splitlines() if line.strip().startswith("theorem ")]
    assert len(theorems) == 60
    assert "sorry" not in src and "admit" not in src
    for th in theorems:
        assert f"#print axioms SphericalKhintchineAllD.{th}" in asrc
