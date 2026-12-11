#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for spherical-khintchine-all-d.
Run on ovh-compute via /srv/venv/science/bin/python scripts/make_figures.py.
"""
import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy import integrate, optimize, special

plt.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 9.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "figure.dpi": 300,
})

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(REPO_ROOT, "paper", "figures")
os.makedirs(FIG_DIR, exist_ok=True)


def Rd(d, p):
    return (
        (d ** (-0.5 * p))
        * special.gamma(0.5 * d)
        * special.gamma(d - 1.0)
        * special.gamma(0.5 * (d - 1.0 - p))
        / (special.gamma(0.5 * (d - 1.0)) * special.gamma(0.5 * (d - p)) * special.gamma(d - 1.0 - 0.5 * p))
    )


def solve_pstar(d):
    if d == 4:
        return 2.0
    if d == 3:
        return float(optimize.brentq(lambda p: math.log(Rd(d, p)), 0.1, 1.99))
    lo = d - 2.0
    hi = d - 1.0 - 1e-12
    # Use log-gamma to avoid overflow for large d!
    def log_Rd(p):
        return (
            -0.5 * p * math.log(d)
            + math.lgamma(0.5 * d)
            + math.lgamma(d - 1.0)
            + math.lgamma(0.5 * (d - 1.0 - p))
            - math.lgamma(0.5 * (d - 1.0))
            - math.lgamma(0.5 * (d - p))
            - math.lgamma(d - 1.0 - 0.5 * p)
        )
    return float(optimize.brentq(log_Rd, lo, hi))


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))
    ds = np.arange(3, 25)
    pstars = np.array([solve_pstar(int(d)) for d in ds])

    # Left panel: normalized p_*(d)/(d-1) vs (d-2)/(d-1)
    ax1.plot(ds, pstars / (ds - 1.0), "o-", color="#00529B", lw=2.0, ms=4.8, label=r"$p_*(d)/(d-1)$ (Haagerup transition)")
    ax1.plot(ds, (ds - 2.0) / (ds - 1.0), "--", color="#C44E52", lw=1.8, label=r"$(d-2)/(d-1)$ (polyball volume slice)")
    ax1.plot(ds, np.maximum(0.0, (ds - 4.0) / (ds - 1.0)), ":", color="#55A868", lw=1.8, label=r"$(d-4)/(d-1)$ (Baernstein–Culverhouse)")
    ax1.fill_between(ds, np.maximum(0.0, (ds - 4.0) / (ds - 1.0)), 1.0, color="#00529B", alpha=0.07, label="Critical top-3 window $(d-4, d-1)$")
    ax1.scatter([4], [2.0 / 3.0], color="#D95F02", s=80, zorder=6, edgecolor="black", lw=0.9)
    ax1.annotate(
        r"Unique crossing $d=4$: $p_*(4)=2$" + "\n(polydisc slicing)",
        xy=(4.0, 2.0 / 3.0), xytext=(7.2, 0.44),
        arrowprops=dict(arrowstyle="->", color="#222222", lw=1.1),
        fontsize=9.0, bbox=dict(boxstyle="round,pad=0.3", fc="#FFF7EC", ec="#D95F02", lw=0.8),
    )
    ax1.set_xlabel(r"Ambient dimension $d$ ($S^{d-1} \subset \mathbb{R}^d$)")
    ax1.set_ylabel(r"Normalized exponent $p / (d - 1)$")
    ax1.set_title(r"(a) Phase-transition curve $p_*(d)$ & critical window")
    ax1.set_xlim(2.6, 24.5)
    ax1.set_ylim(0.18, 1.04)
    ax1.legend(loc="lower right", framealpha=0.94)

    # Right panel: exponential gap (d-1) - p_*(d) vs exact asymptotic law
    ds2 = np.arange(4, 41)
    gaps = np.array([d - 1.0 - solve_pstar(int(d)) for d in ds2])
    asym = np.sqrt(ds2 / (2.0 * np.pi)) * ((2.0 / math.e) ** (0.5 * ds2))
    ax2.semilogy(ds2, gaps, "o", color="#00529B", ms=4.2, label=r"Exact gap $(d-1) - p_*(d)$")
    ax2.semilogy(ds2, asym, "-", color="#C44E52", lw=2.0, label=r"Asymptotic $\sqrt{\frac{d}{2\pi}}\,(2/e)^{d/2}$")
    ax2.set_xlabel(r"Ambient dimension $d$")
    ax2.set_ylabel(r"Upper gap $(d - 1) - p_*(d)$ (log scale)")
    ax2.set_title(r"(b) Exact exponential collapse $(d-1)-p_*(d)$")
    ax2.set_xlim(3.5, 41.0)
    ax2.set_ylim(2.5e-3, 1.6)
    ax2.legend(loc="upper right", framealpha=0.94)

    # Inset: ratio convergence to 1 (positioned cleanly in lower-left whitespace)
    ins = ax2.inset_axes([0.11, 0.11, 0.38, 0.31])
    ins.plot(ds2[4:], gaps[4:] / asym[4:], "-", color="#00529B", lw=1.6)
    ins.axhline(1.0, color="#C44E52", ls="--", lw=1.1)
    ins.set_title(r"Ratio to asymptotic $\to 1$", fontsize=8.0, pad=2)
    ins.set_xlabel(r"$d$", fontsize=7.8, labelpad=1)
    ins.tick_params(labelsize=7.3)
    ins.set_ylim(0.95, 1.72)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(FIG_DIR, "fig1_phase_transition_exponential.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Left panel: Ball-Holder profile Psi_{d,p}(1/q) / max(Psi_G, Psi_n2) at p = p_*(d)
    qs = np.concatenate([np.linspace(2.0, 2.5, 25), np.linspace(2.55, 8.0, 45)])
    colors = {5: "#00529B", 8: "#D95F02", 16: "#1B9E77", 38: "#7570B3"}
    for d in [5, 8, 16, 38]:
        p = solve_pstar(d)
        nu = d / 2.0 - 1.0
        log_pg = math.log(0.5) + 0.5 * p * math.log(2.0 * d) + math.lgamma(0.5 * p)
        vals = []
        for q in qs:
            if abs(q - 2.0) < 1e-9:
                vals.append(1.0)
                continue
            # Integrate via scaled u
            j1 = float(optimize.brentq(lambda u: special.jv(nu, u), nu + 1.0, nu + 2.5 * ((nu + 1.0) ** (1.0 / 3.0)) + 2.5))
            u_max = max(35.0, 3.0 * j1)
            def f(u):
                if u <= 0.0: return 0.0
                # Use log-safe Lambda
                jv = abs(special.jv(nu, u))
                if jv == 0.0: return 0.0
                log_lam = math.lgamma(0.5 * d) + nu * math.log(2.0 / u) + math.log(jv)
                expo = 0.5 * p * math.log(q) + (p - 1.0) * math.log(u) + q * log_lam - log_pg
                return math.exp(expo) if expo > -700 else 0.0
            v, _ = integrate.quad(f, 0.0, u_max, epsabs=1e-8, limit=200)
            vals.append(v)
        ax1.plot(qs, vals, "-", color=colors[d], lw=2.0, label=rf"$d={d}$ ($p_*={p:.2f}$)")
    ax1.axhline(1.0, color="#222222", ls="--", lw=1.2, label=r"Sharp threshold $\max(\Psi_G, \Psi_{\mathrm{n2}})$")
    ax1.set_xlabel(r"Hölder exponent $q = 1/a_i^2 \in [2, \infty)$")
    ax1.set_ylabel(r"$\Psi_{d, p_*(d)}(1/q) \,/\, \Psi_G(d, p_*(d))$")
    ax1.set_title(r"(a) Ball–Hölder functional at critical $p = p_*(d)$")
    ax1.set_xlim(2.0, 8.0)
    ax1.set_ylim(0.0, 1.07)
    ax1.legend(loc="lower right", framealpha=0.94)

    # Right panel: Zero-integral Robbins bounds B1, B2a, B2b across d = 38..120
    ds = np.arange(38, 121, 2)
    b1s, b2as, b2bs = [], [], []
    def g_main(d, p, q):
        mu = p / ((d + 2.0) * q)
        x = 0.5 * (math.sqrt(1.0 + 4.0 * mu) - 1.0)
        return math.exp(0.5 * p * (x / (2.0 * (1.0 + x)) - math.log1p(x)))
    for d in ds:
        nu = d / 2.0 - 1.0
        j1 = math.sqrt(nu * nu - 0.25) + 0.5 * math.pi
        log_Csp = 0.5 * math.log(2.0 / d) + 0.5 * d * math.log(d / math.e) + 1.0 / (6.0 * d)
        log_A = log_Csp - 0.25 * math.log(1.0 - (nu * nu - 0.25) / (j1 * j1))
        p_lo, p_hi = d - 2.0, d - 1.0
        lg_plo = 0.5 * math.log(4.0 * math.pi / p_lo) + 0.5 * p_lo * math.log(p_lo / (2.0 * math.e))
        log_t3g = (
            0.5 * p_lo * math.log(2.0) + 3.0 * log_A - (0.5 * d + 0.5) * math.log(j1)
            - math.log(0.5 * (d - 1.0)) + math.log(2.0) - 0.5 * p_lo * math.log(2.0 * d) - lg_plo
        )
        t3g = math.exp(log_t3g)
        th1, th2 = 2.0 / d, 4.5 / d
        g1 = math.exp(0.25 * p_hi * th1) * (t3g ** th1)
        g2 = math.exp(0.25 * p_hi * th2) * (t3g ** th2)
        b1s.append(math.exp(0.25 * p_hi * th1) * g_main(d, p_lo, 2.0) + g1)
        b2as.append(g_main(d, p_lo, 2.0 + th2) + g1)
        b2bs.append(g_main(d, p_lo, 2.5) + g2)
    ax2.plot(ds, b1s, "-", color="#00529B", lw=2.0, label=r"$B_1(d)$ on $[2,\, 2+2/d]$")
    ax2.plot(ds, b2as, "--", color="#D95F02", lw=2.0, label=r"$B_{2a}(d)$ on $[2+2/d,\, 2+4.5/d]$")
    ax2.plot(ds, b2bs, "-.", color="#1B9E77", lw=2.0, label=r"$B_{2b}(d)$ on $[2+4.5/d,\, 2.5]$")
    ax2.axhline(1.0, color="#C44E52", ls=":", lw=1.5, label=r"Rigorous ceiling $= 1$")
    ax2.axhline(4.0 * math.exp(-1.5), color="#555555", ls=(0, (3, 3)), lw=1.0, label=r"Limit $4e^{-3/2} \approx 0.8925$")
    ax2.set_xlabel(r"Ambient dimension $d \geq 38$")
    ax2.set_ylabel(r"Zero-integral Robbins–Stirling upper bound")
    ax2.set_title(r"(b) Uniform zero-integral closure for all $d \geq 38$")
    ax2.set_xlim(37, 121)
    ax2.set_ylim(0.74, 1.03)
    ax2.legend(loc="upper right", framealpha=0.94, fontsize=8.5)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(FIG_DIR, "fig2_ball_holder_and_sonine.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.4))

    # Left panel: Case A hypergeometric shell Phi_{5,-2.5}(u) vs concave tangent + quadratic Q(u)
    d, p = 5, 2.5
    us_in = np.linspace(0.0, 1.0, 200)
    us_out = np.linspace(1.0, 3.2, 220)
    phi_in = np.array([float(special.hyp2f1(p / 2.0, (p - d + 2.0) / 2.0, d / 2.0, u)) for u in us_in])
    phi_out = np.array([float((u ** (-p / 2.0)) * special.hyp2f1(p / 2.0, (p - d + 2.0) / 2.0, d / 2.0, 1.0 / u)) for u in us_out])
    u0 = 0.5
    phi0 = float(special.hyp2f1(p / 2.0, (p - d + 2.0) / 2.0, d / 2.0, u0))
    c1 = -(p * (p - d + 2.0) / (2.0 * d)) * float(special.hyp2f1(p / 2.0 + 1.0, (p - d + 2.0) / 2.0 + 1.0, d / 2.0 + 1.0, u0))
    A = phi0 + c1 * u0
    u_test = np.linspace(1.0, 10.0, 1000)
    rhs = np.minimum(phi_in[-1], (u_test ** (-p / 2.0)) * (1.0 - (p * (d - 2.0 - p) / (2.0 * d)) / u_test))
    c2 = float(max(0.0, np.max((rhs - (A - c1 * u_test)) / (u_test ** 2))))
    us_all = np.linspace(0.0, 3.2, 320)
    Q_vals = A - c1 * us_all + c2 * (us_all ** 2)
    tan_vals = A - c1 * us_in

    ax1.plot(us_in, phi_in, "-", color="#00529B", lw=2.2, label=r"$\Phi_{5,-2.5}(u)$ on $[0,1]$ (concave)")
    ax1.plot(us_out, phi_out, "-", color="#1B9E77", lw=2.2, label=r"$\Phi_{5,-2.5}(u)$ on $[1,\infty)$ (Euler-decreasing)")
    ax1.plot(us_in, tan_vals, ":", color="#7570B3", lw=1.6, label=r"Tangent $A - c_1 u$ at $u_0 = 1/2$")
    ax1.plot(us_all, Q_vals, "--", color="#C44E52", lw=2.0, label=r"Global majorant $Q(u)=A-c_1 u + c_2 u^2$")
    ax1.axvline(1.0, color="#888888", ls=":", lw=1.0)
    ax1.set_xlabel(r"Normalized squared radius $u = \|W\|_2^2 / a_1^2$")
    ax1.set_ylabel(r"Hypergeometric shell average $\Phi_{5,-2.5}(u)$")
    ax1.set_title(r"(a) Case A global quadratic majorant ($d=5,\, p=2.5$)")
    ax1.set_xlim(0.0, 3.2)
    ax1.set_ylim(0.18, 1.18)
    ax1.legend(loc="upper right", framealpha=0.94, fontsize=8.4)

    # Right panel: Unified Polyball Slicing R_{m+2}(m) for (B_2^m)^n, m = 1..14
    ms = np.arange(1, 15)
    rs = np.array([Rd(int(m + 2), float(m)) for m in ms])
    bar_colors = ["#C44E52" if m == 1 else ("#D95F02" if m == 2 else "#00529B") for m in ms]
    ax2.bar(ms, rs, color=bar_colors, edgecolor="black", lw=0.7, alpha=0.88, width=0.68)
    ax2.axhline(1.0, color="#222222", ls="--", lw=1.3, label=r"Threshold $R_{m+2}(m)=1$ (Gaussian $=$ two-point)")
    ax2.annotate(
        r"$m=1$ ($S^2$): $R_3(1)=\sqrt{\pi/3}>1$",
        xy=(1.0, rs[0]), xytext=(1.7, 1.13),
        arrowprops=dict(arrowstyle="->", color="#C44E52", lw=1.0),
        fontsize=8.5, color="#8C2D19",
    )
    ax2.annotate(
        r"Unique $m=2$ (polydisc):" + "\n" + r"$R_4(2)=1$ (OP00)",
        xy=(2.0, 1.0), xytext=(4.8, 0.86),
        arrowprops=dict(arrowstyle="->", color="#D95F02", lw=1.0),
        fontsize=8.8, bbox=dict(boxstyle="round,pad=0.25", fc="#FFF7EC", ec="#D95F02", lw=0.8),
    )
    ax2.text(9.0, 0.56, r"$m \geq 3$: strict Gaussian" + "\n" + r"dominance $R_{m+2}(m) < 1$" + "\n(Brzezinski polyballs)",
             fontsize=8.8, ha="center", bbox=dict(boxstyle="round,pad=0.3", fc="#EEF5FC", ec="#00529B", lw=0.8))
    ax2.set_xlabel(r"Polyball fiber dimension $m$ for $(B_2^m)^n$ ($d = m + 2,\, p = m$)")
    ax2.set_ylabel(r"Volume-slice ratio $R_{m+2}(m) = \mathrm{n2}(m+2,m) / G(m+2,m)$")
    ax2.set_title(r"(b) Uniqueness of polydisc slicing across all $(B_2^m)^n$")
    ax2.set_xticks(ms)
    ax2.set_ylim(0.0, 1.24)
    ax2.legend(loc="upper right", framealpha=0.94, fontsize=8.3)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(os.path.join(FIG_DIR, "fig3_caseA_and_polyball_slicing.png"), dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures cleanly in", FIG_DIR)
