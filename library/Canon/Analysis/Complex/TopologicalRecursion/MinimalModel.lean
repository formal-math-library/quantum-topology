import Canon.Analysis.Complex.TopologicalRecursion.SpectralCurve
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.ComputeDegree

noncomputable section

open Polynomial

namespace TopologicalRecursion

/-- The `(p, q)` minimal model: polynomials `Q` of degree `q` and `P` of degree `p` satisfying the
Poisson equation `q Q P' - p P Q' = (p + q - 1) t₁` (Eq. (10-41), sign as in (10-42)-(10-43) and
(10-54); `t₁ / ν = (p + q - 1) t₁`). Its curve is `x = Q(ζ)`, `y = P(ζ)`.
See more: eynard-orantin-topological-recursion, Eq. (10-40).
Catalogue: qt-def-p-q-minimal-model-spectral-curve. -/
structure MinimalModelCurve (p q : ℕ) where
  /-- `x = Q(ζ)`. -/ Q : ℂ[X]
  /-- `y = P(ζ)`. -/ P : ℂ[X]
  /-- `deg Q = q`. -/ degree_Q : Q.degree = q
  /-- `deg P = p`. -/ degree_P : P.degree = p
  /-- The time `t₁`. -/ t₁ : ℂ
  /-- The Poisson equation. -/ poisson :
    C (q : ℂ) * Q * derivative P - C (p : ℂ) * P * derivative Q = C (((p : ℂ) + q - 1) * t₁)

namespace MinimalModelCurve

variable {p q : ℕ}

/-- The curve `E_(p,q)(x, y) = Res_ζ(Q(ζ) - x, P(ζ) - y)` of the `(p, q)` minimal model.
See more: eynard-orantin-topological-recursion, Eq. (10-40).
Catalogue: qt-def-p-q-minimal-model-spectral-curve. -/
def spectralCurve (M : MinimalModelCurve p q) : MvPolynomial (Fin 2) ℂ :=
  singularSpectralCurve M.Q M.P

/-- The moduli `Q_k`, `P_k` (the coefficients `Q.coeff k`, `P.coeff k`) are normalised when the
translation gauge `Q_{q-1} = 0` (for `q ≥ 1`) and the rescaling gauge `Q_{q-2} = -q Q_q` (for
`q ≥ 2`) hold. The definition constrains only `Q`.
Without that range it can fail: at `q = 1`, `Q = ζ`, `P = ζ² - 1` is normalised with `P_0 ≠ -2`,
and at `p + q = 3` it can fail when `t₁ ≠ 0`.
See more: eynard-orantin-topological-recursion, Eq. (10-45)-(10-46).
Catalogue: qt-def-normalized-moduli-of-the-p-q-minimal-model-curve. -/
def IsNormalized (M : MinimalModelCurve p q) : Prop :=
  (1 ≤ q → M.Q.coeff (q - 1) = 0) ∧ (2 ≤ q → M.Q.coeff (q - 2) = -(q : ℂ) * M.Q.coeff q)

/-- The pure-gravity `(3, 2)` minimal model: `x = ζ² - 2v`, `y = ζ³ - 3vζ`, `t₁ = 3v²`. These are
the monic Chebyshev polynomials `T₂`, `T₃` rescaled by `v`. At `ζ = √v p` the curve reads
`x = v (p² - 2)`, `y = v^{3/2} (p³ - 3p)`.
See more: eynard-orantin-topological-recursion, §10.6, unnumbered (eq. 10-106–10-110).
Catalogue: qt-def-3-2-minimal-model-pure-gravity-spectral-curve. -/
def pureGravity (v : ℂ) : MinimalModelCurve 3 2 where
  Q := X ^ 2 - C (2 * v)
  P := X ^ 3 - C (3 * v) * X
  degree_Q := by compute_degree!
  degree_P := by compute_degree!
  t₁ := 3 * v ^ 2
  poisson := by
    refine Polynomial.funext fun z => ?_
    simp only [derivative_sub, derivative_mul, derivative_X_pow, derivative_C, derivative_X,
      eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_zero, eval_one, Nat.cast_ofNat]
    ring

end MinimalModelCurve

/-- The unitary `(q + 1, q)` minimal model: `Q = T_q`, `P = T_{q+1}`, where `T_n` is the monic
Chebyshev polynomial `T_n(w + w⁻¹) = w^n + w^{-n}` (Mathlib's `Chebyshev.C`, not `Chebyshev.T`).
Its curve is `Res_ζ(T_q(ζ) - x, T_{q+1}(ζ) - y) = ± (T_{q+1}(x) - T_q(y))`.
See more: eynard-orantin-topological-recursion, Eq. (10-62)-(10-63).
Catalogue: qt-def-unitary-minimal-model-q-1-q. -/
def unitaryMinimalModelCurve (q : ℕ) : MvPolynomial (Fin 2) ℂ :=
  singularSpectralCurve (Chebyshev.C ℂ q) (Chebyshev.C ℂ (q + 1))

/-- `(ζ^{-q} Q(ζ))^r` as a power series in `w = ζ⁻¹`: the binomial series `(1 + X)^r` at
`X = w^q Q(1/w) - 1 = Q.reverse - 1`, which has no constant term when `Q` is monic of degree `q`.
Thus `Q^{a/q} = ζ^a · fracPowSeries Q (a/q)(1/ζ)`.
See more: eynard-orantin-topological-recursion, Eq. (10-48)-(10-51).
Catalogue: qt-def-p-q-minimal-model-with-times-deformed-minimal-model. -/
def fracPowSeries (Q : ℂ[X]) (r : ℂ) : PowerSeries ℂ :=
  (PowerSeries.binomialSeries ℂ r).subst ((Q.reverse : PowerSeries ℂ) - 1)

/-- The polynomial part `(Q^{a/q})₊ = Σ_{n ≤ a} c_n ζ^{a-n}` of `Q^{a/q} = Σ_n c_n ζ^{a-n}`,
`q = deg Q`, `c_n` the coefficients of `fracPowSeries Q (a/q)`.
See more: eynard-orantin-topological-recursion, Eq. (10-48)-(10-51).
Catalogue: qt-def-p-q-minimal-model-with-times-deformed-minimal-model. -/
def fracPowPosPart (Q : ℂ[X]) (a : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range (a + 1),
    C (PowerSeries.coeff n (fracPowSeries Q ((a : ℂ) / Q.natDegree))) * X ^ (a - n)

/-- The `(p, q)` minimal model deformed by the times `t_1, …, t_{p+q-2}` (stored as `time`, zero
off `1, …, p+q-2`). Here `Q = ζ^q + Σ_{j ≤ q-2} u_{q-j} ζ^j` is monic of degree `q`, and
`(Q^{p/q})₋ = Σ_{j=1}^{q-2} ((q-j)/q) t_{q-j} Q^{-j/q} + (t₁/q) ζ^{1-q} + O(ζ^{-q})`
compares the coefficients of `ζ^{-k}` for `1 ≤ k ≤ q - 1`. The polynomial `P` is
`DeformedMinimalModel.P`.
Range of `q`: the source (pp. 54–55) prints no range of `(p, q)`. Its Eq. (10-49) determines the
coefficients of `Q` in terms of the times and names `t₁` among them.
This library reads that as `2 ≤ q`, the field `two_le_q`. The bound is a reading of (10-49), and
it is NARROWER than the letter of the source, which states no range: here there is no deformed
model at `q = 0` or at `q = 1`.
See more: eynard-orantin-topological-recursion, Eq. (10-48)-(10-51).
Catalogue: qt-def-p-q-minimal-model-with-times-deformed-minimal-model. -/
structure DeformedMinimalModel (p q : ℕ) where
  /-- The times, `time k = t_k`. -/ time : ℕ → ℂ
  /-- Only `t_1, …, t_{p+q-2}` are times. -/ time_eq_zero : ∀ k, k = 0 ∨ p + q - 2 < k → time k = 0
  /-- `x = Q(ζ)`. -/ Q : ℂ[X]
  /-- `Q` is monic. -/ monic : Q.Monic
  /-- `deg Q = q`. -/ natDegree_Q : Q.natDegree = q
  /-- `2 ≤ q`, read from Eq. (10-49); the page prints no range. -/ two_le_q : 2 ≤ q
  /-- `Q` has no `ζ^{q-1}` term. -/ coeff_Q : Q.coeff (q - 1) = 0
  /-- Eq. (10-49), coefficient of `ζ^{-k}`. -/ negPart : ∀ k, 0 < k → k < q →
    PowerSeries.coeff (p + k) (fracPowSeries Q ((p : ℂ) / q)) = PowerSeries.coeff k
      (∑ j ∈ Finset.Icc 1 (q - 2), PowerSeries.C ((((q - j : ℕ) : ℂ) / q) * time (q - j)) *
          PowerSeries.X ^ j * fracPowSeries Q (-(j : ℂ) / q) +
        PowerSeries.C (time 1 / q) * PowerSeries.X ^ (q - 1))

namespace DeformedMinimalModel

variable {p q : ℕ}

/-- `P = (Q^{p/q})₊ - Σ_{j=1}^{p-1} ((j+q)/q) t_{q+j-1} (Q^{j/q})₊`, Eq. (10-50) as printed.
See more: eynard-orantin-topological-recursion, Eq. (10-48)-(10-51).
Catalogue: qt-def-p-q-minimal-model-with-times-deformed-minimal-model. -/
def P (M : DeformedMinimalModel p q) : ℂ[X] :=
  fracPowPosPart M.Q p - ∑ j ∈ Finset.Icc 1 (p - 1),
    C (((j : ℂ) + q) / q * M.time (q + j - 1)) * fracPowPosPart M.Q j

/-- The classical spectral curve `E_(p,q)(x, y) = Res_ζ(Q(ζ) - x, P(ζ) - y)` of the deformed model.
Eq. (10-51) writes `Res(x - Q, y - P)`, which is `(-1)^{p+q}` times this.
See more: eynard-orantin-topological-recursion, Eq. (10-48)-(10-51).
Catalogue: qt-def-p-q-minimal-model-with-times-deformed-minimal-model. -/
def spectralCurve (M : DeformedMinimalModel p q) : MvPolynomial (Fin 2) ℂ :=
  singularSpectralCurve M.Q M.P

end DeformedMinimalModel

end TopologicalRecursion
