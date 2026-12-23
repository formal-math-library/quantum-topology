/-
Tests for the second function of the spectral curve of a torus-knot brane.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirror
import Canon.Lemmas.StatementNotions.TorusKnotMirror.OnePointForm
import Canon.Lemmas.StatementNotions.TorusKnotMirror.SignChange
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the function `Y`

* values, one with a negative exponent;
* with `Q δ - P γ = 1` the two functions give back the coordinates, `U = X^δ Y^(-P)` and
  `V = X^(-γ) Y^Q`, and they do not if the determinant is not `1`;
* on the curve it is holomorphic and nowhere zero;
* the differential of `log Y`, and its link with `mirrorDy`, which is that of `-log Y`;
* the other choices of `(γ, δ)` multiply `Y` by powers of `X`;
* the integrand of the disc potential is that of `log Y dX/X` less its pole at `η = 0`, and the
  recursion for `(-log X, log Y)` is that for `(log X, -log Y)`.
-/

namespace StatementNotions.TorusKnotMirror.Sanity

open GromovWitten.TorusKnotBrane
open scoped Topology

/-- Values: for `(γ, δ) = (1, 2)`, `q = 0`, `U = 1` it is `1 · (-2)² = 4`; for `(2, 1)`, `q = 0`,
`U = 3` it is `9 · (-4)`; for `(0, -1)`, `q = 3`, `U = 1` it is `(-1/2)⁻¹`. -/
theorem mirrorY_values :
    mirrorY 1 2 0 1 = 4 ∧ mirrorY 2 1 0 3 = -36 ∧ mirrorY 0 (-1) 3 1 = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mirrorY, mirrorV, zpow_neg, zpow_ofNat] <;> norm_num

/-- `U` and `V` themselves are the cases `(1, 0)` and `(0, 1)`. -/
theorem mirrorY_coordinates (q U : ℂ) :
    mirrorY 1 0 q U = U ∧ mirrorY 0 1 q U = mirrorV q U := by
  constructor <;> simp [mirrorY]

/-- With `Q δ - P γ = 1` the functions `X` and `Y` give back the coordinate `U = X^δ Y^(-P)`. -/
theorem coordinateU_eq {P Q γ δ : ℤ} (hdet : Q * δ - P * γ = 1) {q U : ℂ} (h0 : U ≠ 0)
    (h1 : 1 + U ≠ 0) (h2 : 1 + q * U ≠ 0) :
    mirrorX P Q q U ^ δ * mirrorY γ δ q U ^ (-P) = U := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have e1 : Q * δ + γ * -P = 1 := by linear_combination hdet
  have e2 : P * δ + δ * -P = 0 := by ring
  rw [mirrorX, mirrorY, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add₀ h0, ← zpow_add₀ hV, e1, e2, zpow_one, zpow_zero, mul_one]

/-- With `Q δ - P γ = 1` the functions `X` and `Y` give back the coordinate
`V = X^(-γ) Y^Q`. -/
theorem coordinateV_eq {P Q γ δ : ℤ} (hdet : Q * δ - P * γ = 1) {q U : ℂ} (h0 : U ≠ 0)
    (h1 : 1 + U ≠ 0) (h2 : 1 + q * U ≠ 0) :
    mirrorX P Q q U ^ (-γ) * mirrorY γ δ q U ^ Q = mirrorV q U := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have e1 : Q * -γ + γ * Q = 0 := by ring
  have e2 : P * -γ + δ * Q = 1 := by linear_combination hdet
  rw [mirrorX, mirrorY, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_mul_mul_comm, ← zpow_add₀ h0, ← zpow_add₀ hV, e1, e2, zpow_zero, zpow_one, one_mul]

/-- For the determinant `2 · 1 - 0 · 1 = 2` the coordinate `U` is not given back. -/
theorem coordinateU_fails : mirrorX 0 2 0 2 ^ (1 : ℤ) * mirrorY 1 1 0 2 ^ (-(0 : ℤ)) ≠ 2 := by
  norm_num [mirrorX, mirrorY, mirrorV]

/-- Two choices of `(γ, δ)` differ by a multiple of `(Q, P)`, and then `Y` by a power of `X`. -/
theorem mirrorY_shift (γ δ P Q k : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) :
    mirrorY (γ + Q * k) (δ + P * k) q U = mirrorY γ δ q U * mirrorX P Q q U ^ k := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  rw [mirrorY, mirrorY, mirrorX, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_add₀ h0, zpow_add₀ hV]
  ring

/-- At the points of the curve, where `U`, `1 + U` and `1 + q U` do not vanish, `Y` is holomorphic
and not zero. -/
theorem differentiableAt_mirrorY (γ δ : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) :
    DifferentiableAt ℂ (mirrorY γ δ q) U ∧ mirrorY γ δ q U ≠ 0 := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (mirrorV q) U := by
    unfold mirrorV
    fun_prop (disch := assumption)
  exact ⟨(differentiableAt_zpow.2 (Or.inl h0)).mul (hd.zpow (Or.inl hV)),
    mul_ne_zero (zpow_ne_zero _ h0) (zpow_ne_zero _ hV)⟩

/-- The library's `mirrorDy` is the differential of `-log Y`. -/
theorem logDeriv_mirrorY_eq_neg_mirrorDy (γ δ : ℤ) (q U : ℂ) :
    logDeriv (mirrorY γ δ q) U = -mirrorDy γ δ q U := by
  rw [mirrorDy, neg_neg]
  rfl

/-- Off the zeros and poles `d log Y = γ/U + δ (1/(1+U) - q/(1+qU))`. -/
theorem logDeriv_mirrorY (γ δ : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) :
    logDeriv (mirrorY γ δ q) U = γ / U + δ * (1 / (1 + U) - q / (1 + q * U)) := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (mirrorV q) U := by
    unfold mirrorV
    fun_prop (disch := assumption)
  have hlog : logDeriv (mirrorV q) U = 1 / (1 + U) - q / (1 + q * U) := by
    have h : HasDerivAt (mirrorV q)
        ((-1 * (1 + q * U) - -(1 + U) * (q * 1)) / (1 + q * U) ^ 2) U :=
      (((hasDerivAt_id U).const_add 1).fun_neg).fun_div
        (((hasDerivAt_id U).const_mul q).const_add 1) h2
    rw [logDeriv_apply, h.deriv, mirrorV]
    field_simp
    ring
  unfold mirrorY
  rw [logDeriv_mul (f := fun t => t ^ γ) (g := fun t => mirrorV q t ^ δ) U
    (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
    (hd.zpow (Or.inl hV)), logDeriv_zpow, logDeriv_fun_zpow hd, hlog]

/-- At a zero of `d log X` one has `P · d log Y = -1/U`: `y = log Y` is regular at the ramification
points and its differential does not vanish there. -/
theorem logDeriv_mirrorY_at_ramification {P Q : ℕ} {γ δ : ℤ}
    (hdet : (Q : ℤ) * δ - (P : ℤ) * γ = 1) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) (hU : (Q : ℂ) / U + P * (1 / (1 + U) - q / (1 + q * U)) = 0) :
    (P : ℂ) * logDeriv (mirrorY γ δ q) U = -(1 / U) := by
  have hd : (Q : ℂ) * δ - (P : ℂ) * γ = 1 := by exact_mod_cast hdet
  rw [logDeriv_mirrorY γ δ h0 h1 h2]
  linear_combination (δ : ℂ) * hU - hd / U

/-- Along a mirror coordinate the integrand `d log V` of the disc potential is `Q · d log Y` less
the pole `γ Q dη/η`, so with `dX/X = Q dη/η` the disc potential is the integral of `log Y dX/X`
with its logarithmic part left out. -/
theorem disc_integrand {P : ℤ} {Q : ℕ} {γ δ : ℤ} {q : ℂ} {ρ : ℂ → ℂ}
    (hdet : (Q : ℤ) * δ - P * γ = 1) (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝[≠] (0 : ℂ), logDeriv (mirrorV q) (ρ η) * deriv ρ η =
      Q * (logDeriv (mirrorY γ δ q) (ρ η) * deriv ρ η) - γ * Q / η :=
  logDeriv_mirrorV_mul_deriv_eq hdet hρ

open TopologicalRecursion in
/-- The recursion for `x = -log X`, `y = log Y` is the one for `x = log X`, `y = -log Y`. -/
theorem invariants_iff (P Q γ δ : ℤ) (q : ℂ) (R : Finset ℂ) (σ : ℂ → ℂ → ℂ)
    (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) :
    IsGenusZeroInvariants (fun U => -logDeriv (mirrorX P Q q) U) (logDeriv (mirrorY γ δ q))
        R σ ω ↔
      IsGenusZeroInvariants (logDeriv (mirrorX P Q q)) (mirrorDy γ δ q) R σ ω := by
  have h : logDeriv (mirrorY γ δ q) = -mirrorDy γ δ q :=
    funext fun U => logDeriv_mirrorY_eq_neg_mirrorDy γ δ q U
  rw [h]
  exact isGenusZeroInvariants_neg_neg_iff

end StatementNotions.TorusKnotMirror.Sanity
