/-
Closed two-forms near holomorphic curves in real dimension four.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Thick curves

A holomorphic curve in an open set of `ℂ × ℂ` with an almost complex structure `J` is a current: a
closed two-form with distributions as coefficients that is positive on complex planes. Its integrals
over small discs across the curve are intersection numbers, hence integers. We spread the curve out
over a neighbourhood of width `ε` and allow errors that are small in comparison.

The zeros of a spinor that solves the Seiberg-Witten equations with a perturbation `r` give such
forms with `ε = 1 / √r`.

## Main definitions

* `EmbeddedContact.IsNearlyStandard`: almost complex structures near the standard one.
* `EmbeddedContact.IsThickCurve`: these forms.
-/

open Complex MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- The endomorphisms `J` are complex structures near multiplication by `i` on `U`, and change
slowly with the point. -/
structure IsNearlyStandard (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K : ℝ) (U : Set (ℂ × ℂ)) : Prop where
  apply_apply (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) : J p (J p x) = -x
  norm_sub_smul_le (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) : ‖J p x - I • x‖ ≤ ‖x‖ / 8
  norm_sub_le (p q : ℂ × ℂ) (hp : p ∈ U) (hq : q ∈ U) : ‖J p - J q‖ ≤ K * ‖p - q‖

/-- The closed two-form `τ` on `U` vanishes off `Z`, is nearly positive and nearly of type `(1, 1)`
for `J`, its mass near each point of `Z` is at least a fixed part of that of a curve, and its
integrals over discs are integers. The width is `ε`, and `K` bounds all constants. -/
structure IsThickCurve (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K ε : ℝ) (U Z : Set (ℂ × ℂ))
    (τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ τ U
  extDeriv_eq_zero (p : ℂ × ℂ) (hp : p ∈ U) : extDeriv τ p = 0
  eq_zero (p : ℂ × ℂ) (hp : p ∈ U) (hpZ : p ∉ Z) : τ p = 0
  norm_le (p : ℂ × ℂ) (hp : p ∈ U) : ‖τ p‖ ≤ K / ε ^ 2
  neg_le (p : ℂ × ℂ) (hp : p ∈ U) (x : ℂ × ℂ) : -(K / ε * ‖x‖ ^ 2) ≤ τ p ![x, J p x]
  abs_sub_le (p : ℂ × ℂ) (hp : p ∈ U) (x y : ℂ × ℂ) :
    |τ p ![J p x, J p y] - τ p ![x, y]| ≤ K / ε * ‖x‖ * ‖y‖
  le_integral (p : ℂ × ℂ) (hp : p ∈ Z) (hpU : closedBall p (K * ε) ⊆ U) :
    ε ^ 2 ≤ K * ∫ q in ball p (K * ε), ‖τ q‖
  exists_integral_eq (p : ℂ × ℂ) (L : ℂ →L[ℝ] ℂ × ℂ) (hU : ∀ z, ‖z‖ ≤ 1 → p + L z ∈ U)
    (hZ : ∀ z, ‖z‖ = 1 → p + L z ∉ Z) : ∃ m : ℤ, ∫ z in ball 0 1, τ (p + L z) ![L 1, L I] = m

end EmbeddedContact
