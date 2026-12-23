/-
The additive group acting on the affine line.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Additive
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The additive group acting on the affine line

The translations `f ↦ f(X + t)` of the affine line over the rationals form an algebraic action of
the additive group, with derivative `d/dX`.
-/

noncomputable section

open HopfAlgebra Polynomial TensorProduct

namespace LieAlgebra.GKAction

/-- Translation `f ↦ f(X + t)` by `t ∈ G_a(ℚ)`. -/
def lineTranslate : Multiplicative ℚ →* (ℚ[X] ≃ₐ[ℚ] ℚ[X]) where
  toFun t := algEquivAevalXAddC (Multiplicative.toAdd t)
  map_one' := by ext p; simp
  map_mul' s t := by
    refine AlgEquiv.ext fun p ↦ ?_
    simp only [toAdd_mul, AlgEquiv.mul_apply, algEquivAevalXAddC_apply, ← comp_eq_aeval]
    rw [comp_assoc, add_comp, X_comp, C_comp, C_add, add_right_comm, add_assoc, add_comm (C _)]

/-- The values of a translation. -/
theorem lineTranslate_apply (t : Multiplicative ℚ) (p : ℚ[X]) :
    lineTranslate t p = p.comp (X + C (Multiplicative.toAdd t)) := by
  rw [comp_eq_aeval]; rfl

/-- Translations commute with `d/dX`. -/
theorem derivative_lineTranslate (t : Multiplicative ℚ) (p : ℚ[X]) :
    derivative (lineTranslate t p) = lineTranslate t (derivative p) := by
  rw [lineTranslate_apply, lineTranslate_apply, derivative_comp]
  simp

end LieAlgebra.GKAction

namespace ComplementaryLemmas.RegularFunctions

open LieAlgebra.GKAction

/-- The translations of the line form an algebraic action, with derivative `d/dX`. -/
theorem isAlgebraic_lineTranslate : (additive ℚ).IsAlgebraic
    ((AlgEquiv.toLinearMapHom ℚ ℚ[X]).comp lineTranslate)
      fun ξ ↦ additiveLieEquiv ℚ ξ • (derivative : ℚ[X] →ₗ[ℚ] ℚ[X]) := by
  refine isAlgebraic_of_forall_exists fun p ↦ ?_
  have hX : ∃ t, IsExpansion (S := additive ℚ) ((AlgEquiv.toLinearMapHom ℚ ℚ[X]).comp lineTranslate)
      (fun ξ ↦ additiveLieEquiv ℚ ξ • (derivative : ℚ[X] →ₗ[ℚ] ℚ[X])) X t :=
    ⟨X ⊗ₜ 1 + 1 ⊗ₜ additiveCoordinate ℚ, fun x ↦ by
      have hx : (additive ℚ).eval x (additiveCoordinate ℚ) = x.toAdd := rfl
      simp [lineTranslate_apply, hx, smul_eq_C_mul], fun ξ ↦ by
      simp [PointDerivation.toForm_one, additiveLieEquiv_apply]⟩
  induction p using Polynomial.induction_on with
  | C a => exact ⟨C a ⊗ₜ 1, fun x ↦ by simp [lineTranslate_apply], fun ξ ↦ by
      simp [PointDerivation.toForm_one]⟩
  | add p q hp hq => exact (expandable (S := additive ℚ) _ _).add_mem hp hq
  | monomial n a h =>
    obtain ⟨t, ht⟩ := h
    obtain ⟨u, hu⟩ := hX
    rw [pow_succ, ← mul_assoc]
    exact ht.bilinear (LinearMap.mul ℚ ℚ[X]) hu (fun x ↦ (map_mul (lineTranslate x) _ _).symm)
      fun ξ ↦ by
        simp only [LinearMap.mul_apply', LinearMap.smul_apply]
        rw [derivative_mul (f := C a * X ^ n), smul_add, smul_mul_assoc, mul_smul_comm]

end ComplementaryLemmas.RegularFunctions
