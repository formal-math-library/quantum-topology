import Canon.RingTheory.Derivation.Bimodule
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

open TensorProduct Polynomial

namespace HT.Witnesses.RingTheory.Derivation.Bimodule

attribute [local instance] TensorProduct.Algebra.module

/-- The `ℚ`-action on the diagonal bimodule `ℚ[X]` is the restricted `Aᵉ`-action. -/
instance polyBimodule_isScalarTower : IsScalarTower ℚ (ℚ[X] ⊗[ℚ] ℚ[X]ᵐᵒᵖ) ℚ[X] :=
  ⟨fun r x m => by
    change TensorProduct.Algebra.moduleAux (r • x) m = r • TensorProduct.Algebra.moduleAux x m
    rw [map_smul, LinearMap.smul_apply]⟩

/-- The formal derivative `d/dX : ℚ[X] → ℚ[X]` as an `ℚ`-linear derivation into the diagonal
`ℚ[X]`-bimodule `ℚ[X]`: `d (a b) = a d b + d a b` is `Polynomial.derivative_mul`.
This is the example `A = k[x]`, `M = A`, `d = d/dx` of a derivation of an associative algebra.
See more: Lurie, Higher Algebra, §7.3.5, unnumbered (p. 1320, second paragraph). -/
def ddX : BimoduleDerivation ℚ ℚ[X] ℚ[X] where
  toLinearMap := derivative
  leibniz' a b := by
    show derivative (a * b) = _
    simp only [derivative_mul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      TensorProduct.Algebra.smul_def, one_smul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, one_mul]
    ring

/-- `ddX` is `d/dX`. -/
theorem ddX_apply (p : ℚ[X]) : ddX p = derivative p :=
  rfl

/-- Non-degeneracy: `ddX X = 1`, so the witness is not the zero derivation. -/
theorem ddX_X : ddX X = 1 := by
  rw [ddX_apply, derivative_X]

/-- Non-degeneracy: `ddX ≠ 0`. -/
theorem ddX_ne_zero : ddX ≠ 0 := by
  intro h
  have h1 := ddX_X
  rw [h] at h1
  exact zero_ne_one h1

end HT.Witnesses.RingTheory.Derivation.Bimodule

