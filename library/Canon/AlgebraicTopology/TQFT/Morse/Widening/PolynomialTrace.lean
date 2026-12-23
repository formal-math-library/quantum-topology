import Canon.AlgebraicTopology.TQFT.Morse
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Free


noncomputable section

namespace MorseWideningPolynomialTrace

open Polynomial MorseDecomposition

theorem cup_operator_tprod {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (τ : A →ₗ[K] K) (p : A) :
    PiTensorProduct.isEmptyEquiv Empty
        (ElementaryType.cup.operator τ (PiTensorProduct.tprod K fun _ : Unit => p)) = τ p := by
  simp only [ElementaryType.operator, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.apply_symm_apply,
    PiTensorProduct.subsingletonEquiv_apply_tprod]

theorem cup_operator_polynomial :
    PiTensorProduct.isEmptyEquiv Empty (ElementaryType.cup.operator (lcoeff ℚ 0)
        (PiTensorProduct.tprod ℚ fun _ : Unit => (X + 1 : ℚ[X]))) = 1 ∧
      PiTensorProduct.isEmptyEquiv Empty (ElementaryType.cup.operator (lcoeff ℚ 0)
        (PiTensorProduct.tprod ℚ fun _ : Unit => (X : ℚ[X]))) = 0 := by
  rw [cup_operator_tprod, cup_operator_tprod, lcoeff_apply, lcoeff_apply, coeff_add, coeff_X_zero,
    coeff_one_zero, zero_add]
  exact ⟨rfl, rfl⟩

theorem lcoeff_zero_degenerate :
    (X : ℚ[X]) ≠ 0 ∧ ∀ b : ℚ[X], lcoeff ℚ 0 (X * b) = 0 :=
  ⟨X_ne_zero, fun b => coeff_X_mul_zero b⟩

theorem not_finite_polynomial : ¬ Module.Finite ℚ ℚ[X] := fun _ =>
  (Module.Finite.finite_basis (basisMonomials ℚ)).false

theorem wider_than_frobenius :
    PiTensorProduct.isEmptyEquiv Empty (ElementaryType.cup.operator (lcoeff ℚ 0)
        (PiTensorProduct.tprod ℚ fun _ : Unit => (X + 1 : ℚ[X]))) = 1 ∧
      (∃ a : ℚ[X], a ≠ 0 ∧ ∀ b : ℚ[X], lcoeff ℚ 0 (a * b) = 0) ∧ ¬ Module.Finite ℚ ℚ[X] :=
  ⟨cup_operator_polynomial.1, ⟨X, lcoeff_zero_degenerate⟩, not_finite_polynomial⟩

theorem cup_operator_rat (a : ℚ) :
    PiTensorProduct.isEmptyEquiv Empty (ElementaryType.cup.operator (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
        (PiTensorProduct.tprod ℚ fun _ : Unit => a)) = a ∧
      (a ≠ 0 → ∃ b : ℚ, (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (a * b) ≠ 0) :=
  ⟨cup_operator_tprod _ a, fun ha => ⟨1, by rw [LinearMap.id_apply, mul_one]; exact ha⟩⟩

end MorseWideningPolynomialTrace
