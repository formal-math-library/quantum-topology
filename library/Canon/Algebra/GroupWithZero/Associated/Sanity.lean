import Canon.Algebra.GroupWithZero.Associated
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-- Every element is left associate to itself (`w = 1`).
Checks: ht-def-left-associate-elements. -/
theorem leftAssociated_refl {R : Type*} [Monoid R] (x : R) : LeftAssociated x x :=
  ⟨1, by simp⟩

/-- In a commutative monoid, left associate is Mathlib's `Associated`.
Checks: ht-def-left-associate-elements. -/
theorem leftAssociated_iff_associated {R : Type*} [CommMonoid R] (x y : R) :
    LeftAssociated x y ↔ Associated x y := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w⁻¹, by rw [mul_comm (w : R) y, mul_assoc, Units.mul_inv, mul_one]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, by rw [mul_comm x, ← mul_assoc, Units.inv_mul, one_mul]⟩

/-- In `M₂(ℤ)`, `E₁₁` is not left associate to `E₁₂` (although `E₁₁ = E₁₂ · (swap)` is a right
associate): left association preserves the kernel, and `E₁₂` kills `e₁` while `E₁₁` does not.
Checks: ht-def-left-associate-elements. -/
theorem not_leftAssociated_E11_E12 :
    ¬ LeftAssociated (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) !![0, 1; 0, 0] := by
  rintro ⟨w, hw⟩
  have := congrFun (congrFun hw 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
