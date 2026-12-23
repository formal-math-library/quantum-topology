import Canon.Algebra.Algebra.Commutative
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.NormNum

namespace CommutativeAlgebraSanity

open Algebra
open scoped TensorProduct

section General

variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-! ### The law on elements -/

/-- The flip law `μ ∘ τ = μ` says that any two elements of `A` commute. -/
theorem isCommutative_iff_mul_comm : IsCommutative F A ↔ ∀ a b : A, a * b = b * a := by
  constructor
  · intro h a b
    have := congrArg (fun f : A ⊗[F] A →ₗ[F] A => f (b ⊗ₜ[F] a)) h
    simpa using this
  · intro h
    refine TensorProduct.ext' fun a b => ?_
    simpa using h b a

/-- The flip law says that every element is central. -/
theorem isCommutative_iff_center_eq_top : IsCommutative F A ↔ Subalgebra.center F A = ⊤ := by
  rw [isCommutative_iff_mul_comm, _root_.eq_top_iff]
  constructor
  · intro h a _
    exact Subalgebra.mem_center_iff.2 fun b => h b a
  · intro h a b
    exact Subalgebra.mem_center_iff.1 (h (Set.mem_univ b)) a

/-- On a pure tensor the flip law reads `b * a = a * b`. -/
theorem mul'_comm_tmul (a b : A) :
    (LinearMap.mul' F A ∘ₗ (TensorProduct.comm F A A).toLinearMap) (a ⊗ₜ[F] b) = b * a := by
  simp

/-! ### Properties -/

/-- The centre of any algebra is a commutative algebra. -/
theorem isCommutative_center : IsCommutative F (Subalgebra.center F A) := by
  rw [isCommutative_iff_mul_comm]
  intro a b
  exact Subtype.ext (Subalgebra.mem_center_iff.1 b.2 (a : A))

/-- A subalgebra of a commutative algebra is commutative. -/
theorem isCommutative_subalgebra (h : IsCommutative F A) (S : Subalgebra F A) :
    IsCommutative F S := by
  rw [isCommutative_iff_mul_comm] at h ⊢
  intro a b
  exact Subtype.ext (h a b)

/-- An algebra is commutative exactly when its opposite algebra is. -/
theorem isCommutative_op_iff : IsCommutative F Aᵐᵒᵖ ↔ IsCommutative F A := by
  rw [isCommutative_iff_mul_comm, isCommutative_iff_mul_comm]
  constructor
  · intro h a b
    exact MulOpposite.op_injective (by simpa using h (MulOpposite.op b) (MulOpposite.op a))
  · intro h a b
    exact MulOpposite.unop_injective (by simpa using h b.unop a.unop)

end General

/-! ### Examples -/

/-- An algebra whose ring is commutative is a commutative algebra. -/
theorem isCommutative_of_commRing (F A : Type*) [Field F] [CommRing A] [Algebra F A] :
    IsCommutative F A :=
  (isCommutative_iff_mul_comm F A).2 mul_comm

/-- A field is a commutative algebra over itself. -/
theorem isCommutative_self (F : Type*) [Field F] : IsCommutative F F :=
  isCommutative_of_commRing F F

/-- The polynomial algebra `ℚ[X]` is commutative. -/
theorem isCommutative_polynomial : IsCommutative ℚ (Polynomial ℚ) :=
  isCommutative_of_commRing ℚ _

/-- `ℂ` is a commutative algebra over `ℝ`. -/
theorem isCommutative_complex : IsCommutative ℝ ℂ :=
  isCommutative_of_commRing ℝ ℂ

/-! ### Non-examples -/

/-- The algebra of `2 × 2` rational matrices is not commutative: `E₁₂ E₂₁ ≠ E₂₁ E₁₂`. -/
theorem not_isCommutative_matrix : ¬ IsCommutative ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [isCommutative_iff_mul_comm]
  intro h
  have h' := h !![0, 1; 0, 0] !![0, 0; 1, 0]
  have h00 := congrFun (congrFun h' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The rational quaternions are not a commutative algebra: `i j = k` and `j i = -k`. -/
theorem not_isCommutative_quaternion : ¬ IsCommutative ℚ (Quaternion ℚ) := by
  rw [isCommutative_iff_mul_comm]
  intro h
  have hk := congrArg (fun q : Quaternion ℚ => q.imK) (h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩)
  have e1 := Quaternion.imK_mul (⟨0, 1, 0, 0⟩ : Quaternion ℚ) ⟨0, 0, 1, 0⟩
  have e2 := Quaternion.imK_mul (⟨0, 0, 1, 0⟩ : Quaternion ℚ) ⟨0, 1, 0, 0⟩
  have hk' := e1.symm.trans (hk.trans e2)
  norm_num at hk'

end CommutativeAlgebraSanity
