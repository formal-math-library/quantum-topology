import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Grassmannian

/-!
# Quotients of an algebra that are given by matrices

Let `f : D → A^n` be a linear map from an `O`-algebra to a free module over a commutative
`O`-algebra `A`, such that left multiplication by an element of `D` becomes multiplication by a
matrix. If the `A`-linear extension of `f` is surjective, its kernel is a submodule of `A ⊗ D` that
is stable under left multiplication and has a quotient of rank `n`.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.MatrixQuotient

variable {O D A : Type*} [CommRing O] [Ring D] [Algebra O D] [CommRing A] [Algebra O A] {n : ℕ}
  {ρ : D → Matrix (Fin n) (Fin n) A} {f : D →ₗ[O] (Fin n → A)}

/-- Left multiplication by an element of `D` becomes multiplication by a matrix. -/
theorem liftBaseChange_one_tmul_mul (h : ∀ d x, f (d * x) = (ρ d).mulVec (f x)) (d : D)
    (x : A ⊗[O] D) :
    f.liftBaseChange A ((1 ⊗ₜ d) * x) = (ρ d).mulVec (f.liftBaseChange A x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, Matrix.mulVec_zero]
  | tmul c x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul, h, Matrix.mulVec_smul]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, Matrix.mulVec_add]

/-- The kernel is stable under left multiplication. -/
theorem liftBaseChange_mul_eq_zero (h : ∀ d x, f (d * x) = (ρ d).mulVec (f x)) (c x : A ⊗[O] D)
    (hx : f.liftBaseChange A x = 0) : f.liftBaseChange A (c * x) = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero]
  | tmul s d =>
    rw [show (s ⊗ₜ[O] d : A ⊗[O] D) = s • (1 ⊗ₜ d) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], smul_mul_assoc, map_smul,
      liftBaseChange_one_tmul_mul h, hx, Matrix.mulVec_zero, smul_zero]
  | add c c' hc hc' => rw [add_mul, map_add, hc, hc', add_zero]

/-- The kernel as a submodule with a quotient of rank `n`. -/
def kernel (hf : Function.Surjective (f.liftBaseChange A)) :
    Module.Grassmannian A (A ⊗[O] D) n where
  toSubmodule := LinearMap.ker (f.liftBaseChange A)
  finite_quotient := Module.Finite.equiv ((f.liftBaseChange A).quotKerEquivOfSurjective hf).symm
  projective_quotient :=
    Module.Projective.of_equiv ((f.liftBaseChange A).quotKerEquivOfSurjective hf).symm
  rankAtStalk_eq p := by
    have := p.nontrivial
    rw [Module.rankAtStalk_eq_of_equiv ((f.liftBaseChange A).quotKerEquivOfSurjective hf),
      Module.rankAtStalk_eq_finrank_of_free, Module.finrank_fin_fun]
    rfl

end ComplementaryLemmas.MatrixQuotient
