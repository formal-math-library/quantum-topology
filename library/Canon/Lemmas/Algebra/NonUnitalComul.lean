import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# A comultiplication that is not unital

On the algebra `R × R`, with the idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`, the linear map `Δ`
with `Δ e₁ = e₁ ⊗ e₁` and `Δ e₂ = e₁ ⊗ e₂ + e₂ ⊗ e₁` is coassociative and multiplicative, and the
first projection is a counit for it, but `Δ 1 = 1 ⊗ 1 - e₂ ⊗ e₂` is not `1 ⊗ 1`.  It serves as a
non-example for notions of bialgebra.
-/

open scoped TensorProduct

namespace Prod

variable (R : Type*) [CommRing R]

/-- The map `Δ` on `R × R` with `Δ e₁ = e₁ ⊗ e₁` and `Δ e₂ = e₁ ⊗ e₂ + e₂ ⊗ e₁`, for the
idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`. -/
noncomputable def nonUnitalComul : R × R →ₗ[R] (R × R) ⊗[R] (R × R) :=
  (LinearMap.fst R R R).smulRight (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
    (LinearMap.snd R R R).smulRight
      (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R)) + ((0 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (0 : R)))

/-- The value of `Δ` on `(a, b)` is `a e₁ ⊗ e₁ + b (e₁ ⊗ e₂ + e₂ ⊗ e₁)`. -/
theorem nonUnitalComul_apply (x : R × R) :
    nonUnitalComul R x = x.1 • (((1 : R), (0 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) +
      x.2 • (((1 : R), (0 : R)) ⊗ₜ[R] ((0 : R), (1 : R)) +
        ((0 : R), (1 : R)) ⊗ₜ[R] ((1 : R), (0 : R))) :=
  rfl

/-- `Δ` is multiplicative for the multiplication of the tensor product of algebras. -/
theorem nonUnitalComul_mul (x y : R × R) :
    nonUnitalComul R (x * y) = nonUnitalComul R x * nonUnitalComul R y := by
  simp only [nonUnitalComul_apply, Prod.fst_mul, Prod.snd_mul, mul_add, add_mul,
    smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, Prod.mk_mul_mk, mul_one, mul_zero,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, zero_add,
    Prod.mk_zero_zero, smul_add]

/-- `Δ` is coassociative. -/
theorem nonUnitalComul_coassoc :
    (TensorProduct.assoc R (R × R) (R × R) (R × R)).toLinearMap ∘ₗ
        (nonUnitalComul R).rTensor (R × R) ∘ₗ nonUnitalComul R =
      (nonUnitalComul R).lTensor (R × R) ∘ₗ nonUnitalComul R := by
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)
  · simp [nonUnitalComul_apply]
  · simp [nonUnitalComul_apply, TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel

/-- The first projection is a left counit of `Δ`. -/
theorem rTensor_fst_comp_nonUnitalComul :
    (AlgHom.fst R R R).toLinearMap.rTensor (R × R) ∘ₗ nonUnitalComul R =
      TensorProduct.mk R R (R × R) 1 := by
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)
  · simp [nonUnitalComul_apply]
  · simp [nonUnitalComul_apply]

/-- The first projection is a right counit of `Δ`. -/
theorem lTensor_fst_comp_nonUnitalComul :
    (AlgHom.fst R R R).toLinearMap.lTensor (R × R) ∘ₗ nonUnitalComul R =
      (TensorProduct.mk R (R × R) R).flip 1 := by
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)
  · simp [nonUnitalComul_apply]
  · simp [nonUnitalComul_apply]

/-- `Δ` is not unital: `Δ 1` is not `1 ⊗ 1`. -/
theorem nonUnitalComul_one_ne [Nontrivial R] :
    nonUnitalComul R 1 ≠ (1 : R × R) ⊗ₜ[R] (1 : R × R) := by
  intro h
  have h2 := congrArg (fun t => LinearMap.mul' R R
    (TensorProduct.map (LinearMap.snd R R R) (LinearMap.snd R R R) t)) h
  simp [nonUnitalComul_apply] at h2

end Prod
