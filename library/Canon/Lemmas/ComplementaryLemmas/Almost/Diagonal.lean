import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Elements of a tensor square that see the two factors alike

If `z ⊗ 1` and `1 ⊗ z` have the same product with an element `E` of the tensor square of an algebra,
for every `z`, then the kernel of the multiplication kills `E`.
-/

open TensorProduct

namespace ComplementaryLemmas.Almost

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {E : B ⊗[A] B}

/-- If `z ⊗ 1` and `1 ⊗ z` agree on `E` for every `z`, then `y E = (1 ⊗ μ(y)) E` for every element
`y` of the tensor square, with `μ` the multiplication. -/
theorem mul_eq_one_tmul_mul (hE : ∀ z : B, (z ⊗ₜ[A] 1) * E = (1 ⊗ₜ z) * E) (y : B ⊗[A] B) :
    y * E = (1 ⊗ₜ Algebra.TensorProduct.lmul' A y) * E := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, tmul_zero]
  | tmul y z =>
    have h : y ⊗ₜ[A] z = (1 ⊗ₜ z) * (y ⊗ₜ 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Algebra.TensorProduct.lmul'_apply_tmul, h, mul_assoc, hE, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm z y]
  | add y z hy hz => rw [add_mul, hy, hz, map_add, tmul_add, add_mul]

/-- If `z ⊗ 1` and `1 ⊗ z` agree on `E` for every `z`, the kernel of the multiplication kills
`E`. -/
theorem mul_eq_zero_of_lmul'_eq_zero (hE : ∀ z : B, (z ⊗ₜ[A] 1) * E = (1 ⊗ₜ z) * E) {y : B ⊗[A] B}
    (hy : Algebra.TensorProduct.lmul' A y = 0) : y * E = 0 := by
  rw [mul_eq_one_tmul_mul hE, hy, tmul_zero, zero_mul]

end ComplementaryLemmas.Almost
