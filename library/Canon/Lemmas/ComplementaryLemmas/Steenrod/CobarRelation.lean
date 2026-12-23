/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.MilnorPairing

/-!
# Relations between the Adams elements in the cobar complex

For elements `a`, `b`, `c` of the augmentation ideal of the Steenrod algebra at the prime two, the
products of the values of `ξ₁ ^ 2 ^ i` that represent `h_{i+1} h_i` and `h_i h_{i+2}²` are
coboundaries: they are sums of terms that depend only on `a * b` or on `b * c`.

## Main results

* `ComplementaryLemmas.Steenrod.pairing_mul_xi_two`: the relation `h_{i+1} h_i = 0`.
* `ComplementaryLemmas.Steenrod.pairing_cobar`: the relation `h_i h_{i+2}² = 0`.
-/

open SteenrodAlgebra TensorProduct

noncomputable section

namespace ComplementaryLemmas.Steenrod

theorem add_sq_tensor (x y : DualTwo ⊗[ZMod 2] DualTwo) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h₂ : (2 : DualTwo ⊗[ZMod 2] DualTwo) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (DualTwo ⊗[ZMod 2] DualTwo)) 2]
    exact map_zero _
  linear_combination x * y * h₂

theorem comul_xi_one_pow (i : ℕ) : DualTwo.comul (DualTwo.xi 1 ^ 2 ^ i) =
    (DualTwo.xi 1 ^ 2 ^ i) ⊗ₜ 1 + 1 ⊗ₜ (DualTwo.xi 1 ^ 2 ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_one, comul_xi]
    simp [Finset.sum_range_succ, DualTwo.xi, milnorXi]
  | succ i ih => rw [pow_succ, pow_mul, map_pow, ih, add_sq_tensor]; simp

theorem comul_xi_two_pow (i : ℕ) : DualTwo.comul (DualTwo.xi 2 ^ 2 ^ i) =
    (DualTwo.xi 2 ^ 2 ^ i) ⊗ₜ 1 + ((DualTwo.xi 1 ^ 2 ^ i) ^ 2) ⊗ₜ (DualTwo.xi 1 ^ 2 ^ i) +
      1 ⊗ₜ (DualTwo.xi 2 ^ 2 ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_one, comul_xi]
    simp [Finset.sum_range_succ, DualTwo.xi, milnorXi]
  | succ i ih => rw [pow_succ, pow_mul, map_pow, ih, add_sq_tensor, add_sq_tensor]; simp [pow_mul]

theorem comul_xi_three_pow (i : ℕ) : DualTwo.comul (DualTwo.xi 3 ^ 2 ^ i) =
    (DualTwo.xi 3 ^ 2 ^ i) ⊗ₜ 1 + ((DualTwo.xi 2 ^ 2 ^ i) ^ 2) ⊗ₜ (DualTwo.xi 1 ^ 2 ^ i) +
      ((DualTwo.xi 1 ^ 2 ^ i) ^ 4) ⊗ₜ (DualTwo.xi 2 ^ 2 ^ i) + 1 ⊗ₜ (DualTwo.xi 3 ^ 2 ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_one, comul_xi]
    simp [Finset.sum_range_succ, DualTwo.xi, milnorXi]
  | succ i ih =>
    rw [pow_succ, pow_mul, map_pow, ih, add_sq_tensor, add_sq_tensor, add_sq_tensor]
    simp [pow_mul, pow_right_comm _ 4 2]

variable {a b c : SteenrodAlgebra 2}

/-- `ξ₁ ^ 2 ^ i` is primitive. -/
theorem pairing_mul_xi_one (i : ℕ) (a b : SteenrodAlgebra 2) :
    pairing (a * b) (DualTwo.xi 1 ^ 2 ^ i) = pairing a (DualTwo.xi 1 ^ 2 ^ i) * augmentation 2 b +
      augmentation 2 a * pairing b (DualTwo.xi 1 ^ 2 ^ i) := by
  simp [pairing_mul, comul_xi_one_pow, pairing_one]

/-- The relation `h_{i+1} h_i = 0`. -/
theorem pairing_mul_xi_two (i : ℕ) (ha : augmentation 2 a = 0) (hb : augmentation 2 b = 0) :
    pairing (a * b) (DualTwo.xi 2 ^ 2 ^ i) =
      pairing a (DualTwo.xi 1 ^ 2 ^ (i + 1)) * pairing b (DualTwo.xi 1 ^ 2 ^ i) := by
  simp [pairing_mul, comul_xi_two_pow, pairing_one, ha, hb, pow_succ 2 i, pow_mul]

/-- The relation `h_i h_{i+2}² = 0`. -/
theorem pairing_cobar (i : ℕ) (ha : augmentation 2 a = 0) (hb : augmentation 2 b = 0)
    (hc : augmentation 2 c = 0) {x y z : DualTwo} (hx : x = DualTwo.xi 1 ^ 2 ^ i)
    (hy : y = DualTwo.xi 2 ^ 2 ^ i) (hz : z = DualTwo.xi 3 ^ 2 ^ i) :
    pairing a x * pairing b (x ^ 4) * pairing c (x ^ 4) =
      pairing a x * pairing (b * c) (x ^ 2 * y ^ 2) +
      pairing (a * b) (z + x * y ^ 2 + x ^ 4 * y + x ^ 7) * pairing c (x ^ 2) +
      pairing (a * b) (y + x ^ 3) * pairing c (y ^ 2) +
      pairing a (y + x ^ 3) * pairing (b * c) (y ^ 2) := by
  have hx' : DualTwo.comul x = x ⊗ₜ 1 + 1 ⊗ₜ x := by rw [hx, comul_xi_one_pow]
  have hy' : DualTwo.comul y = y ⊗ₜ 1 + (x ^ 2) ⊗ₜ x + 1 ⊗ₜ y := by rw [hx, hy, comul_xi_two_pow]
  have hz' : DualTwo.comul z = z ⊗ₜ 1 + (y ^ 2) ⊗ₜ x + (x ^ 4) ⊗ₜ y + 1 ⊗ₜ z := by
    rw [hx, hy, hz, comul_xi_three_pow]
  have h₃ : DualTwo.comul (x ^ 3) = DualTwo.comul x ^ 2 * DualTwo.comul x := by
    rw [← map_pow, ← map_mul, ← pow_succ]
  have h₄ : DualTwo.comul (x ^ 4) = (DualTwo.comul x ^ 2) ^ 2 := by
    rw [← map_pow, ← map_pow, ← pow_mul]
  have h₇ : DualTwo.comul (x ^ 7) = (DualTwo.comul x ^ 2) ^ 2 * DualTwo.comul x ^ 2 *
      DualTwo.comul x := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← pow_mul, ← pow_add, ← pow_succ]
  simp only [pairing_mul, map_add, map_mul, h₃, h₄, h₇, map_pow, hx', hy', hz', add_sq_tensor,
    mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow,
    TensorProduct.map_tmul, LinearMap.mul'_apply, one_pow, one_mul, mul_one, pairing_one, ha, hb,
    hc]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, add_zero]

end ComplementaryLemmas.Steenrod
