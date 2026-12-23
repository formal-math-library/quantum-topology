/-
The coloured Jones polynomial of a block sum of braid words.
-/
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.YangBaxter.BlockSum

/-!
# The coloured Jones polynomial of a block sum

The block sum of two braid words shares one strand between the two words, and its closure is a
connected sum of the closures of the words.  The normalised coloured Jones polynomial is
multiplicative under this operation: cutting the closed braid of the block sum open at its first
strand leaves a scalar operator, and the second word contributes its own scalar on the common
strand (`YangBaxter.oneTangle_blockSum`).

* `ColoredJones.wordExponent_blockSum`: the exponent sum of a block sum.
* `ColoredJones.normalized_blockSum`: the normalised coloured Jones polynomial of a block sum
  is the product of those of the two words.
-/

open LaurentPolynomial

namespace ColoredJones

variable {m n : ℕ}

/-- The exponent sum of a block sum is the sum of the exponent sums of the two words. -/
theorem wordExponent_blockSum (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) :
    wordExponent (Braid.blockSum w₁ w₂) = wordExponent w₁ + wordExponent w₂ := by
  unfold wordExponent Braid.blockSum
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

/-- **The coloured Jones polynomial of a block sum.**  The normalised coloured Jones polynomial
of the block sum of two braid words, whose closure is a connected sum of the closures of the
two words, is the product of the normalised coloured Jones polynomials of the words. -/
theorem normalized_blockSum (N : ℕ) (w₁ : List (Fin (m + 1 - 1) × Bool))
    (w₂ : List (Fin (n + 1 - 1) × Bool)) :
    normalized N (m + n + 1) (Braid.blockSum w₁ w₂) =
      normalized N (m + 1) w₁ * normalized N (n + 1) w₂ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [normalized_zero_succ, normalized_zero_succ, zero_mul]
  · have h₁ := oneTangle_eq_smul_one N (m + 1) hN (by omega) w₁
    have h₂ := oneTangle_eq_smul_one N (n + 1) hN (by omega) w₂
    have h₁₂ := oneTangle_eq_smul_one N (m + n + 1) hN (by omega) (Braid.blockSum w₁ w₂)
    rw [YangBaxter.oneTangle_blockSum _ _ _ w₁ w₂ h₂, h₁, smul_smul] at h₁₂
    have h0 := congrFun (congrFun h₁₂ ⟨0, hN⟩) ⟨0, hN⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
    rw [wordExponent_blockSum] at h0
    have hT : (T (-(((N : ℤ) ^ 2 - 1) * (wordExponent w₁ + wordExponent w₂))) :
        LaurentPolynomial ℤ) =
        T (-(((N : ℤ) ^ 2 - 1) * wordExponent w₂)) *
          T (-(((N : ℤ) ^ 2 - 1) * wordExponent w₁)) := by
      rw [← T_add]
      congr 1
      ring
    rw [hT] at h0
    have hu : IsUnit (T (-(((N : ℤ) ^ 2 - 1) * wordExponent w₂)) *
        T (-(((N : ℤ) ^ 2 - 1) * wordExponent w₁)) : LaurentPolynomial ℤ) :=
      (isUnit_T _).mul (isUnit_T _)
    refine hu.mul_left_cancel ?_
    rw [← h0]
    ring

end ColoredJones
