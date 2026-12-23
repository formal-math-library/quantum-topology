import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An angle with prescribed values of `sin²` along the powers of sixteen

For every sequence of bits there is an angle `θ` such that `sin² (16 ^ j * θ)` is small or large
according to the `j`-th bit (`Real.exists_sin_sq_pow_mul`). The angle is `π` times the number
whose digits in base `16` are `0` and `8`.
-/

namespace Real

/-- For every sequence of bits there is an angle `θ` such that `sin² (16 ^ j * θ)` is at most
`1/3` when the `j`-th bit is `true` and at least `2/3` when it is `false`: `θ / π` has the
digits `0` and `8` in base `16`, so that `16 ^ j * θ` differs from a multiple of `π`, or from an
odd multiple of `π / 2`, by at most `π / 16`. -/
theorem exists_sin_sq_pow_mul (b : ℕ → Bool) : ∃ θ : ℝ, ∀ j : ℕ,
    (b j = true → sin ((16 : ℝ) ^ j * θ) ^ 2 ≤ 1 / 3) ∧
      (b j = false → 2 / 3 ≤ sin ((16 : ℝ) ^ j * θ) ^ 2) := by
  let d : ℕ → Fin 16 := fun j => if b j then 0 else 8
  refine ⟨π * ofDigits d, fun j => ?_⟩
  have hN : ∀ n : ℕ, ∃ N : ℕ,
      (16 : ℝ) ^ n * ∑ i ∈ Finset.range n, ofDigitsTerm d i = N := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨16 * N + (d n : ℕ), ?_⟩
      have key : (16 : ℝ) ^ (n + 1) * ofDigitsTerm d n = (d n : ℕ) := by
        unfold ofDigitsTerm
        push_cast
        field_simp
      rw [Finset.sum_range_succ, mul_add, key, pow_succ, mul_comm ((16 : ℝ) ^ n) 16, mul_assoc, hN]
      push_cast
      ring
  obtain ⟨N, hN⟩ := hN j
  have h1 := ofDigits_eq_sum_add_ofDigits d j
  have h2 := ofDigits_eq_sum_add_ofDigits (fun i => d (i + j)) 1
  simp only [Nat.cast_ofNat] at h1 h2
  have hτ0 := ofDigits_nonneg fun i => d (i + 1 + j)
  have hτ1 := ofDigits_le_one fun i => d (i + 1 + j)
  obtain ⟨τ, hτ, hτ0, hτ1⟩ : ∃ τ : ℝ, (16 : ℝ) ^ j * ofDigits d = N + (d j : ℕ) / 16 + τ ∧
      0 ≤ τ ∧ τ ≤ 1 / 16 := by
    refine ⟨(16 : ℝ)⁻¹ * ofDigits fun i => d (i + 1 + j), ?_, by positivity, ?_⟩
    · rw [h1, mul_add, hN, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, h2]
      simp [ofDigitsTerm]
      ring
    · rw [inv_mul_le_iff₀ (by norm_num)]
      linarith
  have h4 : sin ((16 : ℝ) ^ j * (π * ofDigits d)) ^ 2 = sin (π * ((d j : ℕ) / 16 + τ)) ^ 2 := by
    have e : (16 : ℝ) ^ j * (π * ofDigits d) = π * ((d j : ℕ) / 16 + τ) + N * π := by
      rw [mul_left_comm, hτ]
      ring
    rw [e, sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm N 2, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [h4]
  have hs0 : 0 ≤ sin (π * τ) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
  have hs1 : sin (π * τ) ≤ 1 / 4 :=
    (sin_le (by positivity)).trans (by nlinarith [pi_le_four, pi_pos])
  have hs2 : sin (π * τ) ^ 2 ≤ 1 / 16 := by nlinarith
  constructor
  · intro hb
    have hd : (d j : ℕ) = 0 := by simp [d, hb]
    rw [hd]
    simp only [Nat.cast_zero, zero_div, zero_add]
    linarith
  · intro hb
    have hd : (d j : ℕ) = 8 := by simp [d, hb]
    have e : π * (((8 : ℕ) : ℝ) / 16 + τ) = π * τ + π / 2 := by
      push_cast
      ring
    rw [hd, e, sin_add_pi_div_two, cos_sq']
    linarith

end Real
