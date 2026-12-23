import Canon.Complexity.Basic
import Canon.Complexity.Encoding
import Canon.Lemmas.Complexity.SqrtTwo
import Canon.Lemmas.Complexity.TM2Size
import Canon.Lemmas.Polynomial.EvalLtTwoPow

/-!
# No polynomial-time approximation of `1/√2` with the accuracy in binary

A fraction within `2⁻ⁿ` of `1/√2` has a denominator of at least `n / 2 - 2` binary digits. A
machine that is given `n` in binary and runs in time polynomial in the number of digits of `n`
writes far fewer letters, so it cannot write such fractions for all `n`:
`Complexity.not_inFP_binaryNat_inv_sqrt_two`.
-/

namespace Complexity

open Computability

/-- The binary numeral of a positive number `n` has `Nat.size n` digits. -/
theorem length_binaryNat_of_pos {n : ℕ} (hn : 0 < n) : (binaryNat n).length = n.size := by
  rw [binaryNat, if_neg hn.ne', List.length_reverse, List.length_map, Nat.size_eq_bits_len]

/-- The denominator of the first of two rational numbers is less than `2 ^ L`, where `L` is the
length of the word that writes the pair. -/
theorem den_lt_two_pow_length_intListCode (q : ℚ × ℚ) :
    q.1.den < 2 ^ (intListCode [q.1.num, (q.1.den : ℤ), q.2.num, (q.2.den : ℤ)]).length := by
  have h1 : q.1.den.size ≤
      (intListCode [q.1.num, (q.1.den : ℤ), q.2.num, (q.2.den : ℤ)]).length := by
    have e : (binaryInt (q.1.den : ℤ)).length = q.1.den.size + 1 := by
      rw [binaryInt, List.length_cons, Int.natAbs_natCast, length_binaryNat_of_pos q.1.den_pos]
    simp only [intListCode, List.flatMap_cons, List.flatMap_nil, List.length_append, e]
    omega
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) h1)

/-- No function in FP gives approximations of `1/√2` to within `2⁻ⁿ` when `n` is written in
binary: such an approximation has a denominator of at least `n / 2 - 2` digits, and a machine
that runs in time polynomial in the number of digits of `n` cannot write it. -/
theorem not_inFP_binaryNat_inv_sqrt_two {f : ℕ → ℚ × ℚ}
    (hf : InFP binaryNat
      (fun q : ℚ × ℚ => intListCode [q.1.num, (q.1.den : ℤ), q.2.num, (q.2.den : ℤ)]) f) :
    ¬ ∀ n : ℕ, ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - ((f n).1 + (f n).2 * Complex.I)‖ ≤ 2⁻¹ ^ n := by
  intro happ
  obtain ⟨-, -, M, p, hM⟩ := hf
  -- a number of `L` digits after the pair for `n` gives `n ≤ 2 L + 2`
  have key : ∀ n : ℕ, n ≤ 2 * (intListCode [(f n).1.num, ((f n).1.den : ℤ), (f n).2.num,
      ((f n).2.den : ℤ)]).length + 2 := by
    intro n
    set L := (intListCode [(f n).1.num, ((f n).1.den : ℤ), (f n).2.num,
      ((f n).2.den : ℤ)]).length with hL
    have hd : ((f n).1.den : ℝ) < 2 ^ L := by
      exact_mod_cast den_lt_two_pow_length_intListCode (f n)
    have hd0 : (0 : ℝ) < (f n).1.den := by exact_mod_cast (f n).1.den_pos
    have h1 := one_le_mul_abs_inv_sqrt_two_sub (f n).1
    have h2 : |(Real.sqrt 2)⁻¹ - ((f n).1 : ℝ)| ≤ 2⁻¹ ^ n := by
      refine le_trans ?_ (happ n)
      have e : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - (((f n).1 : ℂ) + ((f n).2 : ℂ) * Complex.I)).re =
          (Real.sqrt 2)⁻¹ - ((f n).1 : ℝ) := by
        simp [← Complex.ofReal_inv]
      rw [← e]
      exact Complex.abs_re_le_norm _
    have h3 : (2 : ℝ) ^ n ≤ 6 * ((f n).1.den : ℝ) ^ 2 := by
      have h4 : (2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      have h5 : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * ((f n).1.den : ℝ) ^ 2)]
    have h6 : (2 : ℝ) ^ n < 2 ^ (2 * L + 3) := by
      have h7 : ((f n).1.den : ℝ) ^ 2 < (2 ^ L) ^ 2 := by
        exact pow_lt_pow_left₀ hd hd0.le (by norm_num)
      have h8 : (2 : ℝ) ^ (2 * L + 3) = 8 * (2 ^ L) ^ 2 := by
        rw [pow_add, pow_mul']
        norm_num
        ring
      rw [h8]
      nlinarith
    have h9 : n < 2 * L + 3 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h6
    omega
  -- the output for `n = 2 ^ k` has at most polynomially many letters in `k`
  obtain ⟨k, hk⟩ := Polynomial.exists_eval_lt_two_pow
    ((2 * (Polynomial.X + Polynomial.C (TM2.opsBound M.tm) * p) + 2).comp (Polynomial.X + 1))
  have hlen : (binaryNat (2 ^ k)).length = k + 1 := by
    rw [length_binaryNat_of_pos (by positivity), Nat.size_pow]
  obtain ⟨h⟩ := hM (2 ^ k)
  have hout := TM2.length_output_le M.tm h
  simp only [List.length_map, hlen] at hout
  have hkey := key (2 ^ k)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one] at hk
  linarith

end Complexity
