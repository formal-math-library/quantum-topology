import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rational approximations of `1/√2`

The pairs `(p, q) = (1, 1), (3, 2), (7, 5), (17, 12), …` with `p' = p + 2 q` and `q' = p + q`
satisfy `p² - 2 q² = ±1`, so that `q / p` is a fraction in lowest terms that tends to `1/√2`:
the `n`-th one differs from `1/√2` by at most `4⁻ⁿ / √2`. In the other direction, no fraction
with denominator `d` is closer to `1/√2` than `1 / (6 d²)`.
-/

namespace Complexity

/-- The `n`-th pair `(p, q)` of the sequence `(1, 1), (3, 2), (7, 5), (17, 12), …`, in which
`(p, q)` is followed by `(p + 2 q, p + q)`. -/
def sqrtTwoPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((sqrtTwoPair n).1 + 2 * (sqrtTwoPair n).2, (sqrtTwoPair n).1 + (sqrtTwoPair n).2)

/-- `p² - 2 q² = (-1)ⁿ⁺¹`. -/
theorem sqrtTwoPair_sq_sub (n : ℕ) :
    ((sqrtTwoPair n).1 : ℤ) ^ 2 - 2 * ((sqrtTwoPair n).2 : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [sqrtTwoPair]
  | succ n ih =>
    simp only [sqrtTwoPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ (-1 : ℤ) (n + 1), ← ih]
    ring

/-- Both numbers of a pair are positive. -/
theorem sqrtTwoPair_pos (n : ℕ) : 0 < (sqrtTwoPair n).1 ∧ 0 < (sqrtTwoPair n).2 := by
  induction n with
  | zero => simp [sqrtTwoPair]
  | succ n ih =>
    simp only [sqrtTwoPair]
    omega

/-- The two numbers of a pair are coprime. -/
theorem coprime_sqrtTwoPair (n : ℕ) : Nat.Coprime (sqrtTwoPair n).1 (sqrtTwoPair n).2 := by
  have h := sqrtTwoPair_sq_sub n
  rw [← Nat.isCoprime_iff_coprime]
  rcases Nat.even_or_odd (n + 1) with he | ho
  · rw [he.neg_one_pow] at h
    exact ⟨(sqrtTwoPair n).1, -2 * (sqrtTwoPair n).2, by linear_combination h⟩
  · rw [ho.neg_one_pow] at h
    exact ⟨-(sqrtTwoPair n).1, 2 * (sqrtTwoPair n).2, by linear_combination -h⟩

/-- `p ≤ 2 q`. -/
theorem sqrtTwoPair_fst_le (n : ℕ) : (sqrtTwoPair n).1 ≤ 2 * (sqrtTwoPair n).2 := by
  induction n with
  | zero => simp [sqrtTwoPair]
  | succ n ih =>
    simp only [sqrtTwoPair]
    omega

/-- The first number of the `n`-th pair is at least `2ⁿ`. -/
theorem two_pow_le_sqrtTwoPair (n : ℕ) : 2 ^ n ≤ (sqrtTwoPair n).1 := by
  induction n with
  | zero => simp [sqrtTwoPair]
  | succ n ih =>
    have := sqrtTwoPair_fst_le n
    simp only [sqrtTwoPair, pow_succ]
    omega

/-- The fraction `q / p` of the `n`-th pair differs from `1/√2` by at most `4⁻ⁿ / √2`. -/
theorem sqrt_two_mul_abs_sqrtTwoPair_sub_le (n : ℕ) :
    Real.sqrt 2 * |((sqrtTwoPair n).2 : ℝ) / (sqrtTwoPair n).1 - (Real.sqrt 2)⁻¹| ≤
      ((2 : ℝ)⁻¹ ^ n) ^ 2 := by
  have hp0 : (0 : ℝ) < ((sqrtTwoPair n).1 : ℝ) := by exact_mod_cast (sqrtTwoPair_pos n).1
  have hq0 : (0 : ℝ) < ((sqrtTwoPair n).2 : ℝ) := by exact_mod_cast (sqrtTwoPair_pos n).2
  have hpn : (2 : ℝ) ^ n ≤ ((sqrtTwoPair n).1 : ℝ) := by
    exact_mod_cast two_pow_le_sqrtTwoPair n
  have hsq : |((sqrtTwoPair n).1 : ℝ) ^ 2 - 2 * ((sqrtTwoPair n).2 : ℝ) ^ 2| = 1 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (sqrtTwoPair_sq_sub n)
    push_cast at h
    rw [h, abs_pow, abs_neg, abs_one, one_pow]
  generalize ((sqrtTwoPair n).1 : ℝ) = p at *
  generalize ((sqrtTwoPair n).2 : ℝ) = q at *
  set r : ℝ := Real.sqrt 2 with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have e : r * (q / p - r⁻¹) = (2 * q ^ 2 - p ^ 2) / (p * (q * r + p)) := by
    field_simp
    nlinarith [hr2]
  have hden : 0 < p * (q * r + p) := by positivity
  rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0, e, abs_div, abs_of_pos hden, abs_sub_comm, hsq,
    div_le_iff₀ hden]
  have h2 : ((2 : ℝ)⁻¹ ^ n) ^ 2 * (2 ^ n) ^ 2 = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have h3 : (2 : ℝ) ^ n * 2 ^ n ≤ p * (q * r + p) := by
    have : p * p ≤ p * (q * r + p) := by
      apply mul_le_mul_of_nonneg_left _ hp0.le
      nlinarith [mul_pos hq0 hr0]
    have h4 : (2 : ℝ) ^ n * 2 ^ n ≤ p * p := mul_le_mul hpn hpn (by positivity) hp0.le
    linarith
  have h5 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ n) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

/-- No rational number is close to `1/√2`: a fraction `r` with denominator `d` has
`1 ≤ 6 d² |1/√2 - r|`. -/
theorem one_le_mul_abs_inv_sqrt_two_sub (r : ℚ) :
    1 ≤ 6 * (r.den : ℝ) ^ 2 * |(Real.sqrt 2)⁻¹ - (r : ℝ)| := by
  set α : ℝ := (Real.sqrt 2)⁻¹ with hα
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hα0 : 0 < α := inv_pos.2 hs0
  have hα2 : 2 * α ^ 2 = 1 := by
    rw [hα, inv_pow, pow_two, hs2]
    norm_num
  have hα1 : α < 1 := by nlinarith
  have hirr : Irrational α := irrational_sqrt_two.inv
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hr : (r : ℝ) = (r.num : ℝ) / r.den := by
    rw [Rat.cast_def]
  -- the integer `2 p² - d²` is not zero
  have hint : (2 * r.num ^ 2 - (r.den : ℤ) ^ 2 : ℤ) ≠ 0 := by
    intro h0
    have h1 : (2 : ℝ) * (r.num : ℝ) ^ 2 - (r.den : ℝ) ^ 2 = 0 := by exact_mod_cast h0
    have h2 : 2 * (r : ℝ) ^ 2 = 1 := by
      rw [hr, div_pow]
      field_simp
      linarith
    have h3 : ((r : ℝ) - α) * ((r : ℝ) + α) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact hirr ⟨r, by linarith⟩
    · exact hirr ⟨-r, by push_cast; linarith⟩
  have hone : (1 : ℝ) ≤ |2 * (r.num : ℝ) ^ 2 - (r.den : ℝ) ^ 2| := by
    have := Int.one_le_abs hint
    exact_mod_cast this
  have hkey : |2 * (r : ℝ) ^ 2 - 1| * (r.den : ℝ) ^ 2 =
      |2 * (r.num : ℝ) ^ 2 - (r.den : ℝ) ^ 2| := by
    rw [← abs_of_pos (pow_pos hd0 2), ← abs_mul, abs_of_pos (pow_pos hd0 2), hr, div_pow]
    congr 1
    field_simp
  have hfac : |2 * (r : ℝ) ^ 2 - 1| = 2 * |α - (r : ℝ)| * |(r : ℝ) + α| := by
    rw [mul_assoc, ← abs_mul, ← abs_of_pos (zero_lt_two' ℝ), ← abs_mul, abs_of_pos (zero_lt_two' ℝ),
      ← abs_neg]
    congr 1
    nlinarith
  by_cases hbig : 1 ≤ |α - (r : ℝ)|
  · nlinarith [pow_le_pow_left₀ zero_le_one hd1 2, abs_nonneg (α - (r : ℝ))]
  · rw [not_le] at hbig
    have h3 : |(r : ℝ) + α| ≤ 3 := by
      have : (r : ℝ) + α = -(α - r) + 2 * α := by ring
      rw [this]
      have := abs_add_le (-(α - (r : ℝ))) (2 * α)
      rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * α)] at this
      linarith
    have h4 : 1 ≤ 2 * |α - (r : ℝ)| * |(r : ℝ) + α| * (r.den : ℝ) ^ 2 := by
      rw [← hfac, hkey]
      exact hone
    have h5 : 0 ≤ |α - (r : ℝ)| * (r.den : ℝ) ^ 2 := by positivity
    nlinarith [abs_nonneg ((r : ℝ) + α)]

end Complexity
