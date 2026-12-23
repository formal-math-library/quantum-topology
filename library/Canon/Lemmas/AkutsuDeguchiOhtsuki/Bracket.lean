import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsukiBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The powers `s^k` and the numbers `[k]` of Akutsu, Deguchi and Ohtsuki: first properties

Facts about `AkutsuDeguchiOhtsuki.sPow` and `AkutsuDeguchiOhtsuki.qBracket`: the exponential
laws, the values at `N = 2, 3, 4, 6`, the order of `s`, the agreement with the complex power of
`s`, the formula `[k] = sin(kπ/N)/sin(π/N)`, the expansion of `[n]` for a natural number `n`,
and the identities used for the representation `F(p)`.
-/

namespace AkutsuDeguchiOhtsuki

open Complex

/-! ### The powers of `s` -/

/-- `s^0 = 1`. -/
theorem sPow_zero (N : ℕ) : sPow N 0 = 1 := by
  simp [sPow]

/-- `s^(a+b) = s^a s^b`. -/
theorem sPow_add (N : ℕ) (a b : ℂ) : sPow N (a + b) = sPow N a * sPow N b := by
  simp only [sPow, ← Complex.exp_add]
  congr 1
  ring

/-- `s^(-a) = (s^a)⁻¹`. -/
theorem sPow_neg (N : ℕ) (a : ℂ) : sPow N (-a) = (sPow N a)⁻¹ := by
  simp only [sPow, ← Complex.exp_neg]
  congr 1
  ring

/-- `s^(a-b) = s^a / s^b`. -/
theorem sPow_sub (N : ℕ) (a b : ℂ) : sPow N (a - b) = sPow N a / sPow N b := by
  rw [sub_eq_add_neg, sPow_add, sPow_neg, div_eq_mul_inv]

/-- No power of `s` vanishes. -/
theorem sPow_ne_zero (N : ℕ) (k : ℂ) : sPow N k ≠ 0 :=
  Complex.exp_ne_zero _

/-- `s^(nk) = (s^k)^n` for a natural number `n`. -/
theorem sPow_natCast_mul (N n : ℕ) (k : ℂ) : sPow N (n * k) = sPow N k ^ n := by
  rw [sPow, sPow, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- At a natural number the power with a complex exponent is the power of `s = s^1`. -/
theorem sPow_natCast (N n : ℕ) : sPow N n = sPow N 1 ^ n := by
  simpa using sPow_natCast_mul N n 1

/-- `s^N = -1`. -/
theorem sPow_self {N : ℕ} (hN : N ≠ 0) : sPow N N = -1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [sPow, show (N : ℂ) * Real.pi * Complex.I / N = Real.pi * Complex.I by field_simp]
  exact Complex.exp_pi_mul_I

/-- `s^(k+N) = -s^k`. -/
theorem sPow_add_self {N : ℕ} (hN : N ≠ 0) (k : ℂ) : sPow N (k + N) = -sPow N k := by
  rw [sPow_add, sPow_self hN, mul_neg_one]

/-- `s^(k+2N) = s^k`. -/
theorem sPow_add_two_mul_self {N : ℕ} (hN : N ≠ 0) (k : ℂ) :
    sPow N (k + 2 * N) = sPow N k := by
  rw [two_mul, ← add_assoc, sPow_add_self hN, sPow_add_self hN, neg_neg]

/-- The default at `N = 0`. -/
theorem sPow_zero_left (k : ℂ) : sPow 0 k = 1 := by
  simp [sPow]

/-- `s = exp(π√-1/N)` is a primitive `2N`-th root of unity. -/
theorem isPrimitiveRoot_sPow_one {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (sPow N 1) (2 * N) := by
  have h := Complex.isPrimitiveRoot_exp (2 * N) (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  convert h using 1
  rw [sPow]
  congr 1
  push_cast
  field_simp

/-- The `N` powers `s^{p-i}` with `0 ≤ i < N` are pairwise different. -/
theorem sPow_sub_injective (N : ℕ) (p : ℂ) {i j : Fin N}
    (h : sPow N (p - (i : ℕ)) = sPow N (p - (j : ℕ))) : i = j := by
  have hN : N ≠ 0 := fun h0 => by subst h0; exact i.elim0
  have hij : sPow N 1 ^ (i : ℕ) = sPow N 1 ^ (j : ℕ) := by
    rw [← sPow_natCast, ← sPow_natCast]
    rw [sPow_sub, sPow_sub] at h
    have hp := sPow_ne_zero N p
    have hi := sPow_ne_zero N (i : ℕ)
    have hj := sPow_ne_zero N (j : ℕ)
    field_simp at h
    exact h.symm
  exact Fin.ext ((isPrimitiveRoot_sPow_one hN).pow_inj (by have := i.isLt; omega)
    (by have := j.isLt; omega) hij)

/-- `s^k = cos(kπ/N) + √-1 sin(kπ/N)`. -/
theorem sPow_eq_cos_add_sin (N : ℕ) (k : ℂ) :
    sPow N k = Complex.cos (k * Real.pi / N) + Complex.sin (k * Real.pi / N) * Complex.I := by
  rw [sPow, ← Complex.exp_mul_I]
  congr 1
  ring

/-- At a real exponent `x` the power `s^x` is the point `cos(xπ/N) + √-1 sin(xπ/N)` of the unit
circle. -/
theorem sPow_ofReal (N : ℕ) (x : ℝ) :
    sPow N x = (Real.cos (x * Real.pi / N) : ℂ) + (Real.sin (x * Real.pi / N) : ℂ) * Complex.I := by
  rw [sPow_eq_cos_add_sin]
  push_cast
  rfl

/-- For `N = 2`, `s = √-1`. -/
theorem sPow_two_one : sPow 2 1 = Complex.I := by
  have h := sPow_ofReal 2 1
  rw [show ((1 : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi / 2 by push_cast; ring] at h
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  simpa using h

/-- For `N = 1`, `s = -1`. -/
theorem sPow_one_one : sPow 1 1 = -1 := by
  simpa using sPow_self (N := 1) one_ne_zero

/-- For `N = 3`, `s = 1/2 + (√3/2)√-1`. -/
theorem sPow_three_one : sPow 3 1 = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have h := sPow_ofReal 3 1
  rw [show ((1 : ℝ) * Real.pi / ((3 : ℕ) : ℝ)) = Real.pi / 3 by push_cast; ring] at h
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at h
  simpa using h

/-- For `N = 2`, `s^(1/2) = √2/2 + (√2/2)√-1`: the exponent need not be an integer. -/
theorem sPow_two_half :
    sPow 2 (1 / 2) = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I := by
  have h := sPow_ofReal 2 (1 / 2)
  rw [show ((1 / 2 : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring] at h
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  simpa using h

/-- At the exponent `√-1` the power `s^k` is the real number `exp(-π/N)`: the exponent need not
be real, and then the power need not lie on the unit circle. -/
theorem sPow_I (N : ℕ) : sPow N Complex.I = (Real.exp (-(Real.pi / N)) : ℝ) := by
  rw [sPow, Complex.ofReal_exp]
  congr 1
  have : Complex.I * Real.pi * Complex.I / N = (Complex.I * Complex.I) * (Real.pi / N) := by ring
  rw [this, Complex.I_mul_I]
  push_cast
  ring

/-- For `N ≥ 1` the power `s^k` is the power of the complex number `exp(π√-1/N)` with the
complex exponent `k`, for the principal value of the logarithm. -/
theorem sPow_eq_cpow {N : ℕ} (hN : N ≠ 0) (k : ℂ) :
    sPow N k = Complex.exp (Real.pi * Complex.I / N) ^ k := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hpos : (0 : ℝ) < N := by linarith
  have him : (Real.pi * Complex.I / N : ℂ).im = Real.pi / N := by
    rw [show (Real.pi * Complex.I / N : ℂ) = ((Real.pi / N : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp, sPow]
  · congr 1
    ring
  · rw [him]
    have : 0 < Real.pi / N := div_pos Real.pi_pos hpos
    linarith [Real.pi_pos]
  · rw [him]
    exact div_le_self Real.pi_pos.le hN1

/-! ### The numbers `[k]` -/

/-- `s^k - s^{-k} = 2√-1 sin(kπ/N)`. -/
theorem sPow_sub_sPow_neg (N : ℕ) (k : ℂ) :
    sPow N k - sPow N (-k) = 2 * Complex.I * Complex.sin (k * Real.pi / N) := by
  rw [sPow_eq_cos_add_sin, sPow_eq_cos_add_sin,
    show -k * (Real.pi : ℂ) / N = -(k * Real.pi / N) by ring, Complex.cos_neg, Complex.sin_neg]
  ring

/-- `[k] = sin(kπ/N)/sin(π/N)`; for `N ≤ 1` both sides are `0`. -/
theorem qBracket_eq_sin_div (N : ℕ) (k : ℂ) :
    qBracket N k = Complex.sin (k * Real.pi / N) / Complex.sin (Real.pi / N) := by
  rw [qBracket, sPow_sub_sPow_neg, sPow_sub_sPow_neg, one_mul]
  by_cases h : Complex.sin (Real.pi / N) = 0
  · simp [h]
  · have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [mul_div_mul_left _ _ h2]

/-- For `N ≥ 2` the denominator `s - s^{-1}` is not `0`. -/
theorem sPow_one_sub_sPow_neg_one_ne_zero {N : ℕ} (hN : 2 ≤ N) : sPow N 1 - sPow N (-1) ≠ 0 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  rw [sPow_sub_sPow_neg, one_mul]
  refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  rw [show (Real.pi / N : ℂ) = ((Real.pi / N : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
  have h1 : 0 < Real.pi / N := div_pos Real.pi_pos hpos
  have h2 : Real.pi / N < Real.pi := by
    rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]
  exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

/-- `[0] = 0`. -/
theorem qBracket_zero (N : ℕ) : qBracket N 0 = 0 := by
  simp [qBracket]

/-- `[1] = 1` for `N ≥ 2`. -/
theorem qBracket_one {N : ℕ} (hN : 2 ≤ N) : qBracket N 1 = 1 :=
  div_self (sPow_one_sub_sPow_neg_one_ne_zero hN)

/-- `[-k] = -[k]`. -/
theorem qBracket_neg (N : ℕ) (k : ℂ) : qBracket N (-k) = -qBracket N k := by
  rw [qBracket, qBracket, neg_neg, ← neg_div, neg_sub]

/-- `[N] = 0`. -/
theorem qBracket_self (N : ℕ) : qBracket N N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [qBracket, sPow]
  · rw [qBracket, sPow_neg, sPow_self hN.ne']
    norm_num

/-- `[k + N] = -[k]`. -/
theorem qBracket_add_self {N : ℕ} (hN : N ≠ 0) (k : ℂ) : qBracket N (k + N) = -qBracket N k := by
  rw [qBracket, qBracket, neg_add, sPow_add, sPow_add, sPow_neg N N, sPow_self hN, ← neg_div]
  congr 1
  norm_num
  ring

/-- `[N - k] = [k]`. -/
theorem qBracket_self_sub {N : ℕ} (hN : N ≠ 0) (k : ℂ) : qBracket N (N - k) = qBracket N k := by
  rw [show (N : ℂ) - k = -k + N by ring, qBracket_add_self hN, qBracket_neg, neg_neg]

/-- `[2] = s + s^{-1}` for `N ≥ 2`. -/
theorem qBracket_two {N : ℕ} (hN : 2 ≤ N) : qBracket N 2 = sPow N 1 + sPow N (-1) := by
  have hD := sPow_one_sub_sPow_neg_one_ne_zero hN
  rw [qBracket, div_eq_iff hD, show (2 : ℂ) = 1 + 1 by norm_num,
    show (-(1 + 1) : ℂ) = -1 + -1 by ring, sPow_add, sPow_add]
  have h : sPow N 1 * sPow N (-1) = 1 := by
    rw [← sPow_add, add_neg_cancel, sPow_zero]
  linear_combination h - h

/-- The identity `[a][b+1] - [a+1][b] = [a-b]`, for `N ≥ 2`. -/
theorem qBracket_mul_sub_mul {N : ℕ} (hN : 2 ≤ N) (a b : ℂ) :
    qBracket N a * qBracket N (b + 1) - qBracket N (a + 1) * qBracket N b = qBracket N (a - b) := by
  have hD := sPow_one_sub_sPow_neg_one_ne_zero hN
  have ha := sPow_ne_zero N a
  have hb := sPow_ne_zero N b
  have h1 := sPow_ne_zero N 1
  simp only [qBracket, sub_eq_add_neg a b, neg_add, sPow_add, sPow_neg] at hD ⊢
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_div_iff (mul_ne_zero hD hD) hD]
  field_simp
  ring

/-- The recursion `[k+1] = [2][k] - [k-1]`, for `N ≥ 2`. -/
theorem qBracket_add_one {N : ℕ} (hN : 2 ≤ N) (k : ℂ) :
    qBracket N (k + 1) = qBracket N 2 * qBracket N k - qBracket N (k - 1) := by
  have h := qBracket_mul_sub_mul hN 1 k
  rw [qBracket_one hN, one_mul, show (1 : ℂ) + 1 = 2 by norm_num] at h
  have h3 : qBracket N (1 - k) = -qBracket N (k - 1) := by
    rw [← qBracket_neg]
    congr 1
    ring
  rw [h3] at h
  linear_combination h

/-- For a natural number `n` and `N ≥ 2`, `[n] = s^{n-1} + s^{n-3} + ⋯ + s^{1-n}`. -/
theorem qBracket_natCast {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    qBracket N n = ∑ j ∈ Finset.range n, sPow N ((n : ℂ) - 1 - 2 * j) := by
  have hD := sPow_one_sub_sPow_neg_one_ne_zero hN
  rw [qBracket, div_eq_iff hD, Finset.sum_mul]
  have key : ∀ j : ℕ, sPow N ((n : ℂ) - 1 - 2 * j) * (sPow N 1 - sPow N (-1)) =
      sPow N ((n : ℂ) - 2 * j) - sPow N ((n : ℂ) - 2 * (j + 1 : ℕ)) := by
    intro j
    rw [mul_sub, ← sPow_add, ← sPow_add]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun j _ => key j,
    Finset.sum_range_sub' (fun j : ℕ => sPow N ((n : ℂ) - 2 * j)) n]
  congr 2 <;> push_cast <;> ring

/-- At a real number `x` the number `[x]` is the real number `sin(xπ/N)/sin(π/N)`. -/
theorem qBracket_ofReal (N : ℕ) (x : ℝ) :
    qBracket N x = ((Real.sin (x * Real.pi / N) / Real.sin (Real.pi / N) : ℝ) : ℂ) := by
  rw [qBracket_eq_sin_div]
  push_cast
  rfl

/-- For `N ≥ 2` and a real number `0 < x < N` the real number `sin(xπ/N)/sin(π/N)`, which is
`[x]`, is positive. -/
theorem sin_div_sin_pos {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (h0 : 0 < x) (hx : x < N) :
    0 < Real.sin (x * Real.pi / N) / Real.sin (Real.pi / N) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  · rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ hpos]
    nlinarith [Real.pi_pos]

/-- For `N = 2`, `[2] = 0`. -/
theorem qBracket_two_two : qBracket 2 2 = 0 := by
  simpa using qBracket_self 2

/-- For `N = 3`, `[2] = 1`. -/
theorem qBracket_three_two : qBracket 3 2 = 1 := by
  have h := qBracket_self_sub (N := 3) (by norm_num) 1
  rw [qBracket_one (by norm_num)] at h
  rw [← h]
  congr 1
  norm_num

/-- For `N = 4`, `[2] = √2`. -/
theorem qBracket_four_two : qBracket 4 2 = (Real.sqrt 2 : ℝ) := by
  have h := qBracket_ofReal 4 2
  rw [show ((2 : ℝ) * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 by push_cast; ring,
    show (Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring,
    Real.sin_pi_div_two, Real.sin_pi_div_four] at h
  rw [show (1 : ℝ) / (Real.sqrt 2 / 2) = Real.sqrt 2 by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith] at h
  simpa using h

/-- For `N = 6`, `[3] = 2`. -/
theorem qBracket_six_three : qBracket 6 3 = 2 := by
  have h := qBracket_ofReal 6 3
  rw [show ((3 : ℝ) * Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 2 by push_cast; ring,
    show (Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 6 by push_cast; ring,
    Real.sin_pi_div_two, Real.sin_pi_div_six, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
  simpa using h

/-- For `N = 2`, `[1/2] = √2/2`: the argument need not be an integer. -/
theorem qBracket_two_half : qBracket 2 (1 / 2) = (Real.sqrt 2 / 2 : ℝ) := by
  have h := qBracket_ofReal 2 (1 / 2)
  rw [show ((1 / 2 : ℝ) * Real.pi / ((2 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring,
    show (Real.pi / ((2 : ℕ) : ℝ)) = Real.pi / 2 by push_cast; ring,
    Real.sin_pi_div_two, Real.sin_pi_div_four, div_one] at h
  simpa using h

/-- The default at `N = 1`, where `s = -1` and the denominator vanishes. -/
theorem qBracket_one_left (k : ℂ) : qBracket 1 k = 0 := by
  have h : sPow 1 1 - sPow 1 (-1) = 0 := by
    rw [sPow_neg, sPow_one_one]
    norm_num
  rw [qBracket, h, div_zero]

/-- The default at `N = 0`. -/
theorem qBracket_zero_left (k : ℂ) : qBracket 0 k = 0 := by
  simp [qBracket, sPow]

end AkutsuDeguchiOhtsuki
