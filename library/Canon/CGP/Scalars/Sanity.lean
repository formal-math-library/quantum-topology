/-
Tests for the powers of `q = e^{iπ/r}` and the symbols `{x}`.
-/
import Canon.CGP.Scalars
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace CGP

open Complex

/-- `q ^ 0 = 1`. -/
theorem qPow_zero (r : ℕ) : qPow r 0 = 1 := by
  simp [qPow]

/-- `q ^ (x + y) = q ^ x * q ^ y`. -/
theorem qPow_add (r : ℕ) (x y : ℂ) : qPow r (x + y) = qPow r x * qPow r y := by
  unfold qPow
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The powers of `q` are those used for the weight modules of the unrolled quantum group. -/
theorem qPow_eq_quantumSl2_qPow (r : ℕ) (x : ℂ) : qPow r x = QuantumSl2.qPow r x :=
  rfl

/-- For `r = 0`, outside the range of the sources, every power of `q` is `1`. -/
theorem qPow_zero_left (x : ℂ) : qPow 0 x = 1 := by
  simp [qPow]

/-- Powers of `q` never vanish. -/
theorem qPow_ne_zero (r : ℕ) (x : ℂ) : qPow r x ≠ 0 :=
  Complex.exp_ne_zero _

/-- `q ^ (-x)` is the inverse of `q ^ x`. -/
theorem qPow_neg (r : ℕ) (x : ℂ) : qPow r (-x) = (qPow r x)⁻¹ := by
  unfold qPow
  rw [← Complex.exp_neg]
  congr 1
  ring

/-- `q ^ r = -1`: the number `q` is a `2r`-th root of unity with `q ^ r = -1`. -/
theorem qPow_self {r : ℕ} (hr : r ≠ 0) : qPow r r = -1 := by
  unfold qPow
  have h : (Real.pi : ℂ) * I * (r : ℂ) / (r : ℂ) = Real.pi * I := by
    field_simp
  rw [h, Complex.exp_pi_mul_I]

/-- `q ^ (2r) = 1`. -/
theorem qPow_two_mul_self {r : ℕ} (hr : r ≠ 0) : qPow r (2 * r) = 1 := by
  have h : (2 : ℂ) * r = r + r := by ring
  rw [h, qPow_add, qPow_self hr]
  norm_num

/-- The power is Mathlib's principal power of `q = q ^ 1`. -/
theorem qPow_eq_cpow {r : ℕ} (hr : r ≠ 0) (x : ℂ) : qPow r x = qPow r 1 ^ x := by
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hr)
  have him : (Real.pi * I * 1 / r : ℂ).im = Real.pi / r := by
    rw [mul_one, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
    simp
  have hpos : 0 < Real.pi / r := div_pos Real.pi_pos (zero_lt_one.trans_le hr1)
  rw [qPow, qPow, cpow_def_of_ne_zero (exp_ne_zero _),
    log_exp (by rw [him]; linarith [Real.pi_pos])
      (by rw [him]; exact div_le_self Real.pi_pos.le hr1)]
  congr 1
  ring

/-- Integer powers of `q` are powers of `q = q ^ 1` in the usual sense. -/
theorem qPow_intCast (r : ℕ) (n : ℤ) : qPow r n = qPow r 1 ^ n := by
  unfold qPow
  rw [← Complex.exp_int_mul]
  congr 1
  ring

/-- Natural powers of `q` are powers of `q = q ^ 1` in the usual sense. -/
theorem qPow_natCast (r n : ℕ) : qPow r n = qPow r 1 ^ n := by
  have := qPow_intCast r n
  simpa using this

/-- For `r = 2` the number `q` is the imaginary unit. -/
theorem qPow_two_one : qPow 2 1 = I := by
  unfold qPow
  have h : (Real.pi : ℂ) * I * 1 / ((2 : ℕ) : ℂ) = Real.pi / 2 * I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp

/-- `q = e^{iπ/r}` is a primitive `2r`-th root of unity. -/
theorem qPow_one_isPrimitiveRoot {r : ℕ} (hr : r ≠ 0) : IsPrimitiveRoot (qPow r 1) (2 * r) := by
  have h := Complex.isPrimitiveRoot_exp (2 * r) (by omega)
  have e : qPow r 1 = Complex.exp (2 * Real.pi * I / ((2 * r : ℕ) : ℂ)) := by
    unfold qPow
    congr 1
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    push_cast
    field_simp
  rw [e]
  exact h

/-- `q ^ x = 1` exactly when `x` is an integer multiple of `2r`. -/
theorem qPow_eq_one_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    qPow r x = 1 ↔ ∃ n : ℤ, x = n * (2 * r) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold qPow
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have : (Real.pi : ℂ) * I * x = Real.pi * I * (n * (2 * r)) := by
      rw [hn]; ring
    exact mul_left_cancel₀ (mul_ne_zero hpi hI) this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

/-- Complex conjugation sends `q ^ x` to `q ^ (-x̄)`; in particular `q ^ x` and `q ^ (-x)` are
conjugate for real `x`. -/
theorem conj_qPow (r : ℕ) (x : ℂ) :
    (starRingEnd ℂ) (qPow r x) = qPow r (-(starRingEnd ℂ) x) := by
  unfold qPow
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- `{x} = 2i sin(πx/r)`. -/
theorem qBrace_eq_sin (r : ℕ) (x : ℂ) : qBrace r x = 2 * I * Complex.sin (Real.pi * x / r) := by
  unfold qBrace qPow
  rw [Complex.sin]
  have h1 : -(Real.pi * x / r : ℂ) * I = Real.pi * I * (-x) / r := by ring
  have h2 : (Real.pi * x / r : ℂ) * I = Real.pi * I * x / r := by ring
  rw [h1, h2]
  linear_combination (Complex.exp (Real.pi * I * x / r) - Complex.exp (Real.pi * I * (-x) / r)) *
    Complex.I_mul_I

/-- The symbols `{x}` are those used for the weight modules of the unrolled quantum group. -/
theorem qBrace_eq_quantumSl2_qBracket (r : ℕ) (x : ℂ) : qBrace r x = QuantumSl2.qBracket r x :=
  rfl

/-- `{-x} = -{x}`. -/
theorem qBrace_neg (r : ℕ) (x : ℂ) : qBrace r (-x) = -qBrace r x := by
  unfold qBrace
  rw [neg_neg]
  ring

/-- `{0} = 0`. -/
theorem qBrace_zero (r : ℕ) : qBrace r 0 = 0 := by
  simp [qBrace]

/-- For `r = 0`, outside the range of the sources, every symbol `{x}` is `0`. -/
theorem qBrace_zero_left (x : ℂ) : qBrace 0 x = 0 := by
  simp [qBrace, qPow]

/-- `{x} = 0` exactly when `x` is an integer multiple of `r`. -/
theorem qBrace_eq_zero_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) :
    qBrace r x = 0 ↔ ∃ n : ℤ, x = n * r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [qBrace_eq_sin]
  have h2 : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_eq_zero, or_iff_right h2, Complex.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    field_simp at hk
    have : (Real.pi : ℂ) * x = Real.pi * (k * r) := by rw [hk]; ring
    exact mul_left_cancel₀ hpi this
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp

/-- `{x + r} = -{x}`. -/
theorem qBrace_add_self {r : ℕ} (hr : r ≠ 0) (x : ℂ) : qBrace r (x + r) = -qBrace r x := by
  unfold qBrace
  have h : -(x + (r : ℂ)) = -x + -(r : ℂ) := by ring
  rw [h, qPow_add, qPow_add, qPow_neg r (r : ℂ), qPow_self hr]
  have : ((-1 : ℂ))⁻¹ = -1 := by norm_num
  rw [this]
  ring

/-- `{r} = 0`. -/
theorem qBrace_self {r : ℕ} (hr : r ≠ 0) : qBrace r r = 0 :=
  (qBrace_eq_zero_iff hr _).mpr ⟨1, by simp⟩

/-- For `r = 2` one has `{1} = q - q⁻¹ = 2i`. -/
theorem qBrace_two_one : qBrace 2 1 = 2 * I := by
  unfold qBrace
  rw [qPow_neg, qPow_two_one, Complex.inv_I]
  ring

/-- `{1} = q - q⁻¹` does not vanish for `r ≥ 2`. -/
theorem qBrace_one_ne_zero {r : ℕ} (hr : 2 ≤ r) : qBrace r 1 ≠ 0 := by
  have hr0 : r ≠ 0 := by omega
  rw [Ne, qBrace_eq_zero_iff hr0]
  rintro ⟨n, hn⟩
  have h : ((1 : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by push_cast; exact hn
  have h' : (1 : ℤ) = n * r := by exact_mod_cast h
  have hdvd : (r : ℤ) ∣ 1 := ⟨n, by rw [h']; ring⟩
  have := Int.le_of_dvd one_pos hdvd
  omega

/-- `{j} ≠ 0` for `0 < j < r`: the factors of `{n}!` do not vanish for `n < r`. -/
theorem qBrace_natCast_ne_zero {r j : ℕ} (hj : 0 < j) (hjr : j < r) : qBrace r j ≠ 0 := by
  have hr0 : r ≠ 0 := by omega
  rw [Ne, qBrace_eq_zero_iff hr0]
  rintro ⟨n, hn⟩
  have h : ((j : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by push_cast; exact hn
  have h' : (j : ℤ) = n * r := by exact_mod_cast h
  have hdvd : (r : ℤ) ∣ j := ⟨n, by rw [h']; ring⟩
  have := Int.le_of_dvd (by exact_mod_cast hj) hdvd
  omega

/-- `{0}! = 1`. -/
theorem qBraceFactorial_zero (r : ℕ) : qBraceFactorial r 0 = 1 := by
  simp [qBraceFactorial]

/-- `{n+1}! = {n}! {n+1}`. -/
theorem qBraceFactorial_succ (r n : ℕ) :
    qBraceFactorial r (n + 1) = qBraceFactorial r n * qBrace r (n + 1 : ℕ) := by
  unfold qBraceFactorial
  rw [Finset.prod_Icc_succ_top (by omega)]

/-- `{n}! ≠ 0` for `n < r`. -/
theorem qBraceFactorial_ne_zero {r n : ℕ} (hn : n < r) : qBraceFactorial r n ≠ 0 := by
  unfold qBraceFactorial
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact qBrace_natCast_ne_zero (by omega) (by omega)

/-- `{r}! = 0`: the factorials vanish from `n = r` on, which is why the sums over `n` stop at
`r - 1`. -/
theorem qBraceFactorial_self {r : ℕ} (hr : r ≠ 0) : qBraceFactorial r r = 0 := by
  unfold qBraceFactorial
  rw [Finset.prod_eq_zero_iff]
  exact ⟨r, Finset.mem_Icc.mpr ⟨by omega, le_refl r⟩, qBrace_self hr⟩

end CGP
