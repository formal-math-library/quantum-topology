/-
Algebra of the powers `q ^ x` of `q = e^{iπ/r}` and of the symbols `{x}`.
-/
import Canon.CGP.Scalars
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Rules for the powers `q ^ x` and the symbols `{x}`

The exponential rules for `CGP.qPow`, in the form used by the computations with the R-matrix of
the unrolled quantum group: `q ^ (x + y) = q ^ x q ^ y`, `q ^ (-x) = (q ^ x)⁻¹`, integral
powers, and the geometric sums `1 + q ^ (±2) + ⋯ + q ^ (±2 m)`.
-/

namespace CGP

namespace QPow

/-- `q ^ (x + y) = q ^ x * q ^ y`. -/
theorem add (r : ℕ) (x y : ℂ) : qPow r (x + y) = qPow r x * qPow r y := by
  unfold qPow
  rw [← Complex.exp_add]
  congr 1
  ring

/-- `q ^ 0 = 1`. -/
theorem zero (r : ℕ) : qPow r 0 = 1 := by
  simp [qPow]

/-- `q ^ x ≠ 0`. -/
theorem ne_zero (r : ℕ) (x : ℂ) : qPow r x ≠ 0 :=
  Complex.exp_ne_zero _

/-- `q ^ (-x) = (q ^ x)⁻¹`. -/
theorem neg (r : ℕ) (x : ℂ) : qPow r (-x) = (qPow r x)⁻¹ := by
  unfold qPow
  rw [← Complex.exp_neg]
  congr 1
  ring

/-- `q ^ x * q ^ (-x) = 1`. -/
theorem mul_neg (r : ℕ) (x : ℂ) : qPow r x * qPow r (-x) = 1 := by
  rw [← add, add_neg_cancel, zero]

/-- `q ^ (n x) = (q ^ x) ^ n` for a natural number `n`. -/
theorem natCast_mul (r n : ℕ) (x : ℂ) : qPow r (n * x) = qPow r x ^ n := by
  unfold qPow
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- `q ^ n = (q ^ 1) ^ n` for a natural number `n`. -/
theorem natCast (r n : ℕ) : qPow r n = qPow r 1 ^ n := by
  rw [← natCast_mul, mul_one]

/-- Two powers of `q` agree when the exponents do. -/
theorem congr (r : ℕ) {x y : ℂ} (h : x = y) : qPow r x = qPow r y := by
  rw [h]

/-- The geometric sum `1 + q ^ 2 + ⋯ + q ^ (2 m)`, multiplied by `{1}`, is `q ^ m {m + 1}`. -/
theorem geom_sum_two (r m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), qPow r 2 ^ i) * qBrace r 1 = qPow r m * qBrace r (m + 1) := by
  have h := geom_sum_mul (qPow r 2) (m + 1)
  have e1 : qPow r 2 - 1 = qPow r 1 * qBrace r 1 := by
    unfold qBrace
    rw [mul_sub, ← add, ← add]
    norm_num
    rw [zero]
  have e2 : qPow r 2 ^ (m + 1) - 1 = qPow r (m + 1) * qBrace r (m + 1) := by
    unfold qBrace
    rw [mul_sub, ← add, ← add, ← natCast_mul]
    rw [add_neg_cancel, zero]
    congr 2
    push_cast
    ring
  rw [e1, e2] at h
  have h1 : qPow r 1 ≠ 0 := ne_zero r 1
  have e3 : qPow r ((m : ℂ) + 1) = qPow r 1 * qPow r m := by
    rw [← add, add_comm]
  rw [e3] at h
  have : qPow r 1 * ((∑ i ∈ Finset.range (m + 1), qPow r 2 ^ i) * qBrace r 1) =
      qPow r 1 * (qPow r m * qBrace r (m + 1)) := by
    linear_combination h
  exact mul_left_cancel₀ h1 this

/-- The geometric sum `1 + q ^ (-2) + ⋯ + q ^ (-2 m)`, multiplied by `{1}`, is
`q ^ (-m) {m + 1}`. -/
theorem geom_sum_neg_two (r m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), qPow r (-2) ^ i) * qBrace r 1 =
      qPow r (-m) * qBrace r (m + 1) := by
  have h := geom_sum_mul (qPow r (-2)) (m + 1)
  have e1 : qPow r (-2) - 1 = -(qPow r (-1) * qBrace r 1) := by
    unfold qBrace
    rw [mul_sub, ← add, ← add]
    norm_num
    rw [zero]
  have e2 : qPow r (-2) ^ (m + 1) - 1 = -(qPow r (-(m + 1)) * qBrace r (m + 1)) := by
    unfold qBrace
    rw [mul_sub, ← add, ← add, ← natCast_mul]
    rw [neg_add_cancel, zero]
    rw [neg_sub]
    congr 2
    push_cast
    ring
  rw [e1, e2] at h
  have h1 : qPow r (-1) ≠ 0 := ne_zero r (-1)
  have e3 : qPow r (-((m : ℂ) + 1)) = qPow r (-1) * qPow r (-m) := by
    rw [← add]
    congr 1
    ring
  rw [e3] at h
  have : qPow r (-1) * ((∑ i ∈ Finset.range (m + 1), qPow r (-2) ^ i) * qBrace r 1) =
      qPow r (-1) * (qPow r (-m) * qBrace r (m + 1)) := by
    linear_combination -h
  exact mul_left_cancel₀ h1 this

end QPow

namespace QBrace

/-- `{x} = 0` exactly when `x` is an integer multiple of `r`. -/
theorem eq_zero_iff {r : ℕ} (hr : r ≠ 0) (x : ℂ) : qBrace r x = 0 ↔ ∃ n : ℤ, x = n * r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 : qBrace r x = 0 ↔ qPow r (2 * x) = 1 := by
    unfold qBrace
    have e : qPow r (2 * x) = qPow r x * qPow r x := by rw [← QPow.add, two_mul]
    rw [e, sub_eq_zero, QPow.neg]
    constructor
    · intro h
      nth_rewrite 2 [h]
      exact mul_inv_cancel₀ (QPow.ne_zero r x)
    · intro h
      exact eq_inv_of_mul_eq_one_left h
  rw [h1]
  unfold qPow
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn
    rw [hn]
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

/-- `{j} ≠ 0` for a natural number `0 < j < r`. -/
theorem natCast_ne_zero {r j : ℕ} (hj : 0 < j) (hjr : j < r) : qBrace r j ≠ 0 := by
  have hr0 : r ≠ 0 := by omega
  rw [Ne, eq_zero_iff hr0]
  rintro ⟨n, hn⟩
  have h : ((j : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by push_cast; exact hn
  have h' : (j : ℤ) = n * r := by exact_mod_cast h
  have hdvd : (r : ℤ) ∣ j := ⟨n, by rw [h']; ring⟩
  have := Int.le_of_dvd (by exact_mod_cast hj) hdvd
  omega

/-- `{1} ≠ 0` for `r ≥ 2`. -/
theorem one_ne_zero {r : ℕ} (hr : 1 < r) : qBrace r 1 ≠ 0 := by
  have := natCast_ne_zero (r := r) (j := 1) one_pos hr
  simpa using this

end QBrace

namespace QBraceFactorial

/-- `{0}! = 1`. -/
theorem zero (r : ℕ) : qBraceFactorial r 0 = 1 := by
  simp [qBraceFactorial]

/-- `{n + 1}! = {n}! {n + 1}`. -/
theorem succ (r n : ℕ) :
    qBraceFactorial r (n + 1) = qBraceFactorial r n * qBrace r ((n : ℂ) + 1) := by
  unfold qBraceFactorial
  rw [Finset.prod_Icc_succ_top (by omega)]
  push_cast
  rfl

/-- `{n}! ≠ 0` for `n < r`. -/
theorem ne_zero {r n : ℕ} (hn : n < r) : qBraceFactorial r n ≠ 0 := by
  unfold qBraceFactorial
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact QBrace.natCast_ne_zero (by omega) (by omega)

end QBraceFactorial

end CGP
