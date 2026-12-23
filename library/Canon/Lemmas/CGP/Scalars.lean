/-
Algebra of the powers `q ^ x` and of the symbols `{x}` at `q = e^{iπ/r}`.
-/
import Canon.CGP.Scalars

/-!
# Rules for `q ^ x = e^{iπx/r}` and `{x} = q ^ x - q ^ (-x)`

The exponential law for `CGP.qPow`, its values at the natural numbers and at `r`, the
antiperiodicity `q ^ (x + r) = - q ^ x`, and the identity
`{i + 1}{x - i} - {i}{x + 1 - i} = {1}{x - 2i}` behind the action of `E` on highest weight
modules of quantum `sl(2)`.
-/

namespace CGP

variable (r : ℕ) (x y : ℂ)

/-- `q ^ x` written with the exponential function. -/
theorem qPow_eq_exp : qPow r x = Complex.exp (Real.pi * Complex.I * x / r) := rfl

/-- `q ^ 0 = 1`. -/
theorem qPow_zero_eq_one : qPow r 0 = 1 := by
  simp [qPow]

/-- `q ^ 1` is `e^{iπ/r}`. -/
theorem qPow_one_eq_exp : qPow r 1 = Complex.exp (Real.pi * Complex.I / r) := by
  rw [qPow, mul_one]

/-- The exponential law `q ^ x * q ^ y = q ^ (x + y)`. -/
theorem qPow_mul_qPow : qPow r x * qPow r y = qPow r (x + y) := by
  unfold qPow
  rw [← Complex.exp_add]
  congr 1
  ring

/-- `q ^ x * q ^ (-x) = 1`. -/
theorem qPow_mul_qPow_neg : qPow r x * qPow r (-x) = 1 := by
  rw [qPow_mul_qPow, add_neg_cancel, qPow_zero_eq_one]

/-- `q ^ (-x) * q ^ x = 1`. -/
theorem qPow_neg_mul_qPow : qPow r (-x) * qPow r x = 1 := by
  rw [mul_comm, qPow_mul_qPow_neg]

/-- `q ^ (-x)` is the inverse of `q ^ x`. -/
theorem qPow_neg_eq_inv : qPow r (-x) = (qPow r x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (qPow_neg_mul_qPow r x)

/-- At a natural number `n` the power `q ^ n` is the `n`-th power of `q = q ^ 1`. -/
theorem qPow_natCast_eq_pow (n : ℕ) : qPow r n = qPow r 1 ^ n := by
  induction n with
  | zero => simp [qPow]
  | succ n ih => rw [Nat.cast_succ, ← qPow_mul_qPow, ih, pow_succ]

/-- At an integer `n` the power `q ^ n` is the `n`-th power of `q = q ^ 1`. -/
theorem qPow_intCast_eq_zpow (n : ℤ) : qPow r n = qPow r 1 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, zpow_natCast, qPow_natCast_eq_pow]
  · rw [Int.cast_neg, Int.cast_natCast, qPow_neg_eq_inv, zpow_neg, zpow_natCast,
      qPow_natCast_eq_pow]

variable {r}

/-- `q ^ r = -1` for `r ≥ 1`. -/
theorem qPow_cast_self (hr : r ≠ 0) : qPow r r = -1 := by
  unfold qPow
  have h : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [mul_div_assoc, div_self h, mul_one, Complex.exp_pi_mul_I]

/-- `q ^ (x + r) = - q ^ x` for `r ≥ 1`. -/
theorem qPow_add_cast_self (hr : r ≠ 0) : qPow r (x + r) = -qPow r x := by
  rw [← qPow_mul_qPow, qPow_cast_self hr, mul_neg_one]

/-- `{x + r} = - {x}` for `r ≥ 1`. -/
theorem qBrace_add_cast_self (hr : r ≠ 0) : qBrace r (x + r) = -qBrace r x := by
  unfold qBrace
  have h : qPow r (-(x + r)) = -qPow r (-x) := by
    have h1 := qPow_add_cast_self (-(x + r)) hr
    rw [show -(x + (r : ℂ)) + r = -x by ring] at h1
    rw [h1, neg_neg]
  rw [h, qPow_add_cast_self x hr]
  ring

/-- `{r} = 0` for `r ≥ 1`. -/
theorem qBrace_cast_self (hr : r ≠ 0) : qBrace r r = 0 := by
  have h := qBrace_add_cast_self 0 hr
  rw [zero_add] at h
  rw [h]
  simp [qBrace]

/-- `{k r} = 0` for every integer `k` and `r ≥ 1`. -/
theorem qBrace_intCast_mul_cast_self (hr : r ≠ 0) (k : ℤ) : qBrace r (k * r) = 0 := by
  have hq : ∀ z : ℂ, qPow r (z * r) = Complex.exp (Real.pi * Complex.I * z) := fun z => by
    unfold qPow
    have h : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    congr 1
    field_simp
  have hk : ∀ k : ℤ, Complex.exp (Real.pi * Complex.I * k) = (-1) ^ k := fun k => by
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  unfold qBrace
  rw [← neg_mul, hq, hq, ← Int.cast_neg, hk, hk, zpow_neg, sub_eq_zero]
  rcases Int.even_or_odd k with he | ho
  · rw [he.neg_one_zpow, inv_one]
  · rw [ho.neg_one_zpow, inv_neg_one]

variable (r)

/-- `{i + 1}{x - i} - {i}{x + 1 - i} = {1}{x - 2i}`. -/
theorem qBrace_succ_mul_sub (i : ℂ) :
    qBrace r (i + 1) * qBrace r (x - i) - qBrace r i * qBrace r (x + 1 - i) =
      qBrace r 1 * qBrace r (x - 2 * i) := by
  unfold qBrace
  simp only [sub_mul, mul_sub, qPow_mul_qPow]
  ring_nf

end CGP
