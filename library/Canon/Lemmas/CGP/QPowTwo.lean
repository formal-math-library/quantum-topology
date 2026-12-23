/-
The powers of `q` at `r = 2`, where `q = i`.
-/
import Canon.Lemmas.CGP.QPow
import Canon.Lemmas.CGP.Scalars

/-!
# Powers of `q = i`

At `r = 2` the number `q = e^{iπ/r}` is `i`: the values `q ^ 1 = i`, `q ^ 2 = -1` and
`q ^ (-1) = -i` of `CGP.qPow 2`.
-/

namespace CGP

/-- `q = i` at `r = 2`. -/
theorem qPow_two_one_eq_I : qPow 2 1 = Complex.I := by
  have h : (Real.pi : ℂ) * Complex.I * 1 / ((2 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [qPow_eq_exp, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `q ^ 2 = -1` at `r = 2`. -/
theorem qPow_two_two_eq_neg_one : qPow 2 2 = -1 := by
  have h := qPow_cast_self (r := 2) two_ne_zero
  rwa [Nat.cast_ofNat] at h

/-- `q ^ (-1) = -i` at `r = 2`. -/
theorem qPow_two_neg_one_eq_neg_I : qPow 2 (-1) = -Complex.I := by
  rw [QPow.neg, qPow_two_one_eq_I, Complex.inv_I]

end CGP
