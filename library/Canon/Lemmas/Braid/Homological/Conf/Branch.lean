import Canon.Lemmas.Braid.Homological.Rel.Sections

/-!
# The two vertical branches of the logarithm

`Braid.LKCover.lowerLog` is the branch of the logarithm of the plane cut along the upward
imaginary half axis; `Braid.LKCover.upperLog` is the branch of the plane cut along the downward
one.  Both are real on the positive real numbers.  They differ by `2 π i` on the left half plane
and on the downward half axis and agree elsewhere, and each is a half turn away from the other at
the opposite point.  These are the only monodromies that occur in the covers of configuration
spaces when the moving curves are vertical or nearly vertical.

## Main statements

* `Braid.LKCover.upperLog_eq_lowerLog`, `Braid.LKCover.upperLog_eq_lowerLog_add`: the difference
  of the two branches.
* `Braid.LKCover.upperLog_neg`: the value of one branch at the opposite point.
-/

open Complex

namespace Braid

namespace LKCover

/-- The branch of the logarithm on the plane cut along the closed negative imaginary axis whose
imaginary part lies in `(-π / 2, 3 π / 2)`. -/
noncomputable def upperLog (w : ℂ) : ℂ :=
  Complex.log (-I * w) + (Real.pi / 2 : ℝ) * I

/-- The value of `upperLog` at the opposite point is `lowerLog` plus a half turn. -/
theorem upperLog_neg (w : ℂ) : upperLog (-w) = lowerLog w + Real.pi * I := by
  rw [upperLog, lowerLog, neg_mul_neg]
  push_cast
  ring

/-- The branch `upperLog` is a logarithm. -/
theorem exp_upperLog {w : ℂ} (hw : w ≠ 0) : exp (upperLog w) = w := by
  rw [← neg_neg w, upperLog_neg, exp_add, exp_lowerLog (neg_ne_zero.2 hw), exp_pi_mul_I]
  ring

/-- The branch `upperLog` is continuous away from the closed negative imaginary axis. -/
theorem continuousAt_upperLog {w : ℂ} (hw : ¬(w.re = 0 ∧ w.im ≤ 0)) :
    ContinuousAt upperLog w := by
  have h1 : -I * w ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    simp only [neg_mul, neg_re, neg_im, I_mul_re, I_mul_im, neg_neg]
    by_cases h : w.re = 0
    · exact Or.inl (lt_of_not_ge fun h' => hw ⟨h, h'⟩)
    · exact Or.inr (neg_ne_zero.2 h)
  exact ((continuousAt_const.mul continuousAt_id).clog h1).add continuousAt_const

/-- The argument of `i w` is the argument of `-i w` moved by a half turn. -/
theorem log_I_mul_eq (w : ℂ) :
    Complex.log (I * w) = Complex.log (-I * w) +
      ((arg (I * w) - arg (-I * w) : ℝ) : ℂ) * I := by
  refine Complex.ext ?_ ?_
  · simp [Complex.log_re]
  · simp [Complex.log_im]

/-- The two branches agree on the right half plane and on the positive imaginary axis. -/
theorem upperLog_eq_lowerLog {w : ℂ} (h : 0 < w.re ∨ (w.re = 0 ∧ 0 < w.im)) :
    upperLog w = lowerLog w := by
  have harg : arg (I * w) - arg (-I * w) = Real.pi := by
    rcases h with h | ⟨h, h'⟩
    · have := arg_neg_eq_arg_sub_pi_of_im_pos (x := I * w) (by simpa using h)
      rw [neg_mul, this]
      ring
    · have e : I * w = ((-w.im : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
      rw [neg_mul, e, arg_ofReal_of_neg (by linarith), ← ofReal_neg,
        arg_ofReal_of_nonneg (by linarith), sub_zero]
  rw [upperLog, lowerLog, log_I_mul_eq w, harg]
  push_cast
  ring

/-- On the left half plane and on the negative imaginary axis `upperLog` exceeds `lowerLog` by a
full turn. -/
theorem upperLog_eq_lowerLog_add {w : ℂ} (h : w.re < 0 ∨ (w.re = 0 ∧ w.im < 0)) :
    upperLog w = lowerLog w + 2 * Real.pi * I := by
  have harg : arg (I * w) - arg (-I * w) = -Real.pi := by
    rcases h with h | ⟨h, h'⟩
    · have := arg_neg_eq_arg_add_pi_of_im_neg (x := I * w) (by simpa using h)
      rw [neg_mul, this]
      ring
    · have e : I * w = ((-w.im : ℝ) : ℂ) := by apply Complex.ext <;> simp [h]
      rw [neg_mul, e, arg_ofReal_of_nonneg (by linarith), ← ofReal_neg,
        arg_ofReal_of_neg (by linarith), zero_sub]
  rw [upperLog, lowerLog, log_I_mul_eq w, harg]
  push_cast
  ring

/-- On the right half plane `lowerLog` at the opposite point is half a turn below. -/
theorem lowerLog_neg_of_re_pos {w : ℂ} (h : 0 < w.re) :
    lowerLog (-w) = lowerLog w - Real.pi * I := by
  have h1 := upperLog_neg (-w)
  rw [neg_neg, upperLog_eq_lowerLog (Or.inl h)] at h1
  rw [h1]
  ring

/-- On the left half plane `lowerLog` at the opposite point is half a turn above. -/
theorem lowerLog_neg_of_re_neg {w : ℂ} (h : w.re < 0) :
    lowerLog (-w) = lowerLog w + Real.pi * I := by
  have h1 := upperLog_neg (-w)
  rw [neg_neg, upperLog_eq_lowerLog_add (Or.inl h)] at h1
  linear_combination -h1

end LKCover

end Braid
