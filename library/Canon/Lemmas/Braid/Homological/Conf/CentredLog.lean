import Canon.Lemmas.Braid.Homological.Conf.Branch
import Canon.Lemmas.Braid.Homological.Ray.Sector

/-!
# A logarithm of the difference of two points centred at one of them

For a point `r` below the real axis, `Braid.LKCover.centredLog z r = lowerLog r + log (1 - z / r)`
is a logarithm of `r - z`.  It is continuous as long as `z / r` does not lie on the ray `[1, ∞)`,
that is as long as `z` is nearer to the origin than `r` or has another argument.  It is the branch
for the difference of two points on parallel curves that wind into neighbouring punctures, where
neither vertical branch is continuous.

## Main statements

* `Braid.LKCover.exp_centredLog`, `Braid.LKCover.continuousAt_centredLog`.
* `Braid.LKCover.centredLog_eq_lowerLog_of_re_neg_of_re_pos`,
  `Braid.LKCover.centredLog_eq_lowerLog_of_re_pos_of_re_neg`: where it is `lowerLog (r - z)`.
-/

open Complex

namespace Braid

namespace LKCover

/-- The pairs `(z, r)` at which the centred logarithm is a continuous logarithm of `r - z`. -/
def IsCentred (z r : ℂ) : Prop :=
  r.im < 0 ∧ (‖z‖ < ‖r‖ ∨ arg z ≠ arg r)

/-- The logarithm `lowerLog r + log (1 - z / r)` of `r - z`. -/
noncomputable def centredLog (z r : ℂ) : ℂ :=
  lowerLog r + Complex.log (1 - z / r)

/-- The second point of a centred pair is not zero. -/
theorem IsCentred.ne_zero {z r : ℂ} (h : IsCentred z r) : r ≠ 0 := fun e => by
  have := h.1
  simp [e] at this

/-- At a centred pair the quotient lies in the slit plane. -/
theorem IsCentred.mem_slitPlane {z r : ℂ} (h : IsCentred z r) : 1 - z / r ∈ slitPlane := by
  have hr := h.ne_zero
  rw [mem_slitPlane_iff_not_le_zero, Complex.le_def]
  rintro ⟨hre, him⟩
  simp only [sub_re, one_re, zero_re, sub_nonpos] at hre
  simp only [sub_im, one_im, zero_sub, zero_im, neg_eq_zero] at him
  have hzr : z / r = (((z / r).re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  have hz : z = (((z / r).re : ℝ) : ℂ) * r := by rw [← hzr, div_mul_cancel₀ _ hr]
  rcases h.2 with h' | h'
  · rw [hz, norm_mul, norm_real, Real.norm_of_nonneg (zero_le_one.trans hre)] at h'
    nlinarith [norm_pos_iff.2 hr]
  · exact h' (by rw [hz, arg_real_mul _ (zero_lt_one.trans_le hre)])

/-- The centred logarithm is a logarithm of the difference. -/
theorem exp_centredLog {z r : ℂ} (h : IsCentred z r) : exp (centredLog z r) = r - z := by
  rw [centredLog, exp_add, exp_lowerLog h.ne_zero, exp_log (slitPlane_ne_zero h.mem_slitPlane)]
  field_simp [h.ne_zero]

/-- The centred logarithm is continuous at centred pairs. -/
theorem continuousAt_centredLog {z r : ℂ} (h : IsCentred z r) :
    ContinuousAt (fun w : ℂ × ℂ => centredLog w.1 w.2) (z, r) := by
  refine ContinuousAt.add ?_ ?_
  · exact ContinuousAt.comp (f := fun w : ℂ × ℂ => w.2) (g := lowerLog) (x := (z, r))
      (continuousAt_lowerLog fun hh => h.1.not_ge hh.2) continuousAt_snd
  · exact (continuousAt_const.sub (continuousAt_fst.div continuousAt_snd h.ne_zero)).clog
      h.mem_slitPlane

/-- The imaginary part of `lowerLog` of a point below the axis lies between `-π` and `0`. -/
theorem im_lowerLog_of_im_neg {r : ℂ} (hr : r.im < 0) :
    -Real.pi < (lowerLog r).im ∧ (lowerLog r).im < 0 := by
  have h : 0 < (I * r).re := by simpa using hr
  have h' : |arg (I * r)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  rw [lowerLog, sub_im, log_im]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  constructor <;> linarith [(abs_lt.1 h').1, (abs_lt.1 h').2]

/-- The imaginary part of `lowerLog` lies between `-3 π / 2` and `π / 2`. -/
theorem im_lowerLog_mem (w : ℂ) :
    -(3 * Real.pi / 2) < (lowerLog w).im ∧ (lowerLog w).im ≤ Real.pi / 2 := by
  rw [lowerLog, sub_im, log_im]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  constructor <;> linarith [neg_pi_lt_arg (I * w), arg_le_pi (I * w)]

/-- On the right half plane the imaginary part of `lowerLog` is within a quarter turn. -/
theorem im_lowerLog_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    -(Real.pi / 2) < (lowerLog w).im ∧ (lowerLog w).im < Real.pi / 2 := by
  have h : 0 < arg (I * w) ∧ arg (I * w) < Real.pi := by
    have him : 0 < (I * w).im := by simpa using hw
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun e => him.ne'
        (arg_eq_zero_iff.1 e.symm).2, arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  rw [lowerLog, sub_im, log_im]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  constructor <;> linarith [h.1, h.2]

/-- Two logarithms of the same number whose imaginary parts differ by less than a turn are
equal. -/
theorem eq_of_exp_eq_of_im_lt {a b : ℂ} (h : exp a = exp b) (h1 : a.im - b.im < 2 * Real.pi)
    (h2 : b.im - a.im < 2 * Real.pi) : a = b := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have him : a.im - b.im = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp [mul_comm] at this
    linarith
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have hlo : (-1 : ℝ) < k := by nlinarith
    have hhi : (k : ℝ) < 1 := by nlinarith
    have e1 : (-1 : ℤ) < k := by exact_mod_cast hlo
    have e2 : k < 1 := by exact_mod_cast hhi
    omega
  simpa [hk0] using hk

/-- The imaginary part of the centred logarithm. -/
theorem im_centredLog (z r : ℂ) :
    (centredLog z r).im = (lowerLog r).im + arg (1 - z / r) := by
  rw [centredLog, add_im, log_im]

/-- For a point below the axis left of `0` and `r` right of `0` the centred logarithm is the
lower one. -/
theorem centredLog_eq_lowerLog_of_re_neg_of_re_pos {z r : ℂ} (hr : r.im < 0) (hz : z.im < 0)
    (hz' : z.re < 0) (hr' : 0 < r.re) : centredLog z r = lowerLog (r - z) := by
  have harg : arg z ≠ arg r := fun e => by
    have h1 := (Complex.abs_arg_le_pi_div_two_iff (z := r)).2 hr'.le
    rw [← e, Complex.abs_arg_le_pi_div_two_iff] at h1
    linarith
  have hc : IsCentred z r := ⟨hr, Or.inr harg⟩
  have hpos : 0 < (r - z).re := by rw [sub_re]; linarith
  have hne : r - z ≠ 0 := fun e => by simp [e] at hpos
  refine eq_of_exp_eq_of_im_lt ((exp_centredLog hc).trans (exp_lowerLog hne).symm) ?_ ?_
  all_goals
    have hnum : 0 < (1 - z / r).im := by
      have hn : 0 < normSq r := normSq_pos.2 hc.ne_zero
      rw [sub_im, one_im, div_im, zero_sub, neg_sub, ← sub_div]
      exact div_pos (by nlinarith) hn
    have h3 := neg_pi_lt_arg (1 - z / r)
    have h4 : 0 ≤ arg (1 - z / r) := arg_nonneg_iff.2 hnum.le
    have := arg_le_pi (1 - z / r)
    have := im_lowerLog_of_im_neg hr
    have := im_lowerLog_of_re_pos hpos
    rw [im_centredLog]
    linarith

/-- For a point below the axis right of `0` and `r` left of `0` the centred logarithm is the
lower one. -/
theorem centredLog_eq_lowerLog_of_re_pos_of_re_neg {z r : ℂ} (hr : r.im < 0) (hz : z.im < 0)
    (hz' : 0 < z.re) (hr' : r.re < 0) : centredLog z r = lowerLog (r - z) := by
  have harg : arg z ≠ arg r := fun e => by
    have h1 := (Complex.abs_arg_le_pi_div_two_iff (z := z)).2 hz'.le
    rw [e, Complex.abs_arg_le_pi_div_two_iff] at h1
    linarith
  have hc : IsCentred z r := ⟨hr, Or.inr harg⟩
  have hneg : (r - z).re < 0 := by rw [sub_re]; linarith
  have hne : r - z ≠ 0 := fun e => by simp [e] at hneg
  have hnum : (1 - z / r).im < 0 := by
    have hn : 0 < normSq r := normSq_pos.2 hc.ne_zero
    rw [sub_im, one_im, div_im, zero_sub, neg_sub, ← sub_div]
    exact div_neg_of_neg_of_pos (by nlinarith) hn
  have h4 : arg (1 - z / r) < 0 := arg_neg_iff.2 hnum
  have h5 := neg_pi_lt_arg (1 - z / r)
  have h6 : (lowerLog (r - z)).im < -(Real.pi / 2) := by
    have h := lowerLog_neg_of_re_pos (w := z - r) (by rw [sub_re]; linarith)
    rw [neg_sub] at h
    have := im_lowerLog_of_re_pos (w := z - r) (by rw [sub_re]; linarith)
    rw [h, sub_im, mul_im]
    simp
    linarith
  have := im_lowerLog_of_im_neg hr
  have := im_lowerLog_mem (r - z)
  refine eq_of_exp_eq_of_im_lt ((exp_centredLog hc).trans (exp_lowerLog hne).symm) ?_ ?_ <;>
    rw [im_centredLog] <;> linarith

end LKCover

end Braid
