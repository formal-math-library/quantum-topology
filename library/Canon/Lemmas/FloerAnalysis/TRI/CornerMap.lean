/-
The coordinate of the strip at a puncture on its edge.
-/
import Canon.Lemmas.FloerAnalysis.TRI.StripTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The strip coordinate at a puncture

The strip `0 ≤ Re z ≤ 1` without the point `c i` of its left edge has three ends.  Near the
puncture its coordinate is `cornerMap c z = 1 + (i/π) log (e - 1)`, `e = exp (iπ (z - c i))`, an
automorphism of the open strip with inverse `cornerInv c`; it carries the puncture to the end
`Im → -∞` and edges to edges.  The modulus `cornerSize c z = |e - 1|²` is small only near the
puncture and is a function of the height alone in the new coordinate.

## Main results

* `FloerAnalysis.mapsTo_cornerMap`, `FloerAnalysis.cornerInv_cornerMap`,
  `FloerAnalysis.hasDerivAt_cornerMap`: the automorphism of the open strip.
* `FloerAnalysis.cornerSize_cornerInv`: the modulus in the new coordinate.
* `FloerAnalysis.continuousOn_cornerMap`, `FloerAnalysis.re_cornerMap_eq_zero_or_one`: the edges.
* `FloerAnalysis.abs_sub_lt_of_cornerSize_lt`: the modulus is small only near the puncture.
-/

open Complex Set Filter Topology
open scoped Real ContDiff

noncomputable section

namespace FloerAnalysis

variable (c : ℝ)

/-- The point `exp (iπ (z - c i))` of the half plane. -/
def cornerExp (z : ℂ) : ℂ :=
  cexp (π * I * (z - c * I))

/-- The strip coordinate at the puncture `c i`. -/
def cornerMap (z : ℂ) : ℂ :=
  1 + I / π * log (cornerExp c z - 1)

/-- The point with a given coordinate at the puncture. -/
def cornerInv (w : ℂ) : ℂ :=
  c * I + log (1 - cexp (-(π * I * w))) / (π * I)

/-- The derivative of the coordinate at the puncture. -/
def cornerDeriv (z : ℂ) : ℂ :=
  cornerExp c z / (1 - cornerExp c z)

/-- The squared distance of `exp (iπ (z - c i))` from one. -/
def cornerSize (z : ℂ) : ℝ :=
  normSq (cornerExp c z - 1)

variable {c}

/-- The modulus and the argument of the point of the half plane. -/
theorem cornerExp_eq (z : ℂ) :
    cornerExp c z = (Real.exp (-(π * (z.im - c))) : ℂ) * cexp ((π * z.re : ℝ) * I) := by
  rw [cornerExp, ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- The height of the point of the half plane. -/
theorem im_cornerExp (z : ℂ) :
    (cornerExp c z).im = Real.exp (-(π * (z.im - c))) * Real.sin (π * z.re) := by
  rw [cornerExp_eq, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- The closed strip goes to the closed upper half plane. -/
theorem im_cornerExp_nonneg {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) : 0 ≤ (cornerExp c z).im := by
  rw [im_cornerExp]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hz.1) (mul_le_of_le_one_right Real.pi_pos.le hz.2))

/-- The open strip goes to the open upper half plane. -/
theorem im_cornerExp_pos {z : ℂ} (hz : z ∈ complexStrip) : 0 < (cornerExp c z).im := by
  rw [im_cornerExp]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz.1)
    (mul_lt_of_lt_one_right Real.pi_pos hz.2))

/-- The logarithm is continuous on the closed upper half plane without zero. -/
theorem continuousOn_log_upperHalfPlane : ContinuousOn log {q : ℂ | 0 ≤ q.im ∧ q ≠ 0} := by
  rintro q ⟨hq, hne⟩
  by_cases hs : q ∈ slitPlane
  · exact (continuousAt_clog hs).continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    refine (continuousWithinAt_log_of_re_neg_of_im_zero (lt_of_le_of_ne hs.1 fun h0 => hne ?_)
      hs.2).mono fun r hr => hr.1
    exact Complex.ext h0 hs.2

/-- The real part of the coordinate. -/
theorem re_cornerMap (z : ℂ) : (cornerMap c z).re = 1 - (log (cornerExp c z - 1)).im / π := by
  rw [cornerMap, add_re, one_re, div_mul_eq_mul_div, div_ofReal_re]
  simp
  ring

/-- The height of the coordinate. -/
theorem im_cornerMap (z : ℂ) : (cornerMap c z).im = Real.log ‖cornerExp c z - 1‖ / π := by
  rw [cornerMap, add_im, one_im, div_mul_eq_mul_div, div_ofReal_im]
  simp [log_re]

/-- The open strip is carried into itself. -/
theorem mapsTo_cornerMap : MapsTo (cornerMap c) complexStrip complexStrip := by
  intro z hz
  have him : 0 < (cornerExp c z - 1).im := by simpa using im_cornerExp_pos hz
  show (cornerMap c z).re ∈ Ioo (0 : ℝ) 1
  rw [re_cornerMap, log_im]
  have h0 : 0 < arg (cornerExp c z - 1) :=
    lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h => him.ne' ((arg_eq_zero_iff.1 h.symm).2)
  have h1 : arg (cornerExp c z - 1) < π :=
    lt_of_le_of_ne (arg_le_pi _) fun h => him.ne' (arg_eq_pi_iff.1 h).2
  exact ⟨sub_pos.2 ((div_lt_one Real.pi_pos).2 h1), sub_lt_self _ (div_pos h0 Real.pi_pos)⟩

/-- The point of the half plane of the coordinate `w` at the puncture. -/
theorem cornerExp_cornerInv {w : ℂ} (hw : cexp (-(π * I * w)) ≠ 1) :
    cornerExp c (cornerInv c w) = 1 - cexp (-(π * I * w)) := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [cornerExp, cornerInv, add_sub_cancel_left, mul_div_cancel₀ _ hπ,
    exp_log (sub_ne_zero.2 (Ne.symm hw))]

/-- The exponential of the opposite of a point of the open strip lies in the lower half plane. -/
theorem im_exp_neg_neg {w : ℂ} (hw : w ∈ complexStrip) : (cexp (-(π * I * w))).im < 0 := by
  rw [exp_im]
  simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    zero_mul, mul_im, add_zero, zero_sub, neg_neg, neg_im, zero_add, Real.sin_neg]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.2
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hw.1)
      (mul_lt_of_lt_one_right Real.pi_pos hw.2)))

/-- The exponential of the opposite of a point of the open strip is not one. -/
theorem exp_neg_ne_one {w : ℂ} (hw : w ∈ complexStrip) : cexp (-(π * I * w)) ≠ 1 := fun h => by
  have := im_exp_neg_neg hw
  rw [h] at this
  simp at this

/-- The real part of the inverse. -/
theorem re_cornerInv_eq (w : ℂ) :
    (cornerInv c w).re = arg (1 - cexp (-(π * I * w))) / π := by
  have h : cornerInv c w = c * I - I * log (1 - cexp (-(π * I * w))) / π := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [cornerInv]
    generalize log (1 - cexp (-(π * I * w))) = L
    field_simp
    linear_combination L * I_mul_I
  rw [h, sub_re, div_ofReal_re]
  simp [log_im, neg_div]

/-- The inverse carries the open strip into itself. -/
theorem mapsTo_cornerInv : MapsTo (cornerInv c) complexStrip complexStrip := by
  intro w hw
  have him : 0 < (1 - cexp (-(π * I * w))).im := by
    rw [sub_im, one_im]
    linarith [im_exp_neg_neg hw]
  show (cornerInv c w).re ∈ Ioo (0 : ℝ) 1
  rw [re_cornerInv_eq]
  exact ⟨div_pos (lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h =>
      him.ne' ((arg_eq_zero_iff.1 h.symm).2)) Real.pi_pos,
    (div_lt_one Real.pi_pos).2 (lt_of_le_of_ne (arg_le_pi _) fun h =>
      him.ne' (arg_eq_pi_iff.1 h).2)⟩

/-- On the open strip the inverse undoes the coordinate. -/
theorem cornerInv_cornerMap : LeftInvOn (cornerInv c) (cornerMap c) complexStrip := by
  intro z hz
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hne : cornerExp c z - 1 ≠ 0 := fun h => by
    have := im_cornerExp_pos (c := c) hz
    rw [sub_eq_zero.1 h] at this
    simp at this
  have he : cexp (-(π * I * cornerMap c z)) = -(cornerExp c z - 1) := by
    rw [show -(π * I * cornerMap c z) = log (cornerExp c z - 1) + -(π * I) from ?_,
      Complex.exp_add, exp_log hne, exp_neg, exp_pi_mul_I]
    · norm_num
    · rw [cornerMap]
      field_simp
      linear_combination (-log (cornerExp c z - 1)) * I_mul_I
  have him : ((π : ℂ) * I * (z - c * I)).im = π * z.re := by simp
  rw [cornerInv, he, neg_sub, sub_sub_cancel, cornerExp,
    log_exp (by rw [him]; nlinarith [Real.pi_pos, hz.1]) (by rw [him]; nlinarith [Real.pi_pos, hz.2]),
    mul_div_cancel_left₀ _ hπ, add_sub_cancel]

/-- On the open strip the coordinate undoes the inverse. -/
theorem cornerMap_cornerInv : LeftInvOn (cornerMap c) (cornerInv c) complexStrip := by
  intro w hw
  have hne := exp_neg_ne_one hw
  have h1 : cornerExp c (cornerInv c w) - 1 = cexp (π * I * (1 - w)) := by
    rw [cornerExp_cornerInv hne, mul_sub, mul_one, sub_eq_add_neg (π * I : ℂ), Complex.exp_add,
      exp_pi_mul_I]
    ring
  have him : ((π : ℂ) * I * (1 - w)).im = π * (1 - w.re) := by simp
  rw [cornerMap, h1, log_exp (by rw [him]; nlinarith [Real.pi_pos, hw.2])
    (by rw [him]; nlinarith [Real.pi_pos, hw.1])]
  field_simp
  linear_combination (1 - w) * I_mul_I

/-- The derivative of the coordinate on the open strip. -/
theorem hasDerivAt_cornerMap {z : ℂ} (hz : z ∈ complexStrip) :
    HasDerivAt (cornerMap c) (cornerDeriv c z) z := by
  have hs : cornerExp c z - 1 ∈ slitPlane :=
    Or.inr (by simpa using (im_cornerExp_pos (c := c) hz).ne')
  have h : HasDerivAt (cornerExp c) (cornerExp c z * (π * I)) z := by
    simpa [cornerExp] using! (((hasDerivAt_id z).sub_const (c * I : ℂ)).const_mul (π * I : ℂ)).cexp
  refine (((h.sub_const 1).clog hs).const_mul (I / π : ℂ)).const_add 1 |>.congr_deriv ?_
  have hne : cornerExp c z - 1 ≠ 0 := slitPlane_ne_zero hs
  have hne' : (1 : ℂ) - cornerExp c z ≠ 0 := fun h => hne (by linear_combination -h)
  rw [cornerDeriv]
  field_simp
  linear_combination (cornerExp c z - cornerExp c z * cornerExp c z) * I_mul_I

/-- The derivative of the inverse on the open strip. -/
theorem hasDerivAt_cornerInv {w : ℂ} (hw : w ∈ complexStrip) :
    HasDerivAt (cornerInv c) (cexp (-(π * I * w)) / (1 - cexp (-(π * I * w)))) w := by
  have hs : 1 - cexp (-(π * I * w)) ∈ slitPlane :=
    Or.inr (by simpa using (im_exp_neg_neg hw).ne)
  have h : HasDerivAt (fun w => cexp (-(π * I * w))) (cexp (-(π * I * w)) * -(π * I)) w := by
    simpa using ((hasDerivAt_id w).const_mul (π * I : ℂ)).neg.cexp
  refine ((((h.const_sub 1).clog hs).div_const (π * I : ℂ)).const_add _).congr_deriv ?_
  have hne := slitPlane_ne_zero hs
  field_simp

/-- The two derivatives are inverse. -/
theorem deriv_cornerInv_mul {w : ℂ} (hw : w ∈ complexStrip) :
    cexp (-(π * I * w)) / (1 - cexp (-(π * I * w))) * cornerDeriv c (cornerInv c w) = 1 := by
  have hne := exp_neg_ne_one hw
  rw [cornerDeriv, cornerExp_cornerInv hne, sub_sub_cancel]
  field_simp [sub_ne_zero.2 (Ne.symm hne), exp_ne_zero]

/-- The modulus in the coordinate at the puncture is a function of the height. -/
theorem cornerSize_cornerInv {w : ℂ} (hw : w ∈ complexStrip) :
    cornerSize c (cornerInv c w) = Real.exp (2 * π * w.im) := by
  rw [cornerSize, cornerExp_cornerInv (exp_neg_ne_one hw), sub_sub_cancel_left, normSq_neg,
    normSq_eq_norm_sq, norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

/-- The modulus of a point of the open strip is read from the height of its coordinate. -/
theorem exp_im_cornerMap {z : ℂ} (hz : z ∈ complexStrip) :
    Real.exp (2 * π * (cornerMap c z).im) = cornerSize c z := by
  rw [← cornerSize_cornerInv (c := c) (mapsTo_cornerMap hz), cornerInv_cornerMap hz]

/-- The modulus vanishes in the closed strip at the puncture alone. -/
theorem cornerSize_eq_zero_iff {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    cornerSize c z = 0 ↔ z = c * I := by
  rw [cornerSize, normSq_eq_zero, sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by simp [cornerExp, h]⟩
  have h' := congrArg log h
  have him : ((π : ℂ) * I * (z - c * I)).im = π * z.re := by simp
  rw [cornerExp, log_exp (by rw [him]; nlinarith [Real.pi_pos, hz.1])
    (by rw [him]; nlinarith [Real.pi_pos, hz.2]), log_one, mul_eq_zero] at h'
  exact sub_eq_zero.1 (h'.resolve_left
    (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero))

/-- The coordinate is continuous on the closed strip off the puncture. -/
theorem continuousOn_cornerMap :
    ContinuousOn (cornerMap c) {z | z.re ∈ Icc (0 : ℝ) 1 ∧ cornerSize c z ≠ 0} := by
  refine continuousOn_const.add (continuousOn_const.mul (continuousOn_log_upperHalfPlane.comp
    (by simp only [cornerExp]; fun_prop) fun z hz => ⟨?_, ?_⟩))
  · simpa using im_cornerExp_nonneg hz.1
  · exact fun h => hz.2 (by simp [cornerSize, h])

/-- The coordinate of a point of the closed strip lies in the closed strip. -/
theorem re_cornerMap_mem {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) :
    (cornerMap c z).re ∈ Icc (0 : ℝ) 1 := by
  rw [re_cornerMap, log_im]
  exact ⟨sub_nonneg.2 ((div_le_one Real.pi_pos).2 (arg_le_pi _)),
    sub_le_self _ (div_nonneg (arg_nonneg_iff.2 (by simpa using im_cornerExp_nonneg hz))
      Real.pi_pos.le)⟩

/-- The edges go into the edges. -/
theorem re_cornerMap_eq_zero_or_one {z : ℂ} (hz : z.re = 0 ∨ z.re = 1) :
    (cornerMap c z).re = 0 ∨ (cornerMap c z).re = 1 := by
  have him : (cornerExp c z - 1).im = 0 := by
    rw [sub_im, im_cornerExp]
    rcases hz with h | h <;> simp [h]
  rw [re_cornerMap, log_im]
  rcases le_or_gt 0 (cornerExp c z - 1).re with h | h
  · right; simp [arg_eq_zero_iff.2 ⟨h, him⟩]
  · left; simp [arg_eq_pi_iff.2 ⟨h, him⟩, Real.pi_ne_zero]

/-- The inverse is continuous on the closed strip where the exponential is not one. -/
theorem continuousOn_cornerInv :
    ContinuousOn (cornerInv c) {w | w.re ∈ Icc (0 : ℝ) 1 ∧ cexp (-(π * I * w)) ≠ 1} := by
  refine continuousOn_const.add ((continuousOn_log_upperHalfPlane.comp (by fun_prop)
    fun w hw => ⟨?_, sub_ne_zero.2 (Ne.symm hw.2)⟩).div_const _)
  rw [sub_im, one_im, exp_im]
  simp
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hw.1.1) (mul_le_of_le_one_right Real.pi_pos.le hw.1.2))

/-- The inverse carries edge points to edge points, and the closed strip into itself. -/
theorem re_cornerInv {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    (cornerInv c w).re ∈ Icc (0 : ℝ) 1 ∧
      (w.re = 0 ∨ w.re = 1 → (cornerInv c w).re = 0 ∨ (cornerInv c w).re = 1) := by
  have him : (1 - cexp (-(π * I * w))).im = Real.exp (π * w.im) * Real.sin (π * w.re) := by
    rw [sub_im, one_im, exp_im]
    simp
  have h0 : 0 ≤ (1 - cexp (-(π * I * w))).im := him ▸ mul_nonneg (Real.exp_pos _).le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hw.1)
      (mul_le_of_le_one_right Real.pi_pos.le hw.2))
  refine ⟨?_, fun he => ?_⟩
  · rw [re_cornerInv_eq]
    exact ⟨div_nonneg (arg_nonneg_iff.2 h0) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩
  · have hz : (1 - cexp (-(π * I * w))).im = 0 := by rcases he with h | h <;> simp [him, h]
    rw [re_cornerInv_eq]
    rcases le_or_gt 0 (1 - cexp (-(π * I * w))).re with h | h
    · left; simp [arg_eq_zero_iff.2 ⟨h, hz⟩]
    · right; simp [arg_eq_pi_iff.2 ⟨h, hz⟩, Real.pi_ne_zero]

/-- A point with modulus less than `1/4` lies within height `1/4` of the puncture. -/
theorem abs_sub_lt_of_cornerSize_lt {z : ℂ} (h : cornerSize c z < 1 / 4) :
    |z.im - c| < 1 / 4 := by
  have hd : ‖cornerExp c z - 1‖ < 1 / 2 := by
    rw [cornerSize, normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (cornerExp c z - 1)]
  have hn : ‖cornerExp c z‖ = Real.exp (-(π * (z.im - c))) := by
    rw [cornerExp_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := (abs_norm_sub_norm_le (cornerExp c z) 1).trans_lt hd
  rw [norm_one, hn, abs_lt] at h1
  have e1 := Real.add_one_le_exp (-(π * (z.im - c)))
  have e2 : 1 / 2 < Real.exp (-(π * (z.im - c))) := by linarith [h1.1]
  have e3 : Real.exp (π * (z.im - c)) < 2 := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at e2
    linarith
  have e4 : π * (z.im - c) < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).2 e3
  have := Real.log_two_lt_d9
  have := Real.pi_gt_three
  rw [abs_lt]
  constructor <;> nlinarith [h1.2]

end FloerAnalysis
