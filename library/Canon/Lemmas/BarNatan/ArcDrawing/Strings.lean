/-
Curves given by an angle at each distance from the origin.
-/
import Canon.Lemmas.Jordan.PlaneCurve
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Strings

A string is a curve in the plane which meets the circles about the origin once, at an angle that
depends on the radius.  Strings which are horizontal lines at some distances and rays at others are
obtained by interpolation of the angles.

## Main definitions

* `RefinedNotions.polarArc θ a b`: the string with the angle `θ r` at the distance `r`, for
  `a ≤ r ≤ b`.
* `RefinedNotions.bentAngle χ α u`: the angle of the ray of direction `α` where `χ = 0`, and of the
  horizontal line of height `u` where `χ = 1`.

## Main results

* `RefinedNotions.exists_polarChart`: strings are smooth and transverse to the circles.
* `RefinedNotions.disjoint_polarArc`: strings in the same order at all distances are disjoint.
-/

open Set Metric Complex
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions

/-! ### Strings -/

/-- The curve which meets the circle of radius `r` at the angle `θ r`, for `a ≤ r ≤ b`. -/
def polarArc (θ : ℝ → ℝ) (a b : ℝ) : Set ℂ :=
  {z | ‖z‖ ∈ Icc a b ∧ z = ‖z‖ * exp (θ ‖z‖ * I)}

section Polar

variable {θ θ' : ℝ → ℝ} {a b c r : ℝ} {z : ℂ}

/-- The point of a string at a given distance. -/
theorem norm_mul_exp (hr : 0 ≤ r) (t : ℝ) : ‖(r * exp (t * I) : ℂ)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

theorem mul_exp_mem_polarArc (ha : 0 ≤ a) (hr : r ∈ Icc a b) :
    (r * exp (θ r * I) : ℂ) ∈ polarArc θ a b := by
  have h := norm_mul_exp (ha.trans hr.1) (θ r)
  rw [polarArc, mem_ofPred_eq, h]
  exact ⟨hr, rfl⟩

/-- A string is run through by the distance from the origin. -/
theorem polarArc_eq_image (ha : 0 ≤ a) :
    polarArc θ a b = (fun r : ℝ => (r * exp (θ r * I) : ℂ)) '' Icc a b := by
  ext z
  constructor
  · exact fun h => ⟨‖z‖, h.1, h.2.symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact mul_exp_mem_polarArc ha hr

theorem continuousOn_mul_exp {s : Set ℝ} (hθ : ContinuousOn θ s) :
    ContinuousOn (fun r : ℝ => (r * exp (θ r * I) : ℂ)) s :=
  continuous_ofReal.continuousOn.mul (continuous_exp.comp_continuousOn
    ((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const))

theorem isCompact_polarArc (ha : 0 ≤ a) (hθ : ContinuousOn θ (Icc a b)) :
    IsCompact (polarArc θ a b) := by
  rw [polarArc_eq_image ha]
  exact isCompact_Icc.image_of_continuousOn (continuousOn_mul_exp hθ)

theorem isPreconnected_polarArc (ha : 0 ≤ a) (hθ : ContinuousOn θ (Icc a b)) :
    IsPreconnected (polarArc θ a b) := by
  rw [polarArc_eq_image ha]
  exact isPreconnected_Icc.image _ (continuousOn_mul_exp hθ)

/-- Strings whose angles are in the same order at all distances are disjoint. -/
theorem disjoint_polarArc {a' b' : ℝ} (ha : 0 < a)
    (h : ∀ r ∈ Icc a b, r ∈ Icc a' b' → θ r < θ' r ∧ θ' r < θ r + 2 * Real.pi) :
    Disjoint (polarArc θ a b) (polarArc θ' a' b') := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have h0 : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (ha.trans_le hz.1.1).ne'
  have h1 := mul_left_cancel₀ h0 (hz.2.symm.trans hz'.2)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
  have h2 := congrArg im hn
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
    intCast_re, mul_re, re_ofNat, im_ofNat, sub_zero, zero_mul, intCast_im] at h2
  obtain ⟨h3, h4⟩ := h ‖z‖ hz.1 hz'.1
  have hpi := Real.pi_pos
  have h5 : (n : ℝ) < 0 := by nlinarith
  have h6 : (-1 : ℝ) < n := by nlinarith
  have h7 : n < 0 := by exact_mod_cast h5
  have h8 : -1 < n := by exact_mod_cast h6
  omega

/-- **Strings are smooth and transverse to the circles about the origin.** -/
theorem exists_polarChart (hc : 0 ≤ c) (hθ : ContDiffOn ℝ ∞ θ (Ioi c)) (hz : c < ‖z‖)
    (hzθ : z = ‖z‖ * exp (θ ‖z‖ * I)) :
    ∃ (U : Set ℂ) (f : ℂ → ℝ), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f z (z * I) ≠ 0 ∧
      ∀ w ∈ U, (w = ‖w‖ * exp (θ ‖w‖ * I) ↔ f w = 0) := by
  set V : Set ℂ := {w | c < ‖w‖} with hV
  have hVo : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hnorm : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖) V := fun w hw =>
    (contDiffAt_norm ℝ (norm_pos_iff.1 (hc.trans_lt hw))).contDiffWithinAt
  set F : ℂ → ℂ := fun w => w * exp (-(θ ‖w‖ * I)) with hF
  have hFs : ContDiffOn ℝ ∞ F V := by
    refine contDiffOn_id.mul ?_
    have h1 : ContDiffOn ℝ ∞ (fun w : ℂ => θ ‖w‖) V := hθ.comp hnorm fun w hw => hw
    exact ((contDiff_exp (𝕜 := ℝ)).comp_contDiffOn
      ((ofRealCLM.contDiff.comp_contDiffOn h1).mul contDiffOn_const).neg)
  have hFn (w : ℂ) : ‖F w‖ = ‖w‖ := by
    rw [hF, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
  have hFe (w : ℂ) : F w = ‖w‖ ↔ w = ‖w‖ * exp (θ ‖w‖ * I) := by
    change w * exp (-(θ ‖w‖ * I)) = ‖w‖ ↔ _
    constructor
    · intro h
      calc w = w * exp (-(θ ‖w‖ * I)) * exp (θ ‖w‖ * I) := by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ = _ := by rw [h]
    · intro h
      calc w * exp (-(θ ‖w‖ * I)) = ‖w‖ * exp (θ ‖w‖ * I) * exp (-(θ ‖w‖ * I)) := by rw [← h]
        _ = _ := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hFz := (hFe z).2 hzθ
  have hz0 : 0 < ‖z‖ := hc.trans_lt hz
  refine ⟨V ∩ {w | 0 < (F w).re}, fun w => (F w).im,
    (continuous_re.comp_continuousOn hFs.continuousOn).isOpen_inter_preimage hVo isOpen_Ioi,
    ⟨hz, ?_⟩, (imCLM.contDiff.comp_contDiffOn hFs).mono inter_subset_left, ?_, fun w hw => ?_⟩
  · change 0 < (F z).re
    rwa [hFz, ofReal_re]
  · have h1 : HasFDerivAt (fun w => (F w).im) (fderiv ℝ (fun w => (F w).im) z) z :=
      (((imCLM.contDiff.comp_contDiffOn hFs).contDiffAt (hVo.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => z * exp (t * I)) (z * I) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => exp (t * I)) (exp ((0 : ℝ) * I) * (1 * I)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
      simpa using h3.const_mul z
    have h4 : HasDerivAt (fun t : ℝ => (F (z * exp (t * I))).im)
        (fderiv ℝ (fun w => (F w).im) z (z * I)) 0 := by
      have h5 : z * exp ((0 : ℝ) * I) = z := by simp
      exact HasFDerivAt.comp_hasDerivAt (l := fun w => (F w).im) (0 : ℝ) (h5.symm ▸ h1) h2
    have h6 : (fun t : ℝ => (F (z * exp (t * I))).im) = fun t => ‖z‖ * Real.sin t := by
      funext t
      have h7 : ‖z * exp (t * I)‖ = ‖z‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      have h8 : F (z * exp (t * I)) = F z * exp (t * I) := by
        simp only [hF, h7]
        ring
      rw [h8, hFz, im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [h6] at h4
    have h9 := h4.unique ((Real.hasDerivAt_sin 0).const_mul ‖z‖)
    rw [h9, Real.cos_zero, mul_one]
    exact hz0.ne'
  · rw [← hFe]
    constructor
    · intro h
      change (F w).im = 0
      rw [h, ofReal_im]
    · intro h
      have h1 : F w = (F w).re := Complex.ext rfl h
      have h2 : ‖F w‖ = (F w).re := by
        rw [h1, norm_real, Real.norm_of_nonneg hw.2.le, ofReal_re]
      rw [h1, ← h2, hFn]

/-- Strings are smooth curves between their ends. -/
theorem isCurveAt_polarArc (hc : 0 ≤ c) (hθ : ContDiffOn ℝ ∞ θ (Ioi c)) (hz : z ∈ polarArc θ a b)
    (hcz : c < ‖z‖) (ha : a < ‖z‖) (hb : ‖z‖ < b) : PlaneCurve.IsCurveAt (polarArc θ a b) z := by
  obtain ⟨U, f, hU, hzU, hf, hdf, hUf⟩ := exists_polarChart hc hθ hcz hz.2
  refine ⟨U ∩ {w | ‖w‖ ∈ Ioo a b}, f, hU.inter (isOpen_Ioo.preimage continuous_norm),
    ⟨hzU, ha, hb⟩, hf.mono inter_subset_left, fun h => hdf (by rw [h]; rfl), ?_⟩
  ext w
  constructor
  · exact fun h => ⟨(hUf w h.2.1).1 h.1.2, h.2⟩
  · exact fun h => ⟨⟨Ioo_subset_Icc_self h.2.2, (hUf w h.2.1).2 h.1⟩, h.2⟩

end Polar

/-! ### Strings between lines and rays -/

section Bent

/-- The angle of a string which is the ray of direction `α` where `χ = 0`, and the horizontal half
line of height `u` where `χ = 1`. -/
def bentAngle (χ : ℝ → ℝ) (α u r : ℝ) : ℝ :=
  (1 - χ r) * α + χ r * Real.arcsin (u / r)

variable {χ : ℝ → ℝ} {α α' u u' r : ℝ}

theorem contDiffOn_bentAngle (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (bentAngle χ α u) (Ioi |u|) := by
  refine ((contDiff_const.sub hχ).mul contDiff_const).contDiffOn.add (hχ.contDiffOn.mul ?_)
  intro r hr
  have hr0 : 0 < r := (abs_nonneg u).trans_lt hr
  have h1 : |u / r| < 1 := by
    rw [abs_div, abs_of_pos hr0]
    exact (div_lt_one hr0).2 hr
  have h2 := abs_lt.1 h1
  exact ((Real.contDiffAt_arcsin h2.1.ne' h2.2.ne).comp r
    (contDiffAt_const.div contDiffAt_id hr0.ne')).contDiffWithinAt

/-- Bent strings are in the order of their directions and heights. -/
theorem bentAngle_lt (hχ : χ r ∈ Icc 0 1) (hu : |u| ≤ r) (hu' : |u'| ≤ r) (hα : α < α')
    (hα' : α' < α + 2 * Real.pi) (huu : u < u') :
    bentAngle χ α u r < bentAngle χ α' u' r ∧
      bentAngle χ α' u' r < bentAngle χ α u r + 2 * Real.pi := by
  have hr : 0 < r := by
    rcases (abs_nonneg u).trans hu |>.lt_or_eq with h | rfl
    · exact h
    · exact absurd huu (by rw [abs_nonpos_iff.1 hu, abs_nonpos_iff.1 hu']; exact lt_irrefl _)
  have h1 : Real.arcsin (u / r) < Real.arcsin (u' / r) := by
    refine Real.strictMonoOn_arcsin ⟨?_, ?_⟩ ⟨?_, ?_⟩ (div_lt_div_of_pos_right huu hr)
    · exact (le_div_iff₀ hr).2 (by linarith [neg_abs_le u])
    · exact (div_le_one hr).2 ((le_abs_self u).trans hu)
    · exact (le_div_iff₀ hr).2 (by linarith [neg_abs_le u'])
    · exact (div_le_one hr).2 ((le_abs_self u').trans hu')
  have h2 := Real.neg_pi_div_two_le_arcsin (u / r)
  have h3 := Real.arcsin_le_pi_div_two (u' / r)
  have hpi := Real.pi_pos
  unfold bentAngle
  constructor <;> rcases hχ.1.eq_or_lt with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hχ.2) (sub_pos.2 hα).le, mul_pos h0 (sub_pos.2 h1)]
  · rw [← h0]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hχ.2) (sub_pos.2 hα').le]

/-- Where `χ = 1`, the string is a horizontal half line. -/
theorem eq_mul_exp_bentAngle_iff {z : ℂ} (hχ : χ ‖z‖ = 1) (hz : 0 < ‖z‖) (hu : |u| ≤ ‖z‖) :
    z = ‖z‖ * exp (bentAngle χ α u ‖z‖ * I) ↔ z.im = u ∧ 0 ≤ z.re := by
  have h0 : bentAngle χ α u ‖z‖ = Real.arcsin (u / ‖z‖) := by
    rw [bentAngle, hχ]
    ring
  rw [h0]
  set w : ℂ := ‖z‖ * exp (Real.arcsin (u / ‖z‖) * I) with hw
  have him : w.im = u := by
    rw [hw, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_arcsin, mul_div_cancel₀ _ hz.ne']
    · exact (le_div_iff₀ hz).2 (by linarith [neg_abs_le u])
    · exact (div_le_one hz).2 ((le_abs_self u).trans hu)
  have hre : 0 ≤ w.re := by
    rw [hw, re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_nonneg hz.le (Real.cos_arcsin_nonneg _)
  have hn : ‖w‖ = ‖z‖ := norm_mul_exp hz.le _
  constructor
  · intro h
    rw [h]
    exact ⟨him, hre⟩
  · rintro ⟨h1, h2⟩
    refine Complex.ext ?_ (h1.trans him.symm)
    have h3 := Complex.sq_norm z
    rw [← hn, Complex.sq_norm, normSq_apply, normSq_apply, him, h1] at h3
    nlinarith

end Bent

end RefinedNotions
