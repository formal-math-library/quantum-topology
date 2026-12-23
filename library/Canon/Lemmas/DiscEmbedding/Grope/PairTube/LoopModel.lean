import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The model of the way back between the feet of a tube

In the first sheet, centred in the middle of a real segment of half length `l`, a strip runs from
the hole at the right end to the hole at the left end.  Near each end its coordinates are the polar
ones about that end which continue the coordinates of the tube; between them they are blended, and
the normal coordinate makes a half turn, as the two signs require.

## Main results

* `DiscEmbedding.PairTube.loopModel`: the strip with its normal coordinate.
* `DiscEmbedding.PairTube.bijective_fderiv_loopModel`: it is regular along its middle line.
* `DiscEmbedding.PairTube.strictAntiOn_loopAxis`: the middle line is embedded.
-/

open Set Function Complex
open scoped ContDiff Real

noncomputable section

namespace DiscEmbedding.PairTube

/-- How far the way back is blended towards its left end. -/
def blend (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 3 / 2)

/-- The radius of the strip about the right end. -/
def rightRadius (ε s : ℝ) : ℝ := ε * (1 + (8 * s) ^ 2)

/-- The radius of the strip about the left end. -/
def leftRadius (ε s : ℝ) : ℝ := ε * (1 + (8 * (s - 1)) ^ 2)

/-- The middle line of the way back, a real function. -/
def loopAxis (ε l s : ℝ) : ℝ :=
  (1 - blend s) * (l - rightRadius ε s) + blend s * (-l + leftRadius ε s)

/-- The strip: `s + t i` at the place `s` along it and `t` across it, with the normal coordinate. -/
def loopModel (ε l : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (((((1 - blend p.1.re) * l - blend p.1.re * l + (blend p.1.re * leftRadius ε p.1.re -
      (1 - blend p.1.re) * rightRadius ε p.1.re) * Real.cos (2 * π * p.1.im)) : ℝ) : ℂ) +
      ((-((1 - blend p.1.re) * rightRadius ε p.1.re + blend p.1.re * leftRadius ε p.1.re) *
        Real.sin (2 * π * p.1.im) : ℝ) : ℂ) * I,
    exp (((π * blend p.1.re : ℝ) : ℂ) * I) * p.2)

theorem contDiff_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_loopModel (ε l : ℝ) : ContDiff ℝ ∞ (loopModel ε l) := by
  have hs : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := reCLM.contDiff.comp contDiff_fst
  have hb := contDiff_blend.comp hs
  have hr : ContDiff ℝ ∞ fun p : ℂ × ℂ => rightRadius ε p.1.re :=
    contDiff_const.mul (contDiff_const.add ((contDiff_const.mul hs).pow 2))
  have hl : ContDiff ℝ ∞ fun p : ℂ × ℂ => leftRadius ε p.1.re :=
    contDiff_const.mul (contDiff_const.add ((contDiff_const.mul (hs.sub contDiff_const)).pow 2))
  have ht : ContDiff ℝ ∞ fun p : ℂ × ℂ => 2 * π * p.1.im :=
    contDiff_const.mul (imCLM.contDiff.comp contDiff_fst)
  exact ((ofRealCLM.contDiff.comp ((((contDiff_const.sub hb).mul contDiff_const).sub
    (hb.mul contDiff_const)).add (((hb.mul hl).sub ((contDiff_const.sub hb).mul hr)).mul
      (Real.contDiff_cos.comp ht)))).add ((ofRealCLM.contDiff.comp
        ((((contDiff_const.sub hb).mul hr).add (hb.mul hl)).neg.mul
          (Real.contDiff_sin.comp ht))).mul contDiff_const)).prodMk
      (((ofRealCLM.contDiff.comp (contDiff_const.mul hb)).mul contDiff_const).cexp.mul contDiff_snd)

theorem blend_eq_zero {s : ℝ} (h : s ≤ 3 / 8) : blend s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem blend_eq_one {s : ℝ} (h : 5 / 8 ≤ s) : blend s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem monotone_blend : Monotone blend := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

theorem polarPoint_eq (r θ : ℝ) :
    polarPoint (r, θ) = ((r * Real.cos (2 * π * θ) : ℝ) : ℂ) +
      ((r * Real.sin (2 * π * θ) : ℝ) : ℂ) * I := by
  rw [polarPoint, circlePoint, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  push_cast
  ring

/-- Near its start the strip has the polar coordinates of the right end. -/
theorem loopModel_of_le (ε l : ℝ) {p : ℂ × ℂ} (hp : p.1.re ≤ 3 / 8) :
    loopModel ε l p = ((l : ℂ) + polarPoint (rightRadius ε p.1.re, 1 / 2 + p.1.im), p.2) := by
  rw [polarPoint_eq, show 2 * π * (1 / 2 + p.1.im) = 2 * π * p.1.im + π by ring,
    Real.cos_add_pi, Real.sin_add_pi, loopModel, blend_eq_zero hp]
  refine Prod.ext (Complex.ext ?_ ?_) (by simp) <;> simp
  ring

/-- Near its end it has those of the left end, with the normal coordinate turned round. -/
theorem loopModel_of_ge (ε l : ℝ) {p : ℂ × ℂ} (hp : 5 / 8 ≤ p.1.re) :
    loopModel ε l p = (-(l : ℂ) + polarPoint (leftRadius ε p.1.re, -p.1.im), -p.2) := by
  rw [polarPoint_eq, show 2 * π * -p.1.im = -(2 * π * p.1.im) by ring, Real.cos_neg, Real.sin_neg,
    loopModel, blend_eq_one hp]
  refine Prod.ext (Complex.ext ?_ ?_) (by simp [Complex.exp_pi_mul_I]) <;> simp
  ring

theorem loopModel_axis (ε l s : ℝ) : loopModel ε l ((s : ℂ), 0) = ((loopAxis ε l s : ℂ), 0) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [loopModel, loopAxis]; ring

variable {ε l : ℝ}

theorem hasDerivAt_rightRadius (ε s : ℝ) : HasDerivAt (rightRadius ε) (128 * ε * s) s := by
  refine ((((hasDerivAt_id s).const_mul 8).pow 2).const_add 1 |>.const_mul ε).congr_deriv ?_
  simp; ring

theorem hasDerivAt_leftRadius (ε s : ℝ) : HasDerivAt (leftRadius ε) (128 * ε * (s - 1)) s := by
  refine (((((hasDerivAt_id s).sub_const 1).const_mul 8).pow 2).const_add 1 |>.const_mul
    ε).congr_deriv ?_
  simp; ring

theorem hasDerivAt_loopAxis (ε l s : ℝ) :
    HasDerivAt (loopAxis ε l) (deriv blend s * (-l + leftRadius ε s - (l - rightRadius ε s)) -
      (1 - blend s) * (128 * ε * s) + blend s * (128 * ε * (s - 1))) s := by
  have hb := ((contDiff_blend.differentiable (by simp)) s).hasDerivAt
  refine (((hb.const_sub 1).mul ((hasDerivAt_rightRadius ε s).const_sub l)).add
    (hb.mul ((hasDerivAt_leftRadius ε s).const_add (-l)))).congr_deriv ?_
  ring

theorem deriv_blend_eq_zero {s : ℝ} (h : s < 3 / 8 ∨ 5 / 8 < s) : deriv blend s = 0 := by
  rcases h with h | h
  · have h2 : blend =ᶠ[nhds s] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun x hx => blend_eq_zero (le_of_lt hx)
    rw [h2.deriv_eq, deriv_const]
  · have h2 : blend =ᶠ[nhds s] fun _ => 1 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun x hx => blend_eq_one (le_of_lt hx)
    rw [h2.deriv_eq, deriv_const]

/-- Along the way back the middle line moves left. -/
theorem deriv_loopAxis_neg (hε : 0 < ε) (hl : 26 * ε < l) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    deriv (loopAxis ε l) s < 0 := by
  rw [(hasDerivAt_loopAxis ε l s).deriv]
  have h0 : 0 ≤ blend s := Real.smoothTransition.nonneg _
  have h1 : blend s ≤ 1 := Real.smoothTransition.le_one _
  have hσ : deriv blend s * (-l + leftRadius ε s - (l - rightRadius ε s)) ≤ 0 := by
    by_cases hc : s < 3 / 8 ∨ 5 / 8 < s
    · simp [deriv_blend_eq_zero hc]
    · simp only [not_or, not_lt] at hc
      refine mul_nonpos_of_nonneg_of_nonpos monotone_blend.deriv_nonneg ?_
      have e1 : (8 * s) ^ 2 ≤ 25 := by nlinarith
      have e2 : (8 * (s - 1)) ^ 2 ≤ 25 := by nlinarith
      simp only [leftRadius, rightRadius]
      nlinarith
  have e3 : 0 < (1 - blend s) * (128 * ε * s) + blend s * (128 * ε * (1 - s)) := by
    rcases le_or_gt (blend s) (1 / 2) with h | h
    · have := mul_pos (show 0 < 1 - blend s by linarith) (show 0 < 128 * ε * s by nlinarith [hs.1])
      have := mul_nonneg h0 (show 0 ≤ 128 * ε * (1 - s) by nlinarith [hs.2])
      linarith
    · have := mul_pos (show 0 < blend s by linarith)
        (show 0 < 128 * ε * (1 - s) by nlinarith [hs.2])
      have := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 128 * ε * s by nlinarith [hs.1])
      linarith
  linarith

/-- The middle line of the way back is embedded. -/
theorem strictAntiOn_loopAxis (hε : 0 < ε) (hl : 26 * ε < l) :
    StrictAntiOn (loopAxis ε l) (Icc (1 / 8) (7 / 8)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (hasDerivAt_loopAxis ε l x).continuousAt.continuousWithinAt) fun x hx => by
      rw [interior_Icc] at hx
      exact deriv_loopAxis_neg hε hl ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem loopAxis_eighth (ε l : ℝ) : loopAxis ε l (1 / 8) = l - 2 * ε := by
  rw [loopAxis, blend_eq_zero (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8), rightRadius]; ring

theorem loopAxis_seven_eighths (ε l : ℝ) : loopAxis ε l (7 / 8) = -l + 2 * ε := by
  simp [loopAxis, blend_eq_one (by norm_num : (5 / 8 : ℝ) ≤ 7 / 8), leftRadius]; ring

theorem abs_loopAxis_lt (hε : 0 < ε) (hl : 26 * ε < l) {s : ℝ} (hs : s ∈ Ioo (1 / 8) (7 / 8)) :
    |loopAxis ε l s| < l - 2 * ε := by
  have h := strictAntiOn_loopAxis hε hl
  have h1 := h (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hs) hs.1
  have h2 := h (Ioo_subset_Icc_self hs) (right_mem_Icc.2 (by norm_num)) hs.2
  rw [loopAxis_eighth] at h1
  rw [loopAxis_seven_eighths] at h2
  exact abs_lt.2 ⟨by linarith, h1⟩

/-- The strip is regular along its middle line. -/
theorem bijective_fderiv_loopModel (hε : 0 < ε) (hl : 26 * ε < l) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Bijective (fderiv ℝ (loopModel ε l) ((s : ℂ), 0)) := by
  have hre : HasFDerivAt (fun p : ℂ × ℂ => p.1.re)
      (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) ((s : ℂ), 0) :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have him : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) ((s : ℂ), 0) :=
    (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hb := ((contDiff_blend.differentiable (by simp)) s).hasDerivAt.comp_hasFDerivAt
    (((s : ℂ), 0) : ℂ × ℂ) hre
  have hR := (hasDerivAt_rightRadius ε s).comp_hasFDerivAt (((s : ℂ), 0) : ℂ × ℂ) hre
  have hL := (hasDerivAt_leftRadius ε s).comp_hasFDerivAt (((s : ℂ), 0) : ℂ × ℂ) hre
  have hc := (him.const_mul (2 * π)).cos
  have hn := (him.const_mul (2 * π)).sin
  have hA := (((hb.const_sub 1).mul_const l).sub (hb.mul_const l)).add
    (((hb.mul hL).sub ((hb.const_sub 1).mul hR)).mul hc)
  have hB := (((hb.const_sub 1).mul hR).add (hb.mul hL)).neg.mul hn
  have hw := ((ofRealCLM.hasFDerivAt.comp (((s : ℂ), 0) : ℂ × ℂ) (hb.const_mul π)).mul_const
    I).cexp.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (((s : ℂ), 0) : ℂ × ℂ)))
  have hall := ((ofRealCLM.hasFDerivAt.comp (((s : ℂ), 0) : ℂ × ℂ) hA).add
    ((ofRealCLM.hasFDerivAt.comp (((s : ℂ), 0) : ℂ × ℂ) hB).mul_const I)).prodMk hw
  have hF := hall.congr_of_eventuallyEq (f₁ := loopModel ε l) (.of_forall fun p => by
    simp [loopModel])
  rw [hF.fderiv]
  have key : ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, Injective L → Bijective L := fun L hinj =>
    ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
      (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj⟩
  refine key _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [Prod.ext_iff] at hv
  obtain ⟨h1, h2⟩ := hv
  simp at h1 h2
  rw [Complex.ext_iff] at h1
  simp at h1
  obtain ⟨e1, e2⟩ := h1
  have hneg := deriv_loopAxis_neg hε hl hs
  rw [(hasDerivAt_loopAxis ε l s).deriv] at hneg
  have h0 : 0 ≤ blend s := Real.smoothTransition.nonneg _
  have h1' : blend s ≤ 1 := Real.smoothTransition.le_one _
  have hK : 0 < (1 - blend s) * rightRadius ε s + blend s * leftRadius ε s := by
    simp only [rightRadius, leftRadius]
    nlinarith [sq_nonneg (8 * s), sq_nonneg (8 * (s - 1)),
      mul_nonneg (mul_nonneg h0 hε.le) (sq_nonneg (8 * (s - 1))),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1') hε.le) (sq_nonneg (8 * s))]
  have e3 : v.1.re = 0 := by
    refine mul_left_cancel₀ hneg.ne ?_
    linear_combination e1
  have e4 : v.1.im = 0 := e2.resolve_left (by linarith)
  exact Prod.ext (Complex.ext e3 e4) h2

end DiscEmbedding.PairTube
