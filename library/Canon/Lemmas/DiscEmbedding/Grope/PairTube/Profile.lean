import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The model of a tube joining two double points

In the coordinates of a thickened sheet `ℂ × ℂ`, centred in the middle of a real segment of half
length `l`, the tube runs round the segment: at height `h` it is the circle of radius
`ε * (1 + h ^ 2)` in the fibre over `l * step h`, where `step` is a smoothed sign.  So for
`1 ≤ |h|` it has become a horizontal annulus over one end of the segment, in the other sheet
through that end, and the tube has no corners there.

## Main results

* `DiscEmbedding.PairTube.tubeModel`: the tube with its normal coordinate.
* `DiscEmbedding.PairTube.tubeModel_zero_eq_iff`: the tube is embedded.
* `DiscEmbedding.PairTube.bijective_fderiv_tubeModel`: it is regular along itself.
-/

open Set Metric Function Complex
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding.PairTube

/-- A bump equal to one near `0` and zero from `3 / 4` on. -/
def stepBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

/-- A smoothed sign: the identity near `0`, the sign outside the unit interval. -/
def step (h : ℝ) : ℝ :=
  stepBump h * h + (1 - stepBump h) * (2 * Real.smoothTransition (4 * h + 1 / 2) - 1)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  (stepBump.contDiff.mul contDiff_id).add ((contDiff_const.sub stepBump.contDiff).mul
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const))).sub contDiff_const))

theorem stepBump_eq_zero {h : ℝ} (hh : 3 / 4 ≤ |h|) : stepBump h = 0 :=
  stepBump.zero_of_le_dist (by simpa [stepBump] using hh)

theorem step_eq_one {h : ℝ} (hh : 3 / 4 ≤ h) : step h = 1 := by
  rw [step, stepBump_eq_zero (hh.trans (le_abs_self h)),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem step_eq_neg_one {h : ℝ} (hh : h ≤ -(3 / 4)) : step h = -1 := by
  rw [step, stepBump_eq_zero (by rw [abs_of_neg (by linarith)]; linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem step_eq_self {h : ℝ} (hh : |h| ≤ 1 / 4) : step h = h := by
  rw [step, stepBump.one_of_mem_closedBall (by simpa [stepBump] using hh)]
  ring

theorem step_pos {h : ℝ} (hh : 0 < h) : 0 < step h := by
  rcases le_or_gt h (1 / 4) with h1 | h1
  · rwa [step_eq_self (by rwa [abs_of_pos hh])]
  · rw [step, Real.smoothTransition.one_of_one_le (by linarith)]
    rcases le_or_gt (stepBump h) (1 / 2) with h2 | h2 <;>
      nlinarith [stepBump.nonneg (x := h), stepBump.le_one (x := h)]

theorem step_neg {h : ℝ} (hh : h < 0) : step h < 0 := by
  rcases le_or_gt (-(1 / 4)) h with h1 | h1
  · rwa [step_eq_self (by rw [abs_of_neg hh]; linarith)]
  · rw [step, Real.smoothTransition.zero_of_nonpos (by linarith)]
    rcases le_or_gt (stepBump h) (1 / 2) with h2 | h2 <;>
      nlinarith [stepBump.nonneg (x := h), stepBump.le_one (x := h)]

theorem abs_step_le_one (h : ℝ) : |step h| ≤ 1 := by
  rcases le_or_gt |h| (3 / 4) with h1 | h1
  · obtain ⟨h2, h3⟩ := abs_le.1 h1
    rw [step, abs_le]
    constructor <;> nlinarith [stepBump.nonneg (x := h), stepBump.le_one (x := h),
      Real.smoothTransition.nonneg (4 * h + 1 / 2), Real.smoothTransition.le_one (4 * h + 1 / 2)]
  · rcases lt_abs.1 h1 with h2 | h2
    · simp [step_eq_one h2.le]
    · simp [step_eq_neg_one (by linarith : h ≤ -(3 / 4))]

theorem deriv_step_zero : deriv step 0 = 1 := by
  have h : step =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    exact step_eq_self (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hx))
  rw [h.deriv_eq, deriv_id]

theorem deriv_step_eq_zero {h : ℝ} (hh : 3 / 4 < |h|) : deriv step h = 0 := by
  rcases lt_abs.1 hh with h1 | h1
  · have h2 : step =ᶠ[𝓝 h] fun _ => 1 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds h1)
        fun x hx => step_eq_one (le_of_lt hx)
    rw [h2.deriv_eq, deriv_const]
  · have h2 : step =ᶠ[𝓝 h] fun _ => -1 :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (show h < -(3 / 4) by linarith))
        fun x hx => step_eq_neg_one (le_of_lt hx)
    rw [h2.deriv_eq, deriv_const]

/-- The axial point, the radius and the angle of a point of the tube with its normal coordinate:
the first coordinate is the height along the first factor `z = θ + h i`, and the real part of the
normal coordinate moves in the plane of the profile. -/
def tubeAxial (ε l : ℝ) (p : ℂ × ℂ) : ℂ × ℝ × ℝ :=
  (((l * step p.1.im + step p.1.im * p.2.re : ℝ) : ℂ) + (p.2.im : ℂ) * I,
    ε * (1 + p.1.im ^ 2) - deriv step p.1.im * p.2.re, p.1.re + (1 - step p.1.im) / 4)

/-- The tube round the segment, with its normal coordinate. -/
def tubeModel (ε l : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  Prod.map id polarPoint (tubeAxial ε l p)

theorem contDiff_tubeAxial (ε l : ℝ) : ContDiff ℝ ∞ (tubeAxial ε l) := by
  have him : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := imCLM.contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have hs := contDiff_step.comp him
  exact ((ofRealCLM.contDiff.comp ((contDiff_const.mul hs).add (hs.mul hre))).add
    ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul contDiff_const)).prodMk
      (((contDiff_const.mul (contDiff_const.add (him.pow 2))).sub
          (((contDiff_infty_iff_deriv.1 contDiff_step).2.comp him).mul hre)).prodMk
        ((reCLM.contDiff.comp contDiff_fst).add ((contDiff_const.sub hs).div_const 4)))

theorem contDiff_tubeModel (ε l : ℝ) : ContDiff ℝ ∞ (tubeModel ε l) :=
  (contDiff_id.prodMap contDiff_polarPoint).comp (contDiff_tubeAxial ε l)

/-- The tube repeats after one turn. -/
theorem tubeModel_add (ε l : ℝ) {z w n : ℂ} (hn : n ∈ circlePeriods) :
    tubeModel ε l (z + n, w) = tubeModel ε l (z, w) := by
  obtain ⟨m, rfl⟩ := mem_circlePeriods.1 hn
  simp only [tubeModel, tubeAxial, Prod.map, id_eq, add_re, intCast_re, add_im, intCast_im,
    add_zero, polarPoint, Prod.mk.injEq, true_and]
  exact congrArg₂ (· * ·) rfl (circlePoint_eq_circlePoint_iff.2 ⟨-m, by push_cast; ring⟩)

/-- The axis of the tube at a height. -/
theorem tubeModel_zero (ε l : ℝ) (z : ℂ) :
    tubeModel ε l (z, 0) = (((l * step z.im : ℝ) : ℂ),
      polarPoint (ε * (1 + z.im ^ 2), z.re + (1 - step z.im) / 4)) := by
  simp [tubeModel, tubeAxial]

/-- Beyond height `3 / 4` the tube lies in the sheet across the right end of the segment. -/
theorem tubeModel_of_three_quarters_lt (ε l : ℝ) {p : ℂ × ℂ} (hp : 3 / 4 < p.1.im) :
    tubeModel ε l p = ((l : ℂ) + p.2, polarPoint (ε * (1 + p.1.im ^ 2), p.1.re)) := by
  simp only [tubeModel, tubeAxial, Prod.map, id_eq, step_eq_one hp.le,
    deriv_step_eq_zero (hp.trans_le (le_abs_self _))]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp

/-- Below height `-3 / 4` it lies in the sheet across the left end. -/
theorem tubeModel_of_lt_neg (ε l : ℝ) {p : ℂ × ℂ} (hp : p.1.im < -(3 / 4)) :
    tubeModel ε l p =
      (-(l : ℂ) - (starRingEnd ℂ) p.2, polarPoint (ε * (1 + p.1.im ^ 2), p.1.re + 1 / 2)) := by
  simp only [tubeModel, tubeAxial, Prod.map, id_eq,
    step_eq_neg_one (by linarith : p.1.im ≤ -(3 / 4)),
    deriv_step_eq_zero (h := p.1.im) (lt_abs.2 (Or.inr (by linarith)))]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> norm_num; ring

/-- The tube is embedded. -/
theorem tubeModel_zero_eq_iff {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (z z' : ℂ) :
    tubeModel ε l (z, 0) = tubeModel ε l (z', 0) ↔ z' - z ∈ circlePeriods := by
  refine ⟨fun he => ?_, fun hn => by
    simpa using (tubeModel_add ε l hn (z := z) (w := 0)).symm⟩
  rw [tubeModel_zero, tubeModel_zero, Prod.ext_iff] at he
  obtain ⟨h1, h2⟩ := he
  obtain ⟨h3, m, hm⟩ := (polarPoint_eq_polarPoint_iff
    (q := (_, _)) (q' := (_, _)) (by positivity) (by positivity)).1 h2
  dsimp only at h3 hm
  have h4 : step z.im = step z'.im := mul_left_cancel₀ hl.ne' (ofReal_injective h1)
  have h5 : z.im = z'.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_left_cancel (mul_left_cancel₀ hε.ne' h3)) with h | h
    · exact h
    · rcases lt_trichotomy z.im 0 with h' | h' | h'
      · linarith [step_neg h', step_pos (show 0 < z'.im by linarith)]
      · linarith
      · linarith [step_pos h', step_neg (show z'.im < 0 by linarith)]
  exact mem_circlePeriods.2 ⟨m, Complex.ext (by simp; linarith) (by simp [h5])⟩

/-- The tube is regular along itself. -/
theorem bijective_fderiv_tubeModel {ε l : ℝ} (hε : 0 < ε) (hl : 0 < l) (z : ℂ) :
    Bijective (fderiv ℝ (tubeModel ε l) (z, 0)) := by
  set h := z.im with hh
  set d := deriv step h with hd
  have him : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
    (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hre1 : HasFDerivAt (fun p : ℂ × ℂ => p.1.re)
      (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, 0) :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have hre : HasFDerivAt (fun p : ℂ × ℂ => p.2.re)
      (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, 0) :=
    (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have him2 : HasFDerivAt (fun p : ℂ × ℂ => ((p.2.im : ℝ) : ℂ))
      (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) (z, 0) :=
    (ofRealCLM.comp (imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).hasFDerivAt
  have hs := ((contDiff_step.differentiable (by simp) h).hasDerivAt).comp_hasFDerivAt
    ((z, 0) : ℂ × ℂ) him
  have hds := (((contDiff_infty_iff_deriv.1 contDiff_step).2.differentiable (by simp)
    h).hasDerivAt).comp_hasFDerivAt ((z, 0) : ℂ × ℂ) him
  have hy := (ofRealCLM.hasFDerivAt.comp ((z, 0) : ℂ × ℂ)
    ((hs.const_mul l).add (hs.mul hre))).add (him2.mul_const I)
  have hρ := (((him.pow 2).const_add 1).const_mul ε).sub (hds.mul hre)
  have ha := hre1.add ((hs.const_sub 1).mul_const (4⁻¹ : ℝ))
  have hL := hy.prodMk (hρ.prodMk ha)
  obtain ⟨P, hP, hPinj⟩ := exists_hasFDerivAt_polarPoint
    (q := (ε * (1 + h ^ 2), z.re + (1 - step h) / 4)) (by positivity)
  have hT : HasFDerivAt (Prod.map id polarPoint) ((ContinuousLinearMap.id ℝ ℂ).prodMap P)
      (tubeAxial ε l (z, 0)) := by
    rw [show tubeAxial ε l (z, 0) = (((l * step h : ℝ) : ℂ),
        ((ε * (1 + h ^ 2), z.re + (1 - step h) / 4) : ℝ × ℝ)) by simp [tubeAxial, hh]]
    exact (hasFDerivAt_id _).prodMap _ hP
  have hL' := hL.congr_of_eventuallyEq (f₁ := tubeAxial ε l)
    (.of_forall fun p => by simp [tubeAxial, div_eq_mul_inv])
  have hcomp : HasFDerivAt (tubeModel ε l) _ (z, 0) := hT.comp ((z, 0) : ℂ × ℂ) hL'
  rw [hcomp.fderiv]
  have key : ∀ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, Injective L → Bijective L := fun L hinj =>
    ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ × ℂ)
      (f := (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hinj⟩
  refine key _ ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [Prod.ext_iff] at hv
  obtain ⟨h1, h2⟩ := hv
  have h3 := hPinj (a₂ := 0) (by simpa using h2)
  simp only [Prod.ext_iff] at h3
  rw [Complex.ext_iff] at h1
  simp [← hh, ← hd] at h1 h3
  obtain ⟨e1, e2⟩ := h1
  obtain ⟨e3, e4⟩ := h3
  have hdet : 0 < 2 * ε * h * step h + l * d ^ 2 := by
    rcases lt_trichotomy h 0 with h' | h' | h'
    · have := mul_pos_of_neg_of_neg h' (step_neg h')
      nlinarith [mul_pos hε this, mul_nonneg hl.le (sq_nonneg d)]
    · rw [show d = 1 by rw [hd, h', deriv_step_zero], h']
      simpa using hl
    · have := mul_pos h' (step_pos h')
      nlinarith [mul_pos hε this, mul_nonneg hl.le (sq_nonneg d)]
  have e5 : v.1.im = 0 := by
    refine mul_left_cancel₀ hdet.ne' ?_
    linear_combination (step h) * e3 + d * e1
  have e6 : v.2.re = 0 := by
    rcases eq_or_ne (step h) 0 with h0 | h0
    · have h'0 : h = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        exacts [(step_neg h').ne h0, (step_pos h').ne' h0]
      have hd1 : d = 1 := by rw [hd, h'0, deriv_step_zero]
      rw [hd1, e5] at e3
      linarith
    · refine mul_left_cancel₀ h0 ?_
      rw [e5] at e1
      linarith
  refine Prod.ext (Complex.ext ?_ e5) (Complex.ext e6 e2)
  rw [e5] at e4
  simpa using e4

end DiscEmbedding.PairTube
