/-
The column of space over the pillow.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowRegular
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The column over the pillow

One chart of the inside of the pillow ball holds the pillow and the segment of the vertical
through the barycentre of the face on which it stands.  Its third coordinate is the vertical up
to a reparametrisation.  At a fixed height it is affine, up to a shear on the left that leaves
the loop round the third foot in the plane of the centres.  The coefficients depend on the height
through the coordinate `4 * |w| / thin - 1` of the model only and are constant near the plane and
near the ends, so that both cells of the pillow are seen alike.

## Main results

* `DefectTQFT.Pillow.columnChart_isSpaceChart`: it is a chart of space.
* `DefectTQFT.Pillow.mapsTo_columnChart`: it lands inside the ball.
-/

open Set Function RibbonGraphB
open scoped ContDiff Topology Manifold
open LatticeConjectures.Skein (IsSpaceChart IsPositiveMap)

noncomputable section

namespace DefectTQFT.Pillow

/-! ### A smooth positive part -/

/-- A smooth positive part with slope in `[0, 1]`, exact up to a constant from `δ` on. -/
def softPart (δ u : ℝ) : ℝ :=
  δ * ∫ x in (0 : ℝ)..u / δ, Real.smoothTransition x

theorem hasDerivAt_softPart {δ : ℝ} (hδ : δ ≠ 0) (u : ℝ) :
    HasDerivAt (softPart δ) (Real.smoothTransition (u / δ)) u := by
  have hc : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have h := ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (u / δ))
    (hc.stronglyMeasurableAtFilter MeasureTheory.volume _) hc.continuousAt).comp u
      ((hasDerivAt_id u).div_const δ)).const_mul δ
  exact h.congr_deriv (by simp; field_simp)

theorem contDiff_softPart {δ : ℝ} (hδ : δ ≠ 0) : ContDiff ℝ ∞ (softPart δ) :=
  contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_softPart hδ u).differentiableAt, by
    rw [show deriv (softPart δ) = fun u => Real.smoothTransition (u / δ) from
      funext fun u => (hasDerivAt_softPart hδ u).deriv]
    exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)⟩

theorem softPart_of_nonpos {δ u : ℝ} (hδ : 0 < δ) (h : u ≤ 0) : softPart δ u = 0 := by
  rw [softPart, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
    rw [uIcc_of_ge (div_nonpos_of_nonpos_of_nonneg h hδ.le)] at hx
    exact Real.smoothTransition.zero_of_nonpos hx.2]
  simp

theorem sub_le_softPart {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : u - δ ≤ softPart δ u ∧
    softPart δ u ≤ max u 0 := by
  rcases le_or_gt u 0 with h | h
  · rw [softPart_of_nonpos hδ h]
    exact ⟨by linarith, le_max_right _ _⟩
  · have hc := Real.smoothTransition.continuous
    have hu : 0 ≤ u / δ := by positivity
    have h1 : ∫ x in (0 : ℝ)..u / δ, Real.smoothTransition x ≤ u / δ := by
      simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (g := fun _ => (1 : ℝ)) hu (hc.intervalIntegrable 0 (u / δ))
        intervalIntegrable_const fun x _ => Real.smoothTransition.le_one x
    have h0 : u / δ - 1 ≤ ∫ x in (0 : ℝ)..u / δ, Real.smoothTransition x := by
      rcases le_or_gt (u / δ) 1 with hle | hgt
      · linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
          (f := Real.smoothTransition) hu fun x _ =>
          Real.smoothTransition.nonneg x]
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
          (hc.intervalIntegrable 1 (u / δ)), intervalIntegral.integral_congr
          (a := 1) (b := u / δ) (g := fun _ => (1 : ℝ)) fun x hx => by
            rw [uIcc_of_le hgt.le] at hx
            exact Real.smoothTransition.one_of_one_le hx.1]
        simpa using intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
          (f := Real.smoothTransition)
          (zero_le_one' ℝ) fun x _ => Real.smoothTransition.nonneg x
    have e : δ * (u / δ) = u := by field_simp
    constructor
    · have := mul_le_mul_of_nonneg_left h0 hδ.le
      rw [mul_sub, e, mul_one] at this
      exact this
    · have := mul_le_mul_of_nonneg_left h1 hδ.le
      rw [e] at this
      exact this.trans (le_max_left _ _)

theorem softPart_of_le {δ u : ℝ} (hδ : 0 < δ) (h : δ ≤ u) :
    softPart δ u = u - δ + softPart δ δ := by
  have hc := Real.smoothTransition.continuous
  have hd : 1 ≤ u / δ := (le_div_iff₀ hδ).2 (by linarith)
  rw [softPart, softPart, div_self hδ.ne',
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 (u / δ)), intervalIntegral.integral_congr
      (a := 1) (b := u / δ) (g := fun _ => (1 : ℝ)) fun x hx => by
        rw [uIcc_of_le hd] at hx
        exact Real.smoothTransition.one_of_one_le hx.1]
  simp
  field_simp
  ring

/-! ### The coefficients at a height of the model -/

/-- The width of the corners of the clamped offset. -/
def corner : ℝ :=
  1 / 10000

/-- The horizontal offset: the height itself from `-1 / 4` to `1 / 5`, constant beyond. -/
def offset (z : ℝ) : ℝ :=
  z + softPart corner (-1 / 4 - z) - softPart corner (z - 1 / 5)

/-- The shear that separates the two lower feet. -/
def skew (z : ℝ) : ℝ :=
  1 - smoothStep (3 / 40) (9 / 100) z

/-- The share of the horizontal coordinate in the depth: `1 / 2` at the coupons, where it makes
them flat. -/
def slant (z : ℝ) : ℝ :=
  2 / 5 + 1 / 10 * smoothStep (-9 / 100) (-3 / 50) z - 1 / 2 * smoothStep (3 / 50) (3 / 40) z

/-- The left edge. -/
def leftEdge (z : ℝ) : ℝ :=
  -459 / 500 + (459 / 500 - 77 / 100) * smoothStep (-9 / 100) (-3 / 50) z +
    (77 / 100 - 31 / 50) * smoothStep (3 / 50) (3 / 40) z

/-- The right edge. -/
def rightEdge (z : ℝ) : ℝ :=
  21 / 50 + 1 / 100 * smoothStep (-9 / 100) (-3 / 50) z -
    (43 / 100 - 2003 / 10000) * smoothStep (3 / 50) (3 / 40) z

/-- Half the depth of the column. -/
def halfDepth (z : ℝ) : ℝ :=
  59 / 250 - (59 / 250 - 2 / 25) * smoothStep (-1 / 5) (-19 / 100) z

/-- The cut-off on the left, where the loop runs. -/
def besideLoop (v : ℝ) : ℝ :=
  smoothStep (-11 / 20) (-1 / 2) v

theorem offset_eq {z : ℝ} (h₀ : -1 / 4 ≤ z) (h₁ : z ≤ 1 / 5) : offset z = z := by
  rw [offset, softPart_of_nonpos (by norm_num [corner]) (by linarith),
    softPart_of_nonpos (by norm_num [corner]) (by linarith)]
  ring

/-- The offset below. -/
def offsetLow : ℝ :=
  -1 / 4 - corner + softPart corner corner

/-- The offset above. -/
def offsetHigh : ℝ :=
  1 / 5 + corner - softPart corner corner

theorem offset_of_le {z : ℝ} (h : z ≤ -1 / 4 - corner) : offset z = offsetLow := by
  have hc : (0 : ℝ) < corner := by norm_num [corner]
  rw [offset, softPart_of_nonpos hc (u := z - 1 / 5) (by linarith),
    softPart_of_le hc (by linarith), offsetLow]
  ring

theorem offset_of_ge {z : ℝ} (h : 1 / 5 + corner ≤ z) : offset z = offsetHigh := by
  have hc : (0 : ℝ) < corner := by norm_num [corner]
  rw [offset, softPart_of_nonpos hc (u := -1 / 4 - z) (by linarith),
    softPart_of_le hc (u := z - 1 / 5) (by linarith), offsetHigh]
  ring

theorem deriv_offset (z : ℝ) : deriv offset z ∈ Icc (0 : ℝ) 1 := by
  have hc : (0 : ℝ) < corner := by norm_num [corner]
  have h : HasDerivAt offset _ z :=
    ((hasDerivAt_id z).add ((hasDerivAt_softPart hc.ne' _).comp z
      ((hasDerivAt_id z).const_sub (-1 / 4 : ℝ)))).sub
      ((hasDerivAt_softPart hc.ne' _).comp z ((hasDerivAt_id z).sub_const (1 / 5 : ℝ)))
  rw [h.deriv]
  simp only [id]
  rcases le_or_gt z (-1 / 4) with hz | hz
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show z - 1 / 5 ≤ 0 by linarith) hc.le)]
    constructor <;> linarith [Real.smoothTransition.nonneg ((-1 / 4 - z) / corner),
      Real.smoothTransition.le_one ((-1 / 4 - z) / corner)]
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show -1 / 4 - z ≤ 0 by linarith) hc.le)]
    constructor <;> linarith [Real.smoothTransition.nonneg ((z - 1 / 5) / corner),
      Real.smoothTransition.le_one ((z - 1 / 5) / corner)]

theorem offset_bounds (z : ℝ) : min z (1 / 5) ≤ offset z ∧ offset z ≤ max z (-1 / 4) ∧
    -1 / 4 - corner ≤ offset z ∧ offset z ≤ 1 / 5 + corner := by
  have hc : (0 : ℝ) < corner := by norm_num [corner]
  have h0 := sub_le_softPart hc (-1 / 4 - z)
  have h1 := sub_le_softPart hc (z - 1 / 5)
  simp only [offset]
  rcases le_or_gt z (-1 / 4) with hz | hz
  · rw [softPart_of_nonpos hc (u := z - 1 / 5) (by linarith), min_eq_left (by linarith),
      max_eq_right hz]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ -1 / 4 - z)] at h0
    have := softPart_of_nonpos hc (u := 0) le_rfl
    have hm : 0 ≤ softPart corner (-1 / 4 - z) := by
      refine mul_nonneg hc.le (intervalIntegral.integral_nonneg ?_ fun x _ =>
        Real.smoothTransition.nonneg x)
      exact div_nonneg (by linarith) hc.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2]
  · rw [softPart_of_nonpos hc (u := -1 / 4 - z) (by linarith), max_eq_left hz.le]
    rcases le_or_gt z (1 / 5) with hz' | hz'
    · rw [softPart_of_nonpos hc (u := z - 1 / 5) (by linarith), min_eq_left hz']
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ z - 1 / 5)] at h1
      rw [min_eq_right hz'.le]
      have hm : 0 ≤ softPart corner (z - 1 / 5) := by
        refine mul_nonneg hc.le (intervalIntegral.integral_nonneg ?_ fun x _ =>
          Real.smoothTransition.nonneg x)
        exact div_nonneg (by linarith) hc.le
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2]

theorem leftEdge_lt_rightEdge (z : ℝ) : leftEdge z < rightEdge z := by
  have a₀ := smoothStep_nonneg (-9 / 100) (-3 / 50) z
  have a₁ := smoothStep_le_one (-9 / 100) (-3 / 50) z
  have b₀ := smoothStep_nonneg (3 / 50) (3 / 40) z
  have b₁ := smoothStep_le_one (3 / 50) (3 / 40) z
  simp only [leftEdge, rightEdge]
  linarith

theorem halfDepth_mem (z : ℝ) : halfDepth z ∈ Icc (2 / 25 : ℝ) (59 / 250) := by
  have a₀ := smoothStep_nonneg (-1 / 5) (-19 / 100) z
  have a₁ := smoothStep_le_one (-1 / 5) (-19 / 100) z
  simp only [halfDepth]
  constructor <;> linarith

/-! ### The chart -/

/-- The height in the model of the top and bottom of the cube, as a part of the flattened
height. -/
def cubeLevel : ℝ :=
  3318 / 10000

/-- The flattened height, with a sign, at a height of the column: affine up to the top of the cube
and bent back above it to stay below the roof. -/
def profile (t : ℝ) : ℝ :=
  2 * cubeLevel * (t - 1 / 2) - 2 * cubeLevel * (1 - 1 / 2000) * softPart (1 / 2000) (t - 1)

theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
    (contDiff_const.mul ((contDiff_softPart (by norm_num)).comp
      (contDiff_id.sub contDiff_const)))

theorem profile_of_le {t : ℝ} (h : t ≤ 1) : profile t = 2 * cubeLevel * (t - 1 / 2) := by
  rw [profile, softPart_of_nonpos (by norm_num) (by linarith)]
  ring

theorem deriv_profile_pos (t : ℝ) : 0 < deriv profile t := by
  have h : HasDerivAt profile _ t :=
    (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (2 * cubeLevel)).sub
      (((hasDerivAt_softPart (δ := 1 / 2000) (by norm_num) _).comp t
        ((hasDerivAt_id t).sub_const (1 : ℝ))).const_mul (2 * cubeLevel * (1 - 1 / 2000)))
  rw [h.deriv]
  simp only [id, mul_one, cubeLevel]
  linarith [Real.smoothTransition.le_one ((t - 1) / (1 / 2000))]

theorem strictMono_profile : StrictMono profile :=
  strictMono_of_deriv_pos deriv_profile_pos

theorem profile_lt {t : ℝ} (h : t < 9 / 4) : profile t < 333 / 1000 := by
  refine (strictMono_profile h).trans_le ?_
  have := (sub_le_softPart (δ := 1 / 2000) (by norm_num) (9 / 4 - 1)).1
  simp only [profile, cubeLevel]
  linarith

/-- The height in the model at a height of the column. -/
def modelHeight (t : ℝ) : ℝ :=
  4 * |profile t| - 1

/-- The point of the ball at a point `(x, y, t)` of the column: `x` the depth, `y` the place
across, `t` the height. -/
def columnChart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let z := modelHeight p.2.2
  let u := leftEdge z + p.2.1 * (rightEdge z - leftEdge z)
  let a := (2 * p.1 - 1) * halfDepth z - slant z * besideLoop (u - offset z) * u
  (a, u - offset z + skew z * a, thin * profile p.2.2)

/-- The domain of the chart: a neighbourhood of the column. -/
def columnDomain : Set (ℝ × ℝ × ℝ) :=
  Ioo (-1 / 100000) (100001 / 100000) ×ˢ Ioo (-1 / 100000) (100001 / 100000) ×ˢ
    Ioo (-5 / 4) (9 / 4)

theorem column_subset_columnDomain : DGGPR.Spanning.column ⊆ columnDomain := by
  rintro ⟨x, y, t⟩ ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, ht, ht'⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem contDiff_offset : ContDiff ℝ ∞ offset :=
  (contDiff_id.add ((contDiff_softPart (by norm_num [corner])).comp
    (contDiff_const.sub contDiff_id))).sub
    ((contDiff_softPart (by norm_num [corner])).comp (contDiff_id.sub contDiff_const))

theorem contDiff_skew : ContDiff ℝ ∞ skew :=
  contDiff_const.sub (contDiff_smoothStep _ _)

theorem contDiff_slant : ContDiff ℝ ∞ slant :=
  (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).sub
    (contDiff_const.mul (contDiff_smoothStep _ _))

theorem contDiff_leftEdge : ContDiff ℝ ∞ leftEdge :=
  (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).add
    (contDiff_const.mul (contDiff_smoothStep _ _))

theorem contDiff_rightEdge : ContDiff ℝ ∞ rightEdge :=
  (contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))).sub
    (contDiff_const.mul (contDiff_smoothStep _ _))

theorem contDiff_halfDepth : ContDiff ℝ ∞ halfDepth :=
  contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _))

/-- A smooth function that is constant below `-9 / 10` is smooth in the height. -/
theorem contDiff_comp_modelHeight {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (hc : ∀ z ≤ (-9 / 10 : ℝ), f z = c) : ContDiff ℝ ∞ fun t => f (modelHeight t) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne (profile t) 0 with h | h
  · have hev : ∀ᶠ s in 𝓝 t, |profile s| < 1 / 40 :=
      contDiff_profile.continuous.abs.continuousAt.eventually
        (eventually_lt_nhds (by simp only [h, abs_zero]; norm_num))
    refine contDiffAt_const (c := c) |>.congr_of_eventuallyEq (hev.mono fun s hs => ?_)
    exact hc _ (by simp only [modelHeight]; linarith)
  · exact hf.contDiffAt.comp t
      (((contDiff_abs_at h).comp t contDiff_profile.contDiffAt).const_smul (4 : ℝ) |>.sub
        contDiffAt_const)
where
  contDiff_abs_at {x : ℝ} (h : x ≠ 0) : ContDiffAt ℝ ∞ (fun y : ℝ => |y|) x :=
    contDiffAt_abs h

theorem contDiff_offset_height : ContDiff ℝ ∞ fun t => offset (modelHeight t) :=
  contDiff_comp_modelHeight contDiff_offset fun _ hz =>
    offset_of_le (by norm_num [corner]; linarith)

theorem contDiff_skew_height : ContDiff ℝ ∞ fun t => skew (modelHeight t) :=
  contDiff_comp_modelHeight contDiff_skew (c := 1) fun _ hz => by
    rw [skew, smoothStep_of_le (by norm_num) (by linarith), sub_zero]

theorem contDiff_slant_height : ContDiff ℝ ∞ fun t => slant (modelHeight t) :=
  contDiff_comp_modelHeight contDiff_slant (c := 2 / 5) fun _ hz => by
    rw [slant, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    ring

theorem contDiff_leftEdge_height : ContDiff ℝ ∞ fun t => leftEdge (modelHeight t) :=
  contDiff_comp_modelHeight contDiff_leftEdge (c := -459 / 500) fun _ hz => by
    rw [leftEdge, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    ring

theorem contDiff_rightEdge_height : ContDiff ℝ ∞ fun t => rightEdge (modelHeight t) :=
  contDiff_comp_modelHeight contDiff_rightEdge (c := 21 / 50) fun _ hz => by
    rw [rightEdge, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    ring

theorem contDiff_halfDepth_height : ContDiff ℝ ∞ fun t => halfDepth (modelHeight t) :=
  contDiff_comp_modelHeight contDiff_halfDepth (c := 59 / 250) fun _ hz => by
    rw [halfDepth, smoothStep_of_le (by norm_num) (by linarith)]
    ring

theorem contDiff_columnChart : ContDiff ℝ ∞ columnChart := by
  unfold columnChart besideLoop
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hu := (contDiff_leftEdge_height.comp ht).add
    (hy.mul ((contDiff_rightEdge_height.comp ht).sub (contDiff_leftEdge_height.comp ht)))
  have hv := hu.sub (contDiff_offset_height.comp ht)
  have ha := (((contDiff_const (c := (2 : ℝ))).mul contDiff_fst).sub
      (contDiff_const (c := (1 : ℝ)))).mul (contDiff_halfDepth_height.comp ht) |>.sub
    (((contDiff_slant_height.comp ht).mul
      ((contDiff_smoothStep (-11 / 20) (-1 / 2)).comp hv)).mul hu)
  exact ha.prodMk ((hv.add ((contDiff_skew_height.comp ht).mul ha)).prodMk
    (contDiff_const.mul (contDiff_profile.comp ht)))

theorem det_columnChart (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ columnChart p (1, 0, 0)) (fderiv ℝ columnChart p (0, 1, 0))
      (fderiv ℝ columnChart p (0, 0, 1)) := by
  obtain ⟨x, y, t⟩ := p
  have hd := (contDiff_columnChart.differentiable (by simp) (x, y, t)).hasFDerivAt
  have h3 : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ × ℝ => (columnChart q).2.2)
      ((thin * deriv profile q.2.2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := fun q => by
    have := ((contDiff_profile.differentiable (by simp) q.2.2).hasDerivAt.comp_hasFDerivAt q
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (𝕜 := ℝ)
        (p := q)))).const_mul thin
    rw [mul_smul]
    exact this
  have hthird : ∀ v : ℝ × ℝ × ℝ, (fderiv ℝ columnChart (x, y, t) v).2.2 =
      thin * deriv profile t * v.2.2 := fun v => by
    have e := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (columnChart (x, y, t)).2)).comp (x, y, t)
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := columnChart (x, y, t))).comp (x, y, t) hd)).unique
        (h3 (x, y, t))
    exact DFunLike.congr_fun e v
  set z := modelHeight t
  set W := rightEdge z - leftEdge z
  have hline : HasDerivAt (fun s : ℝ => columnChart (x + s, y, t))
      (2 * halfDepth z, skew z * (2 * halfDepth z), 0) 0 := by
    have e : (fun s : ℝ => columnChart (x + s, y, t)) = fun s =>
        s • ((2 * halfDepth z, skew z * (2 * halfDepth z), 0) : ℝ × ℝ × ℝ) +
          columnChart (x, y, t) := by
      funext s
      simp only [columnChart, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, z]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by simp))
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((2 * halfDepth z, skew z * (2 * halfDepth z), 0) : ℝ × ℝ × ℝ)).add_const
        (columnChart (x, y, t))
  have hx : fderiv ℝ columnChart (x, y, t) (1, 0, 0) =
      (2 * halfDepth z, skew z * (2 * halfDepth z), 0) := by
    refine HasDerivAt.unique ?_ hline
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).const_add x).prodMk ((hasDerivAt_const (0 : ℝ) y).prodMk
        (hasDerivAt_const (0 : ℝ) t))) (by simp)
  obtain ⟨α, hα⟩ : ∃ α, HasDerivAt (fun s : ℝ => (columnChart (x, y + s, t)).1) α 0 :=
    ⟨_, ((contDiff_fst.comp (contDiff_columnChart.comp (contDiff_const.prodMk
      ((contDiff_const.add contDiff_id).prodMk contDiff_const)))).differentiable
        (by simp) 0).hasDerivAt⟩
  have hy : fderiv ℝ columnChart (x, y, t) (0, 1, 0) = (α, W + skew z * α, 0) := by
    refine HasDerivAt.unique (f := fun s : ℝ => columnChart (x, y + s, t)) ?_
      (hα.prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) (thin * profile t))))
    · exact hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) x).prodMk
        (((hasDerivAt_id (0 : ℝ)).const_add y).prodMk (hasDerivAt_const (0 : ℝ) t))) (by simp)
    · have hu : HasDerivAt (fun s : ℝ => leftEdge z + (y + s) * W - offset z) W 0 :=
        (((((hasDerivAt_id (0 : ℝ)).const_add y).mul_const W).const_add _).sub_const
          _).congr_deriv (one_mul W)
      exact hu.add (hα.const_mul (skew z))
  rw [hx, hy]
  have h := hthird (0, 0, 1)
  simp only [det3]
  rw [h]
  have hW : 0 < W := sub_pos.2 (leftEdge_lt_rightEdge z)
  have hD := (halfDepth_mem z).1
  have := mul_pos (mul_pos hW (show 0 < halfDepth z by linarith))
    (mul_pos (show (0 : ℝ) < thin by norm_num [thin]) (deriv_profile_pos t))
  nlinarith

theorem injective_columnChart : Function.Injective columnChart := by
  rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ e
  simp only [columnChart, Prod.mk.injEq] at e
  obtain ⟨ea, eb, ew⟩ := e
  obtain rfl : t = t' :=
    strictMono_profile.injective (mul_left_cancel₀ (by norm_num [thin]) ew)
  rw [ea] at eb
  obtain rfl : y = y' := mul_right_cancel₀ (sub_pos.2 (leftEdge_lt_rightEdge _)).ne'
    (by linarith [eb])
  have : (2 * x - 1) * halfDepth (modelHeight t) = (2 * x' - 1) * halfDepth (modelHeight t) := by
    linarith
  have hne : halfDepth (modelHeight t) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (halfDepth_mem _).1)
  have := mul_right_cancel₀ hne this
  exact Prod.ext (by linarith) rfl

/-! ### Inside the ball -/

theorem roof_floor_eq {p : ℝ × ℝ} (h₀ : -97 / 100 ≤ p.2)
    (h₁ : 1 / 50 + |p.1| ≤ (2 - p.2) / 3) :
    p ∈ triangle ∧ ∑ i, Flatten.planeExcess p i < 1 ∧ roof p = thin * ((2 - p.2) / 6) ∧
      floor p ≤ -1 / 100 := by
  obtain ⟨hl, hr⟩ := abs_le.1 (le_sub_iff_add_le'.2 h₁)
  set t : Fin 4 → ℝ := ![((2 - p.2) / 3 + p.1) / 2, (1 + p.2) / 3,
    ((2 - p.2) / 3 - p.1) / 2, 0] with hdef
  have ht : t ∈ topFace :=
    ⟨⟨fun i => by fin_cases i <;> simp [t] <;> linarith, by simp [t, Fin.sum_univ_four]; ring⟩,
      rfl⟩
  have hm : 1 / 100 ≤ Flatten.least (Flatten.face t) := by
    simp only [Flatten.least, Flatten.face, comp_apply, t]
    refine le_min ?_ (le_min ?_ ?_) <;> simp <;> linarith
  have h0 : 1 / 100 ≤ t (Fin.castSucc (0 : Fin 3)) := hm.trans (Flatten.least_le _ 0)
  have hw := Flatten.footWeight_eq_one hm
  have hg : Flatten.ground t = p := by
    rw [Flatten.ground, Flatten.footShift_eq_zero hm,
      Flatten.spread_zero (Flatten.least_excess _)]
    refine Prod.ext ?_ ?_ <;>
      simp only [Flatten.planePoint, Flatten.excess] <;>
      simp [Flatten.face, t] <;> ring
  have hh : Flatten.height t = (2 - p.2) / 6 := by
    rw [Flatten.height, Flatten.level, hw]
    simp only [Flatten.excess]
    simp [Flatten.face, t]
    ring
  have hs : ∑ i, Flatten.planeExcess p i < 1 := by
    rw [← hg, Flatten.ground, Flatten.footShift_eq_zero hm,
      Flatten.spread_zero (Flatten.least_excess _), Flatten.planeExcess_planePoint]
    simp only [Fin.sum_univ_three]
    have hle := Flatten.least_excess (Flatten.face t)
    simp only [Flatten.excess] at hle ⊢
    rw [hle]
    have hface : Flatten.face t 0 + Flatten.face t 1 + Flatten.face t 2 = 1 := by
      simp [Flatten.face, t]
      ring
    linarith
  refine ⟨hs.le, hs, ?_, ?_⟩
  · rw [roof, ← hg, topPoint_ground ht, hh, hg]
  · rw [floor, ← hg, topPoint_ground ht]
    linarith

theorem mem_interior_space {x : ℝ × ℝ × ℝ} (h₀ : -97 / 100 ≤ x.2.1)
    (h₁ : 1 / 50 + |x.1| ≤ (2 - x.2.1) / 3) (h₂ : -1 / 100 < x.2.2)
    (h₃ : x.2.2 < thin * ((2 - x.2.1) / 6)) : x ∈ interior space := by
  obtain ⟨hp, hs, hr, hf⟩ := roof_floor_eq (p := (x.1, x.2.1)) h₀ h₁
  have hx : x ∈ space := mem_space_iff.2 ⟨hp, by linarith, by linarith [hr]⟩
  by_contra hi
  have hfr : x ∈ frontier space :=
    ⟨subset_closure hx, hi⟩
  rcases (mem_frontier_iff hx hs).1 hfr with e | e
  · rw [hr] at e
    linarith
  · linarith

/-- The bounds that put the point of the first two coordinates `a` and `b` and of the flattened
height `g` inside the ball. -/
def IsRoomy (a b g : ℝ) : Prop :=
  -97 / 100 ≤ b ∧ 1 / 50 + a ≤ (2 - b) / 3 ∧ 1 / 50 - a ≤ (2 - b) / 3 ∧
    (0 ≤ g → g < (2 - b) / 6)

theorem isRoomy_lower {z c u d τ g : ℝ} (hz : z ≤ -19 / 100) (hg : 0 ≤ g → g = (1 + z) / 4)
    (hc : z ≤ c ∧ -2501 / 10000 ≤ c ∧ c ≤ -19 / 100)
    (hu : -918025 / 1000000 ≤ u ∧ u ≤ 420025 / 1000000)
    (hd : -23601 / 100000 ≤ d ∧ d ≤ 23601 / 100000) (hτ : 0 ≤ τ ∧ τ ≤ 1)
    (hτu : 0 ≤ u → τ = 1) (hτl : τ = 0 ∨ -81 / 100 ≤ u) :
    IsRoomy (d - 2 / 5 * τ * u) (u - c + 1 * (d - 2 / 5 * τ * u)) g := by
  rcases le_or_gt 0 u with h | h
  · rw [hτu h]
    refine ⟨?_, ?_, ?_, fun h' => ?_⟩
    all_goals first | linarith | (rw [hg h']; linarith)
  · have hm : u ≤ τ * u ∧ τ * u ≤ 0 :=
      ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hτ.1 h.le⟩
    rw [mul_assoc]
    have key : -81 / 100 ≤ τ * u := by
      rcases hτl with e | e
      · rw [e]; norm_num
      · linarith [hm.1]
    have key' : u - 8 / 5 * (τ * u) ≤ 1 / 2 := by
      rcases hτl with e | e
      · rw [e]; linarith
      · linarith [hm.1]
    refine ⟨?_, ?_, ?_, fun h' => ?_⟩
    all_goals first | linarith [hm.1, hm.2] | (rw [hg h']; linarith [hm.1, hm.2])

theorem isRoomy_middle {z u d m γ g : ℝ} (hz : -19 / 100 ≤ z ∧ z ≤ 3 / 40)
    (hg : 0 ≤ g → g = (1 + z) / 4) (hu : -92 / 100 ≤ u ∧ u ≤ 44 / 100)
    (hlow : -889 / 1000 ≤ u - z) (hd : -801 / 10000 ≤ d ∧ d ≤ 801 / 10000)
    (hγ : 0 ≤ γ ∧ γ ≤ 1 / 2) (hm₀ : 0 ≤ u → m = γ * u) (hm₁ : u < 0 → γ * u ≤ m ∧ m ≤ 0)
    (hhigh : 0 ≤ u → (1 - γ) * u ≤ 13 / 50) :
    IsRoomy (d - m) (u - z + 1 * (d - m)) g := by
  rcases le_or_gt 0 u with h | h
  · have := hhigh h
    have := mul_nonneg hγ.1 h
    have := mul_le_mul_of_nonneg_right hγ.2 h
    rw [hm₀ h]
    refine ⟨?_, ?_, ?_, fun h' => ?_⟩
    all_goals first | linarith | (rw [hg h']; linarith)
  · obtain ⟨h₀, h₁⟩ := hm₁ h
    have := mul_le_mul_of_nonpos_right hγ.2 h.le
    refine ⟨?_, ?_, ?_, fun h' => ?_⟩
    all_goals first | linarith | (rw [hg h']; linarith)

theorem isRoomy_upper {z c u d e g : ℝ} (hz : 3 / 40 ≤ z) (hg : 0 ≤ g → g = (1 + z) / 4)
    (hg' : g < 333 / 1000) (hc : min z (1 / 5) ≤ c ∧ c ≤ 2001 / 10000)
    (hu : -62003 / 100000 ≤ u ∧ u ≤ 20032 / 100000)
    (hd : -801 / 10000 ≤ d ∧ d ≤ 801 / 10000) (he : -801 / 10000 ≤ e ∧ e ≤ 801 / 10000)
    (he' : 9 / 100 ≤ z → e = 0) : IsRoomy d (u - c + e) g := by
  have hc' : 3 / 40 ≤ c := (le_min hz (by norm_num)).trans hc.1
  refine ⟨by linarith, by linarith, by linarith, fun h => ?_⟩
  rcases le_or_gt z (9 / 100) with h₁ | h₁
  · rw [min_eq_left (by linarith)] at hc
    rw [hg h]
    linarith
  · rw [he' h₁.le]
    rcases le_or_gt z (1 / 5) with h₂ | h₂
    · rw [min_eq_left h₂] at hc
      rw [hg h]
      linarith
    · rw [min_eq_right h₂.le] at hc
      linarith

theorem middle_edges {z u s r : ℝ} (hz : z ≤ 3 / 40) (hs : 0 ≤ s ∧ s ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hcase : z ≤ -3 / 50 ∧ r = 0 ∨ s = 1 ∧ (z ≤ 3 / 50 → r = 0))
    (hu₀ : -459 / 500 + (459 / 500 - 77 / 100) * s + (77 / 100 - 31 / 50) * r - 1 / 50000 ≤ u)
    (hu₁ : u ≤ 21 / 50 + 1 / 100 * s - (43 / 100 - 2003 / 10000) * r + 1 / 50000) :
    (0 ≤ 2 / 5 + 1 / 10 * s - 1 / 2 * r ∧ 2 / 5 + 1 / 10 * s - 1 / 2 * r ≤ 1 / 2) ∧
      (-92 / 100 ≤ u ∧ u ≤ 44 / 100) ∧ -889 / 1000 ≤ u - z ∧
      (0 ≤ u → (1 - (2 / 5 + 1 / 10 * s - 1 / 2 * r)) * u ≤ 13 / 50) := by
  rcases hcase with ⟨hz', rfl⟩ | ⟨rfl, hz'⟩
  · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, fun h => ?_⟩
    have := mul_nonneg hs.1 h
    linarith
  · refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, fun h => ?_⟩
    · rcases le_or_gt z (3 / 50) with h | h
      · linarith [hz' h]
      · linarith
    · have := mul_le_mul_of_nonneg_left hu₁ (show 0 ≤ (1 + r) / 2 by linarith)
      nlinarith [sq_nonneg (r - 435 / 1000)]

theorem isRoomy_columnChart {x y t : ℝ} (h : (x, y, t) ∈ columnDomain) :
    IsRoomy (columnChart (x, y, t)).1 (columnChart (x, y, t)).2.1 (profile t) := by
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, -, ht'⟩ := h
  dsimp only at hx hx' hy hy' ht'
  simp only [columnChart]
  set z := modelHeight t with hzdef
  set u := leftEdge z + y * (rightEdge z - leftEdge z)
  set d := (2 * x - 1) * halfDepth z
  have hzm : -1 ≤ z := by simp only [hzdef, modelHeight]; linarith [abs_nonneg (profile t)]
  have hgz : 0 ≤ profile t → profile t = (1 + z) / 4 := fun h => by
    simp only [hzdef, modelHeight, abs_of_nonneg h]
    ring
  have hD := halfDepth_mem z
  have hd : -(halfDepth z * (100002 / 100000)) ≤ d ∧ d ≤ halfDepth z * (100002 / 100000) := by
    constructor <;> simp only [d] <;> nlinarith [hD.1]
  have hW : rightEdge z - leftEdge z ≤ 2 ∧ 0 < rightEdge z - leftEdge z := by
    refine ⟨?_, sub_pos.2 (leftEdge_lt_rightEdge z)⟩
    simp only [leftEdge, rightEdge]
    linarith [smoothStep_nonneg (3 / 50) (3 / 40) z, smoothStep_le_one (-9 / 100) (-3 / 50) z,
      smoothStep_nonneg (-9 / 100) (-3 / 50) z]
  have hu : leftEdge z - 1 / 50000 ≤ u ∧ u ≤ rightEdge z + 1 / 50000 := by
    constructor <;> simp only [u] <;> nlinarith [hW.1, hW.2]
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := offset_bounds z
  have hcorner : corner = 1 / 10000 := rfl
  set τ := besideLoop (u - offset z)
  have hτ : 0 ≤ τ ∧ τ ≤ 1 := ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hτu : 0 ≤ u → τ = 1 := fun h => smoothStep_of_ge (by norm_num) (by linarith)
  rcases le_or_gt z (-19 / 100) with c₁ | c₁
  · have e₁ := smoothStep_of_le (a := -9 / 100) (b := -3 / 50) (t := z) (by norm_num) (by linarith)
    have e₂ := smoothStep_of_le (a := 3 / 50) (b := 3 / 40) (t := z) (by norm_num) (by linarith)
    have e₃ := smoothStep_of_le (a := 3 / 40) (b := 9 / 100) (t := z) (by norm_num) (by linarith)
    simp only [leftEdge, rightEdge, e₁, e₂] at hu
    rw [show slant z = 2 / 5 by simp [slant, e₁, e₂], show skew z = 1 by simp [skew, e₃]]
    rw [min_eq_left (by linarith : z ≤ 1 / 5)] at hc₀
    have hc₄ : offset z ≤ -19 / 100 := hc₁.trans (max_le c₁ (by norm_num))
    refine isRoomy_lower c₁ hgz ⟨hc₀, by linarith only [hc₂, hcorner], hc₄⟩
      ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
      ⟨by linarith only [hd.1, hD.2], by linarith only [hd.2, hD.2]⟩ hτ hτu ?_
    rcases le_or_gt (u - offset z) (-11 / 20) with h | h
    · exact Or.inl (smoothStep_of_le (by norm_num) h)
    · exact Or.inr (by linarith only [h, hc₂, hcorner])
  · have hE : halfDepth z = 2 / 25 := by
      rw [halfDepth, smoothStep_of_ge (by norm_num) c₁.le]
      ring
    rw [hE] at hd
    rcases le_or_gt z (3 / 40) with c₂ | c₂
    · rw [show skew z = 1 by simp [skew, smoothStep_of_le (a := 3 / 40) (b := 9 / 100)
        (by norm_num) c₂], offset_eq (by linarith) (by linarith)]
      set s := smoothStep (-9 / 100) (-3 / 50) z with hs
      set r := smoothStep (3 / 50) (3 / 40) z with hr
      have hs₀ : 0 ≤ s ∧ s ≤ 1 := ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
      have hr₀ : 0 ≤ r ∧ r ≤ 1 := ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
      simp only [leftEdge, rightEdge, ← hs, ← hr] at hu
      have hcase : z ≤ -3 / 50 ∧ r = 0 ∨ s = 1 ∧ (z ≤ 3 / 50 → r = 0) := by
        rcases le_or_gt z (-3 / 50) with h | h
        · exact Or.inl ⟨h, smoothStep_of_le (by norm_num) (by linarith)⟩
        · exact Or.inr ⟨smoothStep_of_ge (by norm_num) h.le,
            fun h' => smoothStep_of_le (by norm_num) h'⟩
      obtain ⟨hγ₀, hu', hlow, hhigh⟩ := middle_edges c₂ hs₀ hr₀ hcase hu.1 hu.2
      have hγ : slant z = 2 / 5 + 1 / 10 * s - 1 / 2 * r := rfl
      rw [← hγ] at hγ₀ hhigh
      refine isRoomy_middle (m := slant z * τ * u) ⟨c₁.le, c₂⟩ hgz hu' hlow
        ⟨by linarith only [hd.1], by linarith only [hd.2]⟩ hγ₀
        (fun h => by rw [hτu h, mul_one])
        (fun h => ⟨?_, ?_⟩) hhigh
      · nlinarith only [mul_nonneg (mul_nonneg hγ₀.1 (sub_nonneg.2 hτ.2)) (neg_nonneg.2 h.le)]
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ₀.1 hτ.1) h.le
    · have e₁ := smoothStep_of_ge (a := -9 / 100) (b := -3 / 50) (t := z) (by norm_num)
        (by linarith)
      have e₂ := smoothStep_of_ge (a := 3 / 50) (b := 3 / 40) (t := z) (by norm_num) c₂.le
      simp only [leftEdge, rightEdge, e₁, e₂] at hu
      rw [show slant z = 0 by simp [slant, e₁, e₂]; norm_num]
      simp only [zero_mul, sub_zero]
      have hk₀ : 0 ≤ skew z := sub_nonneg.2 (smoothStep_le_one _ _ _)
      have hk₁ : skew z ≤ 1 := sub_le_self _ (smoothStep_nonneg _ _ _)
      refine isRoomy_upper c₂.le hgz (profile_lt ht') ⟨hc₀, by linarith only [hc₃, hcorner]⟩
        ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
        ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
        ⟨by nlinarith only [hd.1, hd.2, hk₀, hk₁], by nlinarith only [hd.1, hd.2, hk₀, hk₁]⟩
        fun h => ?_
      rw [skew, smoothStep_of_ge (by norm_num) h, sub_self, zero_mul]

/-- **The column lies inside the ball.** -/
theorem mapsTo_columnChart : MapsTo columnChart columnDomain (interior space) := by
  rintro ⟨x, y, t⟩ h
  obtain ⟨hB, hA, hA', hR⟩ := isRoomy_columnChart h
  refine mem_interior_space hB ?_ ?_ ?_
  · rcases abs_choice (columnChart (x, y, t)).1 with e | e <;> rw [e] <;> linarith
  · have ht : -5 / 4 < t := h.2.2.1
    have h' : -5 / 4 < profile t := by
      refine lt_of_le_of_lt ?_ (strictMono_profile ht)
      rw [profile_of_le (by norm_num)]
      norm_num [cubeLevel]
    show -1 / 100 < thin * profile t
    norm_num [thin]
    linarith
  · show thin * profile t < thin * _
    refine mul_lt_mul_of_pos_left ?_ (by norm_num [thin])
    rcases le_or_gt 0 (profile t) with h' | h'
    · exact hR h'
    · linarith [hB, hA, hA']

/-- **The column is a chart of space.** -/
theorem columnChart_isSpaceChart :
    IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      columnChart columnDomain :=
  IsPositiveMap.isSpaceChart ⟨contDiff_columnChart.contDiffOn, injective_columnChart.injOn,
    fun p _ => det_columnChart p⟩ (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))

end DefectTQFT.Pillow

end
