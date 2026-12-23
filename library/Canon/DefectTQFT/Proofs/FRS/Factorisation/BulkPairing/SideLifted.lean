/-
Depth and framing of the loop of a side of the two-point sphere on its screen.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideOrder

/-!
# The depth and the framing of the loop of a side

Next to its coupons the loop lies in the plane of the centres. Its framing is in the half plane of
the depth on the columns; on the diameter, wherever it lies over the projected velocity, it points
to the front.

## Main results

* `DefectTQFT.FRS.SphereSketch.exists_sideFrame_eq`: the half plane on the columns.
* `DefectTQFT.FRS.SphereSketch.isLiftedBallLoop_side`: the conditions of a lifted loop.
-/

open Set Real Filter
open RibbonGraphB (openCube openSquare)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The time of the column at a place of the loop. -/
def columnTime (b above : Bool) (z : ℝ) : ℝ :=
  1 - (poleLevel b * z - 1) / outerRate b above

theorem outerLevel_columnTime (b above : Bool) (z : ℝ) :
    outerLevel b above (columnTime b above z) = poleRun b z := by
  have h := sub_pos.2 (column_start_lt b above)
  simp only [outerLevel, columnTime, outerRate, poleRun]
  field_simp [h.ne', scale_pos.ne']
  ring

theorem columnTime_mem {b above : Bool} {z : ℝ}
    (h : poleLevel b * z ∈ Icc (1 : ℝ) (1 + outerRate b above)) :
    columnTime b above z ∈ Icc (0 : ℝ) 1 := by
  have hr := outerRate_pos b above
  have h1 : (poleLevel b * z - 1) / outerRate b above ≤ 1 :=
    (div_le_one hr).2 (by linarith [h.2])
  have h2 : 0 ≤ (poleLevel b * z - 1) / outerRate b above := div_nonneg (by linarith [h.1]) hr.le
  constructor <;> simp only [columnTime] <;> linarith

theorem sideFrame_eq_outerFrame (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    sideFrame above z = outerFrame b above (columnTime b above z) := by
  rw [sideFrame_of_pole b above h, outerFrame, outerLevel_columnTime]

theorem deriv_sideCurve_column (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    deriv (sideCurve above) z =
      (-(2 * scale * poleLevel b)) • deriv (columnPoint b above) (poleRun b z) := by
  rw [(eventuallyEq_columnPoint b above h).deriv_eq]
  exact (((contDiff_columnPoint b above).differentiable (by simp) _).hasDerivAt.scomp z
    (hasDerivAt_poleRun b z)).deriv

/-- **On a column the framing is in the half plane of the depth.** -/
theorem exists_sideFrame_eq (b above : Bool) {z : ℝ}
    (h : poleLevel b * z ∈ Icc (1 : ℝ) (1 + outerRate b above)) :
    ∃ β > (0 : ℝ), ∃ γ : ℝ, sideFrame above z =
      β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + γ • deriv (sideCurve above) z := by
  obtain ⟨β, hβ, γ, e⟩ := exists_outerFrame_eq b above (columnTime_mem h)
  have hw : -(2 * scale * poleLevel b) ≠ 0 := by
    cases b <;> norm_num [poleLevel, scale]
  refine ⟨β, hβ, γ / -(2 * scale * poleLevel b), ?_⟩
  rw [sideFrame_eq_outerFrame b above h.1, e, outerLevel_columnTime,
    deriv_sideCurve_column b above h.1, smul_smul, div_mul_cancel₀ _ hw]

theorem deriv_screenCurve (above : Bool) (z : ℝ) :
    deriv (sideScreen above ∘ sideCurve above) z =
      fderiv ℝ (sideScreen above) (sideCurve above z) (deriv (sideCurve above) z) :=
  (((contDiff_sideScreen above).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
    ((contDiff_sideCurve above).differentiable (by simp) z).hasDerivAt).deriv

/-- The place across of a scaled velocity. -/
theorem depthCoord_smul_re_im (c : ℝ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord (c • T) ν).re = c ^ 2 * (depthCoord T ν).re ∧
      (depthCoord (c • T) ν).im = c * (depthCoord T ν).im := by
  simp only [re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ring

theorem deriv_screenCurve_snd_snd (above : Bool) (z : ℝ) :
    (deriv (sideScreen above ∘ sideCurve above) z).2.2 = deriv (curveHeight above) z / 300 := by
  have hd := ((contDiff_sideScreen above).comp (contDiff_sideCurve above)).differentiable
    (by simp) z
  have h1 : HasDerivAt (fun z => ((sideScreen above ∘ sideCurve above) z).2.2)
      (deriv (sideScreen above ∘ sideCurve above) z).2.2 z :=
    hd.hasDerivAt.hasFDerivAt.snd.snd.hasDerivAt |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun z => ((sideScreen above ∘ sideCurve above) z).2.2) _ z :=
    ((differentiable_curveHeight above z).hasDerivAt.add_const 260).div_const 300
  exact h1.unique h2

/-- On the columns a framing over the projected velocity points to the front. -/
theorem clear_column (b above : Bool) {z : ℝ}
    (h : poleLevel b * z ∈ Icc (1 : ℝ) (1 + outerRate b above)) :
    0 < (depthCoord (deriv (sideScreen above ∘ sideCurve above) z)
      (fderiv ℝ (sideScreen above) (sideCurve above z) (sideFrame above z))).re := by
  obtain ⟨β, hβ, γ, e⟩ := exists_sideFrame_eq b above h
  rw [e, map_add, map_smul, map_smul, fderiv_sideScreen_depth, ← deriv_screenCurve]
  have hv : deriv (curveHeight above) z ≠ 0 := by
    cases b <;> simp only [poleLevel, Bool.false_eq_true, if_false, if_true, mem_Icc] at h
    · exact (deriv_curveHeight_pos above (by linarith [h.1])).ne'
    · exact (deriv_curveHeight_neg above (by linarith [h.1])).ne
  have h3 := deriv_screenCurve_snd_snd above z
  set T := deriv (sideScreen above ∘ sideCurve above) z
  have hT : 0 < T.2.2 ^ 2 := by
    rw [h3]
    positivity
  rw [re_depthCoord]
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
    mul_zero, zero_add]
  nlinarith [mul_pos hβ hT, mul_nonneg hβ.le (sq_nonneg T.2.1)]

/-- The framing on the diameter, on the screen. -/
theorem fderiv_sideScreen_sideFrame (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    fderiv ℝ (sideScreen above) (sideCurve above z) (sideFrame above z) =
      (1 / (32 * sideSlope above), -(sideSlope above * (side above * tilt) / 8000),
        (side above * tilt + 100 / sideSlope above * side above) / 600) := by
  obtain ⟨z1, -, z3⟩ := inner_zone above h
  rw [← sideCurve_of_mem h] at z1 z3
  rw [fderiv_sideScreen_of_linear above z1 z3, sideFrame_of_mem above h]
  have := (sideSlope_pos above).ne'
  have hσ : side above * side above = 1 := by cases above <;> simp [side]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp
  · linear_combination 32 * hσ
  all_goals ring

/-- Inside, a framing over the projected velocity points to the front. -/
theorem clear_inner (above : Bool) {z : ℝ} (h : |z| ≤ 1)
    (him : (depthCoord (deriv (sideScreen above ∘ sideCurve above) z)
      (fderiv ℝ (sideScreen above) (sideCurve above z) (sideFrame above z))).im = 0) :
    0 < (depthCoord (deriv (sideScreen above ∘ sideCurve above) z)
      (fderiv ℝ (sideScreen above) (sideCurve above z) (sideFrame above z))).re := by
  rw [(inner_velocity above h).deriv, fderiv_sideScreen_sideFrame above h] at him ⊢
  simp only [re_depthCoord, im_depthCoord] at him ⊢
  have hκ := sideSlope_pos above
  have hσ : side above * side above = 1 := by cases above <;> simp [side]
  have hσ' : side above ≠ 0 := left_ne_zero_of_mul_eq_one hσ
  set a := innerRise z with ha
  set b := deriv innerPlace z with hb
  set S := deriv innerSlide (innerLevel (innerRadius z)) with hS
  rcases le_or_gt |z| (9 / 10) with hz | hz
  · have hS0 : S = 0 := (innerSlide_innerLevel_of_le hz).2
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      rcases lt_trichotomy z 0 with hz0 | rfl | hz0
      · exact Or.inl (innerRise_neg hz0).ne
      · exact Or.inr (deriv_innerPlace_pos (by
          rw [innerPush_of_le (by norm_num)]
          norm_num)).ne'
      · exact Or.inl (innerRise_pos hz0).ne'
    have hv : 0 < (-(sideSlope above * (b + S * a * scale) / 4000)) ^ 2 + ((b + a * (S *
        (scale + 100 / sideSlope above * slot above) - 100)) / 300) ^ 2 := by
      rw [hS0]
      rcases eq_or_ne b 0 with hb0 | hb0
      · refine add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ?_)
        simp [hb0, hne.resolve_right (not_not.2 hb0)]
      · refine add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ?_) (sq_nonneg _)
        simp [hb0, hκ.ne']
    rw [hS0] at hv ⊢
    simp only [mul_zero, zero_mul, zero_div, sub_zero] at hv ⊢
    exact mul_pos (by positivity) hv
  have hb0 : b = 0 := deriv_innerPlace_of_gt (by nlinarith [sq_abs z, abs_nonneg z])
  have ha0 : a ≠ 0 := by
    rcases lt_abs.1 hz with hz0 | hz0
    · exact (innerRise_pos (by linarith)).ne'
    · exact (innerRise_neg (by linarith)).ne
  have hslot := slot_add_sideSlope above
  have hSm : S = -1 := by
    have hε := scale_pos
    rw [hb0] at him
    have key : scale - tilt * slot above = tilt * sideSlope above := by
      rw [tilt]
      field_simp
      linear_combination -hslot
    have ht : tilt ≠ 0 := div_ne_zero hε.ne' (by positivity)
    have hk : 100 / sideSlope above * sideSlope above = 100 := div_mul_cancel₀ _ hκ.ne'
    have : a * side above * tilt * (S + 1) = 0 := by
      refine (mul_eq_zero.1 (show sideSlope above / 24000 * (a * side above * tilt * (S + 1)) = 0
        by linear_combination him - sideSlope above * side above * a * S / 2400000 *
            (100 / sideSlope above) * key -
          sideSlope above * side above * a * S / 2400000 * tilt * hk)).resolve_left ?_
      positivity
    have h1 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero ha0 hσ') ht)
    linarith
  rw [hb0, hSm, tilt]
  have hε : scale = 1 / 100 := rfl
  have hs : slot above ≤ 3 / 100 := by cases above <;> norm_num [slot, scale]
  rw [hε]
  refine lt_of_lt_of_eq (show (0 : ℝ) < ((sideSlope above * a / 400000) ^ 2 +
      (a * (1 / 100 + 100 / sideSlope above * slot above + 100) / 300) ^ 2) *
      (1 / (32 * sideSlope above) * (1 - slot above / (2 + 2 * (1 / 100)))) from ?_) ?_
  · refine mul_pos ?_ (mul_pos (by positivity) ?_)
    · have : 0 < (sideSlope above * a / 400000) ^ 2 := by positivity
      positivity
    · rw [sub_pos, div_lt_one (by norm_num)]
      linarith
  · rw [show slot above = 2 + 2 * (1 / 100) - sideSlope above by rw [hε] at hslot; linarith]
    field_simp
    rcases Bool.eq_false_or_eq_true above with rfl | rfl <;>
      simp only [side, sideSlope, hε, Bool.false_eq_true, if_false, if_true] <;> ring

theorem deriv_curve_fst {f : ℝ → ℝ × ℝ × ℝ} {s c : ℝ} (hf : DifferentiableAt ℝ f s)
    (h : ∀ᶠ t in 𝓝 s, (f t).1 = c) : (deriv f s).1 = 0 := by
  have h1 : HasDerivAt (fun t => (f t).1) (deriv f s).1 s :=
    hf.hasDerivAt.hasFDerivAt.fst.hasDerivAt |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun t => (f t).1) 0 s :=
    (hasDerivAt_const s c).congr_of_eventuallyEq h
  exact h1.unique h2

/-- Near its ends a ribbon is in the plane of the centres. -/
theorem eventually_depth_half (above : Bool) (r : Fin 2) (e : Bool) :
    ∀ᶠ s in 𝓝 (RibbonGraphB.level e), (sideStrand above r s).1 = 1 / 2 := by
  have hc : Continuous (sideTime above r) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  suffices h : ∀ᶠ z in 𝓝 (sideTime above r (RibbonGraphB.level e)),
      (sideScreen above (sideCurve above z)).1 = 1 / 2 from hc.continuousAt.eventually h
  cases e
  · rw [show RibbonGraphB.level false = 0 from rfl, sideTime_zero]
    generalize (r == 0) = b
    have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
    have h1 : 1 ≤ poleLevel b * (poleLevel b * (1 + outerRate b above)) := by
      rw [← mul_assoc, hp, one_mul]
      linarith [outerRate_pos b above]
    filter_upwards [eventuallyEq_columnPoint b above h1,
      (contDiff_poleRun b).continuous.continuousAt
      |>.eventually (eventually_lt_nhds (show poleRun b (poleLevel b * (1 + outerRate b above)) <
        -(3 : ℝ) by rw [poleRun_capTime]; exact column_start_lt_three b above))] with z hz hlow
    rw [hz, Function.comp_apply, columnPoint_bottom b above hlow,
      sideScreen_of_left above (bottomPlace_mem b above).2 (by linarith)]
    ring
  · rw [show RibbonGraphB.level true = 1 from rfl, sideTime_one]
    have hw : |if (r == 0) = true then (51 / 100 : ℝ) else 49 / 100| < 9 / 10 := by
      split_ifs <;> norm_num [abs_of_pos]
    filter_upwards [continuous_abs.continuousAt.eventually (eventually_lt_nhds hw)] with z hz
    have hz1 : |z| ≤ 1 := by linarith
    obtain ⟨z1, -, z3⟩ := inner_zone above hz1
    rw [sideCurve_of_mem hz1, sideScreen_of_linear above z1.le z3.le, innerPoint_eq,
      (innerSlide_innerLevel_of_le hz.le).1, ← sideSlope]
    have := (sideSlope_pos above).ne'
    field_simp
    ring

/-- The sheet stays near the slice. -/
theorem abs_sideSheet_le (above : Bool) {X : ℝ} (h : X ∈ Icc (-8 : ℝ) 1) :
    |sideSheet above X| ≤ 5 := by
  have hκ := sideSlope_pos above
  have hk := (sideSlope_mem above).1
  have hσ : |side above| = 1 := by cases above <;> simp [side]
  have hq : |-X / sideSlope above| ≤ 5 := by
    rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ, abs_neg]
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have h0 : 0 ≤ smoothStep (-4) (-3) X := smoothTransition.nonneg _
  have h1 : smoothStep (-4) (-3) X ≤ 1 := smoothTransition.le_one _
  rw [sideSheet, abs_mul, hσ, one_mul]
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- A point of the drawing with small coordinates is in the cube of the screen. -/
theorem sideScreen_mem (above : Bool) {η X Z : ℝ} (hη : |η| ≤ 2) (hX : X ∈ Icc (-8 : ℝ) 1)
    (hZ : -5 ≤ Z) (hH : sideHeight above X Z ≤ 30) :
    sideScreen above (η, X, Z) ∈ openCube := by
  obtain ⟨e1, e2⟩ := abs_le.1 hη
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_sideSheet_le above hX)
  obtain ⟨k1, k2⟩ := steep_mem above
  obtain ⟨s1, s2⟩ := sideSlope_mem above
  have hk := le_knee (show (-4 : ℝ) < -3 by norm_num) X
  have hlow : -(210 : ℝ) ≤ sideHeight above X Z := by
    rw [sideHeight]
    nlinarith
  have n1 := le_knee (show (-150 : ℝ) < -120 by norm_num) (sideHeight above X Z)
  have n2 : knee (-150) (-120) (sideHeight above X Z) ≤ 30 :=
    (knee_le (by norm_num) _).trans (max_le (by norm_num) hH)
  have hA : |sideAcross above X Z| < 20 := by
    rw [sideAcross, abs_lt]
    constructor <;> nlinarith [hX.1, hX.2]
  obtain ⟨a1, a2⟩ := abs_lt.1 hA
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [sideScreen] <;> linarith

/-- The loop is in the cube of the screen. -/
theorem sideScreen_sideCurve_mem (above : Bool) {z : ℝ}
    (h : z ∈ Icc (-(1 + outerRate false above)) (1 + outerRate true above)) :
    sideScreen above (sideCurve above z) ∈ openCube := by
  rcases le_or_gt |z| 1 with hin | hout
  · obtain ⟨z1, z2, -⟩ := inner_zone above hin
    obtain ⟨L1, L2⟩ := innerLevel_mem hin
    obtain ⟨S1, S2⟩ := innerSlide_mem L2
    obtain ⟨g1, g2⟩ := innerPlace_mem z
    have hS : innerSlide (innerLevel (innerRadius z)) * scale ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg S1 scale_pos.le, by rw [scale]; linarith⟩
    have hH := sideHeight
    rw [sideCurve_of_mem hin]
    refine sideScreen_mem above (η := (innerPoint above z).1) (X := (innerPoint above z).2.1)
      (Z := (innerPoint above z).2.2) ?_ ⟨by linarith, by linarith⟩ ?_ ?_
    · rw [innerPoint_eq, abs_mul, show |side above| = 1 by cases above <;> simp [side], one_mul,
        abs_of_pos (by linarith)]
      linarith
    · rw [innerPoint_eq]
      dsimp only
      linarith [hS.1]
    · rw [← sideCurve_of_mem (above := above) hin]
      show curveHeight above z ≤ 30
      rw [curveHeight_inner above hin]
      nlinarith [(slope_mul_slot_mem above).1, (slope_mul_slot_mem above).2]
  obtain ⟨b, hb⟩ : ∃ b, poleLevel b * z ∈ Icc (1 : ℝ) (1 + outerRate b above) := by
    rcases lt_abs.1 hout with hz | hz
    exacts [⟨true, by simp [poleLevel]; constructor <;> linarith [h.2]⟩,
      ⟨false, by simp [poleLevel]; constructor <;> linarith [h.1]⟩]
  rw [sideCurve_of_pole b above hb.1]
  have hlev := outerLevel_mem b above (columnTime_mem hb)
  rw [outerLevel_columnTime] at hlev
  refine sideScreen_mem above (abs_level_le _ _) (columnPlace_below_mem b above hlev.2) ?_ ?_
  · refine le_trans ?_ hlev.1
    cases above <;> norm_num [Ribbon.ends]
  · show sideHeight above (columnPoint b above (poleRun b z)).2.1
      (columnPoint b above (poleRun b z)).2.2 ≤ 30
    rw [← sideCurve_of_pole b above hb.1]
    show curveHeight above z ≤ 30
    cases b <;> simp only [poleLevel, Bool.false_eq_true, if_false, if_true, mem_Icc] at hb
    · linarith [curveHeight_south_le above (show z ≤ -1 by linarith [hb.1])]
    · linarith [curveHeight_north_le above (show 1 ≤ z by linarith [hb.1])]

theorem edgeLeg_mem (above : Bool) (r : Fin 2) (e : Bool) :
    edgeLeg above r e ∈ Ioo (0 : ℝ) 1 := by
  fin_cases r <;> cases e <;> cases above <;>
    norm_num [edgeLeg, Rect.sides, bottomPlace, scale]

/-- A ribbon starts on the square at the bottom. -/
theorem sideStrand_zero (above : Bool) (δ : ℝ) (r : Fin 2) :
    sideStrand above r 0 =
      (1 / 2, edgeAcross above δ 0 (edgeLeg above r false), edgeHeight above 0 1) := by
  rw [sideStrand, sideTime_zero, sideCurve_capTime, sideScreen_of_left above
    (bottomPlace_mem (r == 0) above).2
    (by linarith [column_start_lt_three (r == 0) above])]
  obtain ⟨-, hW, -, -⟩ := (Rect.cap above).sides_mem
  have hW' := (sub_pos.2 hW).ne'
  refine Prod.ext (by ring) (Prod.ext ?_ ?_)
  · show _ = edgeAcross above δ 0 (edgeLeg above r false)
    simp only [edgeAcross, edgeLeg, Bool.false_eq_true, if_false, Matrix.cons_val_zero]
    field_simp
    ring
  · show _ = edgeHeight above 0 1
    simp only [edgeHeight, Matrix.cons_val_zero]
    rw [show (Ribbon.column (r == 0) above).ends.1 = (Rect.cap above).sides.2.2 by
      cases above <;> rfl]
    ring

/-- A ribbon ends on the square on the diameter. -/
theorem sideStrand_one (above : Bool) (δ : ℝ) (r : Fin 2) :
    sideStrand above r 1 = (1 / 2, edgeAcross above δ 1 (edgeLeg above r true),
      edgeHeight above 1 (if r == 0 then 0 else 1)) := by
  have hd := (eventually_depth_half above r true).self_of_nhds
  refine Prod.ext hd (Prod.ext ?_ ?_)
  · show 1 / 2 + curveAcross above (sideTime above r 1) / 40 = _
    have hw : |sideTime above r 1| ≤ 9 / 10 ∧ 0 ≤ sideTime above r 1 ∧
        9 / 40 ≤ sideTime above r 1 ^ 2 := by
      rw [sideTime_one]
      split_ifs <;> norm_num [abs_of_pos]
    rw [curveAcross, sideAcross_inner above (hw.1.trans (by norm_num)),
      (innerSlide_innerLevel_of_le hw.1).1, innerPlace_of_ge hw.2.2, if_pos hw.2.1]
    simp [edgeAcross, edgeLeg]
    ring
  · show (curveHeight above (sideTime above r 1) + 260) / 300 = _
    rw [sideTime_one]
    fin_cases r <;> simp [edgeHeight_low, edgeHeight_high]

/-- **The loop of a side is a lifted loop of an arc ball.** -/
theorem isLiftedBallLoop_side (above : Bool) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    IsLiftedBallLoop (sideStrand above) (sideFraming above) (edgeAcross above δ)
      (edgeHeight above) (edgeLeg above) where
  smooth r := by
    have ht : ContDiff ℝ ∞ (sideTime above r) :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
    have hc := (contDiff_sideCurve above).comp ht
    exact ⟨(contDiff_sideScreen above).comp hc,
      (((contDiff_sideScreen above).fderiv_right (m := ∞) (by simp)).comp hc).clm_apply
        ((contDiff_sideFrame above).comp ht)⟩
  start := sideStrand_zero above δ
  finish := ⟨sideStrand_one above δ 0, sideStrand_one above δ 1⟩
  place_mem := edgeLeg_mem above
  flat r := ⟨deriv_curve_fst (hasDerivAt_sideStrand above r 0).differentiableAt
      (eventually_depth_half above r false),
    deriv_curve_fst (hasDerivAt_sideStrand above r 1).differentiableAt
      (eventually_depth_half above r true)⟩
  climb := by
    have hrate : 0 < (sideEnds above 1).2 - (sideEnds above 1).1 := by
      simp [sideEnds]
      linarith [outerRate_pos false above]
    rw [deriv_sideStrand_snd_snd, deriv_sideStrand_snd_snd, sideTime_zero, sideTime_one]
    simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, if_false]
    refine ⟨mul_pos hrate (div_pos (deriv_curveHeight_pos above ?_) (by norm_num)),
      mul_neg_of_pos_of_neg hrate (div_neg_of_neg_of_pos ?_ (by norm_num))⟩
    · simp [poleLevel]
      linarith [outerRate_pos false above]
    · have habs : |(49 / 100 : ℝ)| ≤ 9 / 10 := by norm_num [abs_of_pos]
      rw [(hasDerivAt_curveHeight_inner above (habs.trans (by norm_num))).deriv,
        deriv_innerPlace_of_gt (by norm_num), zero_add]
      exact mul_neg_of_pos_of_neg (innerRise_pos (by norm_num)) (slide_bracket_neg above _)
  front r := by
    constructor
    · simp only [sideFraming, sideTime_zero]
      generalize (r == 0) = b
      have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
      have h1 : 1 ≤ poleLevel b * (poleLevel b * (1 + outerRate b above)) := by
        rw [← mul_assoc, hp, one_mul]
        linarith [outerRate_pos b above]
      rw [sideFrame_eq_outerFrame b above h1, show columnTime b above
        (poleLevel b * (1 + outerRate b above)) = 0 by
          rw [columnTime, ← mul_assoc, hp, one_mul, add_sub_cancel_left,
            div_self (outerRate_pos b above).ne', sub_self],
        outerFrame_zero, fderiv_sideScreen_depth]
      norm_num
    · simp only [sideFraming, sideTime_one]
      rw [fderiv_sideScreen_sideFrame above (by split_ifs <;> norm_num [abs_of_pos])]
      have := sideSlope_pos above
      positivity
  clear := by
    intro r s hs
    set c := (sideEnds above r).2 - (sideEnds above r).1
    have hc : c ≠ 0 := by
      have h1 := outerRate_pos true above
      have h2 := outerRate_pos false above
      fin_cases r <;> simp [c, sideEnds] <;> intro <;> linarith
    rw [(hasDerivAt_sideStrand above r s).deriv, (depthCoord_smul_re_im c _ _).1,
      (depthCoord_smul_re_im c _ _).2, mul_eq_zero, or_iff_right hc]
    intro him
    refine mul_pos (by positivity) ?_
    have hz : sideTime above r s ∈
        Icc (-(1 + outerRate false above)) (1 + outerRate true above) := by
      have h1 := outerRate_pos true above
      have h2 := outerRate_pos false above
      fin_cases r
      · obtain ⟨a, b⟩ := sideTime_mem_left above hs
        exact ⟨by simp only [Fin.zero_eta]; linarith, b⟩
      · obtain ⟨a, b⟩ := sideTime_mem_right above hs
        exact ⟨a, by simp only [Fin.mk_one]; linarith⟩
    rcases le_or_gt |sideTime above r s| 1 with hin | hout
    · exact clear_inner above hin him
    rcases lt_abs.1 hout with hlt | hlt
    · exact clear_column true above (by simp [poleLevel]; exact ⟨hlt.le, hz.2⟩)
    · exact clear_column false above (by simp [poleLevel]; constructor <;> linarith [hz.1])
  strand_mem := by
    intro r s hs
    refine sideScreen_sideCurve_mem above ?_
    have h1 := outerRate_pos true above
    have h2 := outerRate_pos false above
    fin_cases r
    · obtain ⟨a, b⟩ := sideTime_mem_left above hs
      exact ⟨by simp only [Fin.zero_eta]; linarith, b⟩
    · obtain ⟨a, b⟩ := sideTime_mem_right above hs
      exact ⟨a, by simp only [Fin.mk_one]; linarith⟩
  box_mem := by
    intro c q hq
    obtain ⟨⟨q1, q1'⟩, q2, q2'⟩ := hq
    obtain ⟨k1, k2⟩ := steep_mem above
    obtain ⟨s1, s2⟩ := sideSlope_mem above
    have h4 : 400 / sideSlope above = 4 * (100 / sideSlope above) := by ring
    obtain ⟨d1, d2⟩ := hδ
    have hm : -(1 / 2) ≤ δ * (q.1 - 1 / 2) ∧ δ * (q.1 - 1 / 2) ≤ 1 / 2 := by
      constructor <;> nlinarith
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩ <;> fin_cases c <;>
      simp only [edgeAcross, edgeHeight, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> constructor <;> (try rw [h4]) <;>
      cases above <;> norm_num [Rect.sides] at * <;> nlinarith

/-- The squares are upright. -/
theorem isUprightBox_side (above : Bool) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (c : Fin 2) :
    IsUprightBox (fun q => ((1 / 2 : ℝ), edgeAcross above δ c q.1, edgeHeight above c q.2))
      (edgeAcross above δ c) (edgeHeight above c) := by
  obtain ⟨-, hW, -, hH⟩ := (Rect.cap above).sides_mem
  have hκ := sideSlope_pos above
  fin_cases c <;> simp only [edgeAcross, edgeHeight, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨fun q => rfl, ⟨by fun_prop, by fun_prop⟩, fun x _ => ?_, fun t _ => ?_⟩
    · rw [((((((hasDerivAt_id' x).const_mul _).const_add _).add_const _).div_const 40).const_add
        (1 / 2)).deriv]
      linarith
    · rw [((((((hasDerivAt_id' t).const_mul _).const_add _).sub_const _).add_const _).div_const
        300).deriv]
      linarith
  · refine ⟨fun q => rfl, ⟨by fun_prop, by fun_prop⟩, fun x _ => ?_, fun t _ => ?_⟩
    · rw [((((((((hasDerivAt_id' x).sub_const (1 / 2)).const_mul δ).const_mul 2).const_sub
        1).const_mul (sideSlope above)).div_const 4000).const_sub (1 / 2)).deriv]
      nlinarith [hδ.1]
    · rw [(((((((hasDerivAt_id' t).const_mul 2).const_sub 1).div_const 5).const_sub
        191)).div_const 300).deriv]
      norm_num

end DefectTQFT.FRS.SphereSketch

end
