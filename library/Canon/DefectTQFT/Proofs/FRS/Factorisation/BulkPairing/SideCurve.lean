/-
The loop of a side of the two-point sphere as one curve.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideFigure
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.ColumnPlaces

/-!
# The curve of the loop of a side

The pushed diameter and the two columns of a side are one smooth curve on the line. Read on the
screen of the side it rises from the south square to the middle, and from `51 / 100` outwards it
falls.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.sideCurve`, `DefectTQFT.FRS.SphereSketch.sideFrame`.
* `DefectTQFT.FRS.SphereSketch.curveHeight`: the height on the screen.

## Main results

* `DefectTQFT.FRS.SphereSketch.curveHeight_strictMonoOn`,
  `DefectTQFT.FRS.SphereSketch.curveHeight_strictAntiOn`: where it rises and falls.
* `DefectTQFT.FRS.SphereSketch.inner_velocity`: the velocity on the screen inside.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The level of the column of a pole at a place of the loop. -/
def poleRun (b : Bool) (z : ℝ) : ℝ :=
  poleLevel b + 2 * scale * (1 - poleLevel b * z)

theorem contDiff_poleRun (b : Bool) : ContDiff ℝ ∞ (poleRun b) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem hasDerivAt_poleRun (b : Bool) (z : ℝ) :
    HasDerivAt (poleRun b) (-(2 * scale * poleLevel b)) z :=
  (((((hasDerivAt_id' z).const_mul (poleLevel b)).const_sub 1).const_mul
    (2 * scale)).const_add (poleLevel b)).congr_deriv (by ring)

theorem segment_poleRun (b : Bool) (z : ℝ) :
    segment b (poleRun b z) = 2 * (1 - poleLevel b * z) := by
  rw [segment, poleRun, add_sub_cancel_left, mul_comm (2 : ℝ) scale, mul_assoc,
    mul_div_cancel_left₀ _ scale_pos.ne']

theorem poleRun_le {b : Bool} {z : ℝ} (h : 1 ≤ poleLevel b * z) : poleRun b z ≤ poleLevel b := by
  simp only [poleRun]
  nlinarith [scale_pos]

/-- The loop of a side: the south column, the pushed diameter and the north column. -/
def sideCurve (above : Bool) (z : ℝ) : ℝ × ℝ × ℝ :=
  if z ≤ -1 then columnPoint false above (poleRun false z)
  else if z ≤ 1 then innerPoint above z else columnPoint true above (poleRun true z)

/-- The framing of the loop. -/
def sideFrame (above : Bool) (z : ℝ) : ℝ × ℝ × ℝ :=
  (2 - smoothStep (-(1 / 4)) (-(1 / 8)) (2 * (1 - z)) -
      smoothStep (-(1 / 4)) (-(1 / 8)) (2 * (1 + z))) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
    (smoothStep (-(1 / 4)) (-(1 / 8)) (2 * (1 - z)) +
      smoothStep (-(1 / 4)) (-(1 / 8)) (2 * (1 + z)) - 1) •
      ((0 : ℝ), side above / 2, side above * tilt / 2)

/-- Near its poles the pushed diameter is the column. -/
theorem columnPoint_poleRun (b above : Bool) {z : ℝ}
    (h : poleLevel b * z ∈ Icc (199 / 200 : ℝ) (101 / 100)) :
    columnPoint b above (poleRun b z) = innerPoint above z := by
  have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
  obtain ⟨h1, h2⟩ := h
  have habs : |z| = poleLevel b * z := by
    cases b <;> simp only [poleLevel, Bool.false_eq_true, if_false, if_true] at h1 ⊢
    · rw [abs_of_neg (by linarith)]
      ring
    · rw [abs_of_pos (by linarith), one_mul]
  have hz2 : 9 / 40 ≤ z ^ 2 := by
    rw [← sq_abs, habs]
    nlinarith
  rw [columnPoint_eq b above (by rw [segment_poleRun]; linarith)
      (by rw [segment_poleRun]; linarith), segment_poleRun, innerPoint, innerRadius_of_ge hz2,
    innerPush_of_ge hz2, habs, innerLevel_of_ge (by linarith), innerSlide,
    smoothStep_of_ge (by norm_num) (show (197 / 200 : ℝ) ≤ 2 * (poleLevel b * z) - 1 by linarith),
    add_zero, one_mul]
  have hdiv : z / (poleLevel b * z) = poleLevel b := by
    rw [div_eq_iff (by linarith : poleLevel b * z ≠ 0), ← mul_assoc, hp, one_mul]
  rw [hdiv, show side above * (1 - 2 * (1 - poleLevel b * z)) =
    side above * (2 * (poleLevel b * z) - 1) by ring]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · cases above <;> simp [slot] <;> ring
  · simp only [poleRun]
    ring

theorem sideCurve_of_mem {above : Bool} {z : ℝ} (h : |z| ≤ 1) :
    sideCurve above z = innerPoint above z := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases h1.eq_or_lt with rfl | h1
  · rw [sideCurve, if_pos le_rfl]
    exact columnPoint_poleRun false above (by norm_num [poleLevel])
  · rw [sideCurve, if_neg (not_le.2 h1), if_pos h2]

theorem eventuallyEq_innerPoint (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    sideCurve above =ᶠ[𝓝 z] innerPoint above := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  filter_upwards [eventually_gt_nhds (show -(101 / 100) < z by linarith),
    eventually_lt_nhds (show z < 101 / 100 by linarith)] with x hx hx'
  rcases le_or_gt |x| 1 with hin | hout
  · exact sideCurve_of_mem hin
  rcases lt_abs.1 hout with hout | hout
  · rw [sideCurve, if_neg (by linarith), if_neg (not_le.2 hout)]
    exact columnPoint_poleRun true above (by simp [poleLevel]; constructor <;> linarith)
  · rw [sideCurve, if_pos (by linarith)]
    exact columnPoint_poleRun false above (by simp [poleLevel]; constructor <;> linarith)

theorem eventuallyEq_columnPoint (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    sideCurve above =ᶠ[𝓝 z] columnPoint b above ∘ poleRun b := by
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
    (eventually_gt_nhds (show 199 / 200 < poleLevel b * z by linarith))] with x hx
  have hx : 199 / 200 < poleLevel b * x := hx
  rcases le_or_gt |x| 1 with hin | hout
  · rw [sideCurve_of_mem hin]
    refine (columnPoint_poleRun b above ⟨hx.le, ?_⟩).symm
    cases b <;> simp only [poleLevel, Bool.false_eq_true, if_false, if_true] <;>
      linarith [abs_le.1 hin]
  · cases b <;> simp only [poleLevel, Bool.false_eq_true, if_false, if_true] at hx
    · rw [sideCurve, if_pos (by cases abs_cases x <;> linarith)]
      rfl
    · rw [sideCurve, if_neg (by linarith), if_neg (by cases abs_cases x <;> linarith)]
      rfl

theorem sideCurve_of_pole (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    sideCurve above z = columnPoint b above (poleRun b z) :=
  (eventuallyEq_columnPoint b above h).eq_of_nhds

theorem contDiff_sideCurve (above : Bool) : ContDiff ℝ ∞ (sideCurve above) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases le_or_gt |z| 1 with h | h
  · exact (contDiff_innerPoint above).contDiffAt.congr_of_eventuallyEq
      (eventuallyEq_innerPoint above h)
  obtain ⟨b, hb⟩ : ∃ b, 1 ≤ poleLevel b * z := by
    rcases lt_abs.1 h with h | h
    exacts [⟨true, by simp [poleLevel]; linarith⟩, ⟨false, by simp [poleLevel]; linarith⟩]
  exact ((contDiff_columnPoint b above).comp (contDiff_poleRun b)).contDiffAt.congr_of_eventuallyEq
    (eventuallyEq_columnPoint b above hb)

theorem contDiff_sideFrame (above : Bool) : ContDiff ℝ ∞ (sideFrame above) := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ => smoothStep (-(1 / 4)) (-(1 / 8)) (2 * (1 - z)) :=
    (contDiff_smoothStep _ _).comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have h2 : ContDiff ℝ ∞ fun z : ℝ => smoothStep (-(1 / 4)) (-(1 / 8)) (2 * (1 + z)) :=
    (contDiff_smoothStep _ _).comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  exact (((contDiff_const.sub h1).sub h2).smul contDiff_const).add
    (((h1.add h2).sub contDiff_const).smul contDiff_const)

theorem sideFrame_of_mem (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    sideFrame above z = (0, side above / 2, side above * tilt / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [sideFrame, smoothStep_of_ge (by norm_num) (show -(1 / 8) ≤ 2 * (1 - z) by linarith),
    smoothStep_of_ge (by norm_num) (show -(1 / 8) ≤ 2 * (1 + z) by linarith)]
  norm_num

theorem sideFrame_of_pole (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    sideFrame above z = (1 - markShare b (poleRun b z)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      markShare b (poleRun b z) • ((0 : ℝ), side above / 2, side above * tilt / 2) := by
  rw [markShare, segment_poleRun, sideFrame]
  cases b <;> simp only [poleLevel, Bool.false_eq_true, if_false, if_true] at h ⊢
  · rw [smoothStep_of_ge (by norm_num) (show -(1 / 8) ≤ 2 * (1 - z) by linarith),
      show (1 : ℝ) - -1 * z = 1 + z by ring]
    norm_num
  · rw [smoothStep_of_ge (by norm_num) (show -(1 / 8) ≤ 2 * (1 + z) by linarith), one_mul]
    norm_num
    ring_nf

/-- Inside, the pushed diameter keeps where the screen is affine. -/
theorem inner_zone (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    -3 < (innerPoint above z).2.1 ∧ (innerPoint above z).2.1 < 0 ∧
      -120 < (innerPoint above z).2.2 + 100 / sideSlope above * (innerPoint above z).2.1 := by
  obtain ⟨k1, k2⟩ := steep_mem above
  obtain ⟨s1, s2⟩ := sideSlope_mem above
  obtain ⟨L1, L2⟩ := innerLevel_mem h
  obtain ⟨S1, S2⟩ := innerSlide_mem L2
  obtain ⟨g1, g2⟩ := innerPlace_mem z
  rw [innerPoint_eq, ← sideSlope]
  set L := innerLevel (innerRadius z)
  set S := innerSlide L
  have hslot : slot above ∈ Icc (0 : ℝ) (3 / 100) := by cases above <;> norm_num [slot, scale]
  have hSs : S * slot above ≤ 1 / 1000 := by
    nlinarith [mul_le_mul S2 hslot.2 hslot.1 (by norm_num : (0 : ℝ) ≤ 1 / 40)]
  have h0 : 0 ≤ S * slot above := mul_nonneg S1 hslot.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hX : -(201 / 100) ≤ S * slot above - sideSlope above * L := by nlinarith
    have hS : 0 ≤ S * scale := mul_nonneg S1 scale_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 100 / sideSlope above by linarith)]

/-- The height of the loop on the screen. -/
def curveHeight (above : Bool) (z : ℝ) : ℝ :=
  sideHeight above (sideCurve above z).2.1 (sideCurve above z).2.2

theorem curveHeight_inner (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    curveHeight above z = innerPlace z + innerSlide (innerLevel (innerRadius z)) *
        (scale + 100 / sideSlope above * slot above) - 100 * innerLevel (innerRadius z) := by
  rw [curveHeight, sideCurve_of_mem h, sideHeight,
    knee_of_ge (by norm_num) (inner_zone above h).1.le,
    innerPoint_eq, ← sideSlope]
  have := (sideSlope_pos above).ne'
  field_simp
  ring

/-- The sideways coordinate inside is a multiple of the level. -/
theorem sideAcross_inner (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    sideAcross above (sideCurve above z).2.1 (sideCurve above z).2.2 =
      -(sideSlope above / 100 *
        (innerPlace z + innerSlide (innerLevel (innerRadius z)) * scale)) := by
  obtain ⟨z1, -, z3⟩ := inner_zone above h
  have := (sideSlope_pos above).ne'
  rw [sideCurve_of_mem h, sideAcross, sideHeight, knee_of_ge (by norm_num) z1.le,
    knee_of_ge (by norm_num) z3.le, innerPoint_eq]
  field_simp
  ring

theorem slope_mul_slot_mem (above : Bool) :
    scale + 100 / sideSlope above * slot above ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨k1, k2⟩ := steep_mem above
  have hslot : slot above ∈ Icc (0 : ℝ) (3 / 100) := by cases above <;> norm_num [slot, scale]
  have hε : scale = 1 / 100 := rfl
  constructor <;> nlinarith [hslot.1, hslot.2]

/-- The change of the height of the screen with the height in the ball is negative. -/
theorem slide_bracket_neg (above : Bool) (η : ℝ) :
    deriv innerSlide η * (scale + 100 / sideSlope above * slot above) - 100 < 0 := by
  obtain ⟨a0, a1⟩ := slope_mul_slot_mem above
  rcases le_or_gt (deriv innerSlide η) 0 with h | h
  · nlinarith
  · nlinarith [mul_le_mul (deriv_innerSlide_le η) a1 a0 (by norm_num : (0 : ℝ) ≤ 5)]

theorem hasDerivAt_curveHeight_inner (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    HasDerivAt (curveHeight above) (deriv innerPlace z + innerRise z *
      (deriv innerSlide (innerLevel (innerRadius z)) *
        (scale + 100 / sideSlope above * slot above) - 100)) z := by
  have hK : ∀ᶠ x in 𝓝 z, -3 < (innerPoint above x).2.1 :=
    (contDiff_innerPoint above).continuous.snd.fst.continuousAt.eventually
      (eventually_gt_nhds (inner_zone above h).1)
  have e : curveHeight above =ᶠ[𝓝 z] fun x =>
      (innerPoint above x).2.2 + 100 / sideSlope above * (innerPoint above x).2.1 := by
    filter_upwards [hK, eventuallyEq_innerPoint above h] with x h1 h2
    rw [curveHeight, h2, sideHeight, knee_of_ge (by norm_num) h1.le]
  have hd := hasDerivAt_innerPoint above z
  rw [← sideSlope] at hd
  have h1 : HasDerivAt (fun x => (innerPoint above x).2.1) _ z :=
    hd.hasFDerivAt.snd.fst.hasDerivAt
  have h2 : HasDerivAt (fun x => (innerPoint above x).2.2) _ z :=
    hd.hasFDerivAt.snd.snd.hasDerivAt
  refine ((h2.fun_add (h1.const_mul _)).congr_of_eventuallyEq e).congr_deriv ?_
  have := (sideSlope_pos above).ne'
  simp
  field_simp
  ring

theorem hasDerivAt_curveHeight_column (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    HasDerivAt (curveHeight above) (-(2 * scale * poleLevel b) * (1 + 100 / sideSlope above *
      (deriv (knee (-4) (-3)) (columnPlace b above (poleRun b z)) *
        deriv (columnPlace b above) (poleRun b z)))) z := by
  have e : curveHeight above =ᶠ[𝓝 z] fun x => poleRun b x +
      100 / sideSlope above * knee (-4) (-3) (columnPlace b above (poleRun b x)) := by
    filter_upwards [eventuallyEq_columnPoint b above h] with x hx
    rw [curveHeight, hx]
    rfl
  have hX := ((contDiff_columnPlace b above).differentiable (by simp) _).hasDerivAt.comp z
    (hasDerivAt_poleRun b z)
  have hk := ((contDiff_knee (-4) (-3)).differentiable (by simp) _).hasDerivAt.comp z hX
  refine (((hasDerivAt_poleRun b z).fun_add (hk.const_mul _)).congr_of_eventuallyEq e).congr_deriv
    ?_
  simp only [Function.comp_apply]
  ring

theorem column_rate_pos (b above : Bool) {z : ℝ} (h : 1 ≤ poleLevel b * z) :
    0 < 2 * scale * (1 + 100 / sideSlope above *
      (deriv (knee (-4) (-3)) (columnPlace b above (poleRun b z)) *
        deriv (columnPlace b above) (poleRun b z))) := by
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 100 / sideSlope above by linarith [(steep_mem above).1])
    (knee_mul_deriv_columnPlace_nonneg b above (poleRun_le h))
  nlinarith [scale_pos]

theorem continuous_curveHeight (above : Bool) : Continuous (curveHeight above) :=
  (contDiff_sideCurve above).continuous.snd.snd.add
    (continuous_const.mul ((contDiff_knee _ _).continuous.comp
      (contDiff_sideCurve above).continuous.snd.fst))

/-- **The loop rises up to the middle.** -/
theorem deriv_curveHeight_pos (above : Bool) {z : ℝ} (h : z ≤ 0) :
    0 < deriv (curveHeight above) z := by
  rcases le_or_gt (-1) z with hz | hz
  · rw [(hasDerivAt_curveHeight_inner above (abs_le.2 ⟨hz, h.trans zero_le_one⟩)).deriv]
    have hb := slide_bracket_neg above (innerLevel (innerRadius z))
    rcases h.eq_or_lt with rfl | h0
    · have := deriv_innerPlace_pos (z := 0) (by
        rw [innerPush_of_le (by norm_num)]
        norm_num)
      nlinarith [innerRise_nonpos (le_refl (0 : ℝ))]
    · nlinarith [deriv_innerPlace_nonneg z, innerRise_neg h0]
  · have hb : 1 ≤ poleLevel false * z := by simp [poleLevel]; linarith
    rw [(hasDerivAt_curveHeight_column false above hb).deriv]
    have := column_rate_pos false above hb
    simp only [poleLevel, Bool.false_eq_true, if_false] at *
    linarith

/-- **From the square on the loop falls.** -/
theorem deriv_curveHeight_neg (above : Bool) {z : ℝ} (h : 51 / 100 ≤ z) :
    deriv (curveHeight above) z < 0 := by
  rcases le_or_gt z 1 with hz | hz
  · rw [(hasDerivAt_curveHeight_inner above (abs_le.2 ⟨by linarith, hz⟩)).deriv,
      deriv_innerPlace_of_gt (by nlinarith), zero_add]
    exact mul_neg_of_pos_of_neg (innerRise_pos (by linarith)) (slide_bracket_neg above _)
  · have hb : 1 ≤ poleLevel true * z := by simp [poleLevel]; linarith
    rw [(hasDerivAt_curveHeight_column true above hb).deriv]
    have := column_rate_pos true above hb
    simp only [poleLevel, if_true] at *
    linarith

theorem curveHeight_strictMonoOn (above : Bool) : StrictMonoOn (curveHeight above) (Iic 0) :=
  strictMonoOn_of_deriv_pos (convex_Iic 0) (continuous_curveHeight above).continuousOn
    fun _ hz => deriv_curveHeight_pos above (mem_Iic.1 (interior_subset hz))

theorem curveHeight_strictAntiOn (above : Bool) :
    StrictAntiOn (curveHeight above) (Ici (51 / 100)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_curveHeight above).continuousOn
    fun _ hz => deriv_curveHeight_neg above (mem_Ici.1 (interior_subset hz))

/-- **The velocity on the screen inside**: depth, sideways and up. -/
theorem inner_velocity (above : Bool) {z : ℝ} (h : |z| ≤ 1) :
    HasDerivAt (sideScreen above ∘ sideCurve above)
      (side above * innerRise z * deriv innerSlide (innerLevel (innerRadius z)) * slot above /
          (16 * sideSlope above),
        -(sideSlope above * (deriv innerPlace z +
          deriv innerSlide (innerLevel (innerRadius z)) * innerRise z * scale) / 4000),
        (deriv innerPlace z + innerRise z * (deriv innerSlide (innerLevel (innerRadius z)) *
          (scale + 100 / sideSlope above * slot above) - 100)) / 300) z := by
  obtain ⟨z1, -, z3⟩ := inner_zone above h
  have hd := (hasDerivAt_innerPoint above z).congr_of_eventuallyEq (eventuallyEq_innerPoint above h)
  have he := sideCurve_of_mem (above := above) h
  rw [← he] at z1 z3
  rw [← sideSlope] at hd
  refine (((contDiff_sideScreen above).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
    hd).congr_deriv ?_
  rw [fderiv_sideScreen_of_linear above z1 z3]
  have := (sideSlope_pos above).ne'
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> field_simp <;> ring

end DefectTQFT.FRS.SphereSketch

end
