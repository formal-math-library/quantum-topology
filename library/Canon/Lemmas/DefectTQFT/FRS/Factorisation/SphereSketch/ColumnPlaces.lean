/-
The order and the direction of the columns below their poles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Bounds
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.SideScreen

/-!
# The places of the columns below their poles

Below its pole a column only moves to the right once it has left the bottom, and there, at places
left of `-4`, the screen takes no notice of its place. Where the column of the north pole is
below `49 / 50`, it is left of every point of the column of the south pole.

## Main results

* `DefectTQFT.FRS.SphereSketch.knee_mul_deriv_columnPlace_nonneg`: the direction.
* `DefectTQFT.FRS.SphereSketch.columnPlace_north_lt_south`: the order.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

theorem slot_add_sideSlope (above : Bool) : slot above + sideSlope above = 2 + 2 * scale := by
  cases above <;> simp [slot, sideSlope, side] <;> ring

/-- Up to the middle of its segment a column blends its stand into a line. -/
theorem standPlace_of_le_half (b above : Bool) {g : ℝ} (h : g ≤ 1 / 2) :
    standPlace b above g = (1 - rise g) * (stand b + if above then 0 else 2 * scale) +
      rise g * ((2 + 2 * scale) * g - sideSlope above) := by
  rw [standPlace, height_of_le h, shear_side_mul above (by linarith), ← slot_add_sideSlope above]
  congr 2
  cases above <;> simp [slot, sideSlope] <;> ring

/-- Below the pole a column does not move to the left. -/
theorem deriv_standPlace_nonneg (b above : Bool) {g : ℝ} (h : g ≤ 0) :
    0 ≤ deriv (standPlace b above) g := by
  have e : standPlace b above =ᶠ[𝓝 g] fun g => (1 - rise g) * (stand b + if above then 0 else
      2 * scale) + rise g * ((2 + 2 * scale) * g - sideSlope above) :=
    (eventually_lt_nhds (show g < 1 / 2 by linarith)).mono fun x hx =>
      standPlace_of_le_half b above hx.le
  have hr := (contDiff_rise.differentiable (by simp) g).hasDerivAt
  have hd : HasDerivAt (fun g => (1 - rise g) * (stand b + if above then 0 else 2 * scale) +
      rise g * ((2 + 2 * scale) * g - sideSlope above)) _ g :=
    ((hr.const_sub 1).mul_const _).fun_add
      (hr.fun_mul (((hasDerivAt_id' g).const_mul (2 + 2 * scale)).sub_const _))
  rw [e.deriv_eq, hd.deriv]
  have hε : scale = 1 / 100 := rfl
  obtain ⟨r0, -⟩ := rise_mem g
  have hr' : 0 ≤ deriv rise g := (monotone_smoothStep (by norm_num)).deriv_nonneg
  rcases lt_or_ge g (-1) with hg | hg
  · have hz : deriv rise g = 0 := by
      have e0 : rise =ᶠ[𝓝 g] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds hg).mono fun x hx => rise_of_le hx.le
      rw [e0.deriv_eq, deriv_const]
    rw [hz, rise_of_le hg.le]
    simp
  · have hk := (sideSlope_mem above).2
    have hw : 0 ≤ (2 + 2 * scale) * g - sideSlope above -
        (stand b + if above then 0 else 2 * scale) := by
      rw [hε]
      cases b <;> cases above <;> norm_num [stand] at hk ⊢ <;> linarith
    nlinarith [mul_nonneg hr' hw, mul_nonneg r0 (show 0 ≤ 2 + 2 * scale by rw [hε]; norm_num)]

/-- At the bottom a column is left of the bend of the screen. -/
theorem columnPlace_lt_neg_four (b above : Bool) {Z : ℝ} (h : Z ≤ -(12 / 5)) :
    columnPlace b above Z < -4 := by
  have hε : scale = 1 / 100 := rfl
  have hg : segment b Z ≤ -1 :=
    segment_le_iff.2 (h.trans (by cases b <;> norm_num [poleLevel, hε]))
  rw [columnPlace, standPlace_of_le b above hg]
  have h0 : 0 ≤ sorted Z := smoothTransition.nonneg _
  have h1 : sorted Z ≤ 1 := smoothTransition.le_one _
  have hb : bottomPlace b above ≤ -(49 / 10) := by
    cases b <;> cases above <;> norm_num [bottomPlace, hε]
  have hs : (stand b + if above then 0 else 2 * scale) ≤ -(49 / 10) := by
    rw [hε]
    cases b <;> cases above <;> norm_num [stand]
  nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hs h0]

/-- **On the screen a column never moves down as it rises.** -/
theorem knee_mul_deriv_columnPlace_nonneg (b above : Bool) {Z : ℝ} (h : Z ≤ poleLevel b) :
    0 ≤ deriv (knee (-4) (-3)) (columnPlace b above Z) * deriv (columnPlace b above) Z := by
  rcases le_or_gt Z (-(12 / 5)) with hZ | hZ
  · rw [deriv_knee_of_lt (by norm_num) (columnPlace_lt_neg_four b above hZ), zero_mul]
  refine mul_nonneg (monotone_knee (by norm_num)).deriv_nonneg ?_
  have e : columnPlace b above =ᶠ[𝓝 Z] standPlace b above ∘ segment b :=
    (eventually_gt_nhds hZ).mono fun x hx => columnPlace_of_ge b above hx.le
  have hs : HasDerivAt (segment b) scale⁻¹ Z :=
    (((hasDerivAt_id Z).sub_const _).div_const scale).congr_deriv (one_div _)
  rw [e.deriv_eq, (((contDiff_standPlace b above).differentiable (by simp) _).hasDerivAt.comp Z
    hs).deriv]
  exact mul_nonneg (deriv_standPlace_nonneg b above (segment_le_iff.2 (by linarith)))
    (inv_nonneg.2 scale_pos.le)

/-- Below its pole a column is left of the axis. -/
theorem columnPlace_below_mem (b above : Bool) {Z : ℝ} (h : Z ≤ poleLevel b) :
    columnPlace b above Z ∈ Icc (-8 : ℝ) 1 := by
  have hm := columnPlace_mem b above (Z := Z) (segment_le_iff.2 (by linarith [scale_pos]))
  exact ⟨hm.1, hm.2.trans (by norm_num [scale])⟩

/-- **Below `49 / 50` the north column is left of all of the south one.** -/
theorem columnPlace_north_lt_south (above : Bool) {Z Z' : ℝ} (h : Z ≤ 49 / 50) :
    columnPlace true above Z < columnPlace false above Z' := by
  have hε : scale = 1 / 100 := rfl
  have h0 : ∀ x, 0 ≤ sorted x := fun x => smoothTransition.nonneg _
  have h1 : ∀ x, sorted x ≤ 1 := fun x => smoothTransition.le_one _
  have hN : standPlace true above (segment true Z) = -8 + if above then 0 else 2 * scale :=
    standPlace_of_le _ _ (segment_le_iff.2 (by simp only [poleLevel, scale, if_true]; linarith))
  have hl := le_standPlace false above (segment false Z')
  rw [show min (stand false) (-(51 / 10)) = (-(51 / 10) : ℝ) by norm_num [stand]] at hl
  rw [columnPlace, columnPlace, hN]
  rcases Bool.eq_false_or_eq_true above with rfl | rfl <;>
    simp only [bottomPlace, Bool.false_eq_true, if_false, if_true, hε] at hl ⊢ <;>
    nlinarith [mul_le_mul_of_nonneg_left hl (h0 Z'), h0 Z', h1 Z', h0 Z, h1 Z]

end DefectTQFT.FRS.SphereSketch

end
