/-
The pull with a valley at the two poles.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RisingPlaces
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyPull

/-!
# The windows of the two fields in the drawing with a valley

In the slices at the two poles the steps before the shear are affine and the shear raises by one
height, the top of the rise, up to the height `4 ε`.  So the
windows of the two caps are drawn upright in the plane of the centres, and the directions off the
slices leave this plane.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.valleyTop`: the rise at the two poles.

## Main results

* `DefectTQFT.FRS.Horseshoe.valleyPull_windowPlace`,
  `DefectTQFT.FRS.Horseshoe.valleyPull_windowPlace_low`: the pull of a window.
* `DefectTQFT.FRS.Horseshoe.fderiv_valleyPull_framing`: the vertical over the sheet leaves the
  plane of the centres.
-/

open Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε : ℝ}

/-- The rise at the two poles. -/
def valleyTop (ε : ℝ) : ℝ :=
  valleyShift ε 0

theorem valleyShift_pi (ε : ℝ) : valleyShift ε π = valleyTop ε := by
  simp only [valleyTop, valleyShift, cos_pi, cos_zero]
  rw [show flatAbs (ε / 960) (-1) = flatAbs (ε / 960) 1 by simp only [flatAbs, neg_neg]; ring]

/-- The rise is at least `ε / 4`. -/
theorem valleyShift_ge (hε : 0 < ε) (u : ℝ) : ε / 4 ≤ valleyShift ε u := by
  have := flatAbs_nonneg (show 0 < ε / 960 by positivity) (cos u)
  rw [valleyShift]
  have : 0 ≤ flatAbs (ε / 960) (cos u) / (ε / 4 + flatAbs (ε / 960) (cos u)) := by positivity
  nlinarith

/-- The place along the arc of the slice at the pole of the side `b` is that pole. -/
theorem sliceAngle_pole (b : Bool) {x z : ℝ} (hx : |x - (if b then 0 else π)| ≤ 1 / 4) :
    sliceAngle (0, x, z) = capAngle b := by
  cases b
  · exact sliceAngle_slice hx
  · exact sliceAngle_upperSlice (by simpa using hx)

/-- The shear with a valley does not lower. -/
theorem valleyWeight_nonneg (hε : 0 < ε) {p : ℝ × ℝ × ℝ} (hp : -(ε / 16) ≤ p.1) :
    0 ≤ valleyWeight ε p := by
  rw [valleyWeight, lowerWeight_div_of_ge hε hp, sub_zero, one_mul]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_))
    ((by linarith : (0 : ℝ) ≤ ε / 4).trans (valleyShift_ge hε _)) <;>
    exact smoothTransition.nonneg _

/-- **The pull near a pole**: the steps before the shear carry the slice to that of the pole. -/
theorem valleyPull_pole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {h a v : ℝ}
    (hh : h ∈ Icc (-(ε / 16)) (1 / 5)) (ha : 0 ≤ a) (hv : |v| ≤ 1 / 4) :
    valleyPull ε (capAngle b - side b * h, -side b * a, v) = columnUndo ε
      (h, (if b then 0 else π) + v, a + valleyWeight ε (h, (if b then 0 else π) + v, a)) := by
  have hπ := pi_gt_three
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  obtain ⟨h1, h2⟩ := hh
  have e : polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * h, -side b * a, v))) =
      (h, (if b then 0 else π) + v, a) := by
    cases b
    · simp only [capAngle, side, Bool.false_eq_true, if_false, zero_sub, neg_mul, neg_neg, one_mul]
      exact polesUndo_lowerPole hε hε1 ⟨h1, h2⟩ hv
    · simp only [capAngle, side, if_true, one_mul, neg_mul]
      rw [polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ hv, sub_sub_cancel, neg_neg,
        zero_add]
  have hw := valleyWeight_nonneg hε (p := (h, (if b then 0 else π) + v, a)) h1
  simp only [valleyPull, Function.comp_apply, e]
  rw [discTurn_middle_of_far (show 0 < ε / 80 by positivity) _ (by
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, zero_add]
      · rw [abs_of_pos] <;> linarith
      · rw [abs_of_neg] <;> linarith)]
  simp only [valleyShear, bendUndo, lowerWeight_div_of_ge hε h1, mul_zero, zero_mul, add_zero,
    cubeDepth_of_nonneg (div_nonneg (add_nonneg ha hw) hε.le)]

/-- **The pull of a window** above the core. -/
theorem valleyPull_windowPlace (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {c : ℝ} {z : Net.Plane}
    (h1 : 0 ≤ c * z 1) (h0 : |c * z 0| ≤ 1 / 4) :
    valleyPull ε (windowPlace b c 0 z) = columnUndo ε (0, (if b then 0 else π) + c * z 0,
      c * z 1 + valleyWeight ε (0, (if b then 0 else π) + c * z 0, c * z 1)) := by
  have h := valleyPull_pole hε hε1 b (h := 0) (a := c * z 1) (v := c * z 0)
    ⟨by linarith, by norm_num⟩ h1 h0
  rwa [mul_zero, sub_zero, show capAngle b = (windowPlace b c 0 z).1 from rfl,
    show -side b * (c * z 1) = (windowPlace b c 0 z).2.1 by simp [windowPlace]] at h

/-- Up to the height `4 ε` a window is only moved up, by the rise at the poles. -/
theorem valleyPull_windowPlace_low (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {c : ℝ}
    {z : Net.Plane} (h1 : c * z 1 ∈ Icc 0 (4 * ε)) (h0 : |c * z 0| ≤ 1 / 20) :
    valleyPull ε (windowPlace b c 0 z) = columnUndo ε
      (0, (if b then 0 else π) + c * z 0, c * z 1 + valleyTop ε) := by
  have hπ := pi_gt_three
  obtain ⟨x1, x2⟩ := abs_le.1 h0
  rw [valleyPull_windowPlace hε hε1 b h1.1 (h0.trans (by norm_num)), valleyWeight,
    lowerWeight_div_of_ge hε (by show -(ε / 16) ≤ (0 : ℝ); linarith),
    shearCutoff_eq_one hε (by norm_num) (by cases b <;> simp <;> constructor <;> linarith)
      (by rw [abs_of_nonneg h1.1]; exact h1.2),
    sliceAngle_pole b (by rw [add_sub_cancel_left]; linarith), sub_zero, one_mul, one_mul]
  cases b
  · rfl
  · simp only [capAngle, if_true, valleyShift_pi]

/-- **The vertical over the sheet leaves the plane of the centres** towards smaller depths at both
windows, above the core. -/
theorem fderiv_valleyPull_framing (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {c : ℝ}
    {z : Net.Plane} (h1 : 0 ≤ c * z 1) (h0 : |c * z 0| ≤ 1 / 20)
    (hd : DifferentiableAt ℝ (valleyPull ε) (windowPlace b c 0 z)) :
    (fderiv ℝ (valleyPull ε) (windowPlace b c 0 z) (windowFraming b)).1 = 5 / 12 := by
  have hw : windowPlace b c 0 z = (capAngle b, -side b * (c * z 1), c * z 0) := by
    simp [windowPlace]
  have hline : HasDerivAt (fun h => ((capAngle b - side b * h, -side b * (c * z 1), c * z 0) :
      ℝ × ℝ × ℝ)) (windowFraming b) 0 := by
    refine ((hasDerivAt_id' (0 : ℝ)).const_mul (side b) |>.const_sub (capAngle b)).prodMk
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _)) |>.congr_deriv ?_
    simp [windowFraming]
  have hd' : DifferentiableAt ℝ (valleyPull ε)
      ((fun h => ((capAngle b - side b * h, -side b * (c * z 1), c * z 0) : ℝ × ℝ × ℝ)) 0) := by
    beta_reduce
    rw [mul_zero, sub_zero, ← hw]
    exact hd
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp _
    hd'.hasFDerivAt).comp_hasDerivAt 0 hline
  have h3 : HasDerivAt (fun h : ℝ => 5 / 12 * h + 1 / 2) (5 / 12) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ)
  have hev : (fun h => (valleyPull ε
      (capAngle b - side b * h, -side b * (c * z 1), c * z 0)).1) =ᶠ[𝓝 0]
      fun h => 5 / 12 * h + 1 / 2 := by
    filter_upwards [Icc_mem_nhds (show -(ε / 16) < 0 by linarith)
      (show (0 : ℝ) < 1 / 5 by norm_num)] with h hh
    rw [valleyPull_pole hε hε1 b hh h1 (h0.trans (by norm_num))]
    rfl
  have h4 := (h3.congr_of_eventuallyEq hev).unique h2
  simp only [mul_zero, sub_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ← hw] at h4
  exact h4.symm

end DefectTQFT.FRS.Horseshoe

end
