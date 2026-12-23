/-
The two slices of the picture of the ring in the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledCore

/-!
# The pulled slices

The windows of the picture of the ring lie in the slices at the two poles.  The pull draws both
slices in the plane of the centres, keeps their places and moves them along the vertical, upwards
and in the same order.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.risingPull_lowerSlice`, `DefectTQFT.FRS.Horseshoe.risingPull_window`:
  the slice at the lower pole.
* `DefectTQFT.FRS.Horseshoe.risingPull_upperSlice`: the slice at the upper pole.
* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_sliceLevel`: the height grows along a vertical.
-/

open Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open Net (Plane)

variable {ε R : ℝ}

/-- The height in the slab of a point of the slice at the lower pole is not negative. -/
theorem lowerSlice_height_nonneg (hε : 0 < ε) {a b : ℝ} (ha : -(ε / 4) ≤ a) (hb : |b| ≤ 1 / 20) :
    0 ≤ a + shearWeight ε R (0, π + b, a) := by
  rcases le_or_gt 0 a with h | h
  · rw [shearWeight_lowerPole hε (by rw [add_sub_cancel_left]; exact hb.trans (by norm_num))]
    refine add_nonneg h (mul_nonneg ?_ (by positivity))
    exact mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
      (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
  · rw [shearWeight_slice hε (show |π + b - π| ≤ 1 / 20 by rwa [add_sub_cancel_left])
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith

/-- **The slice at the lower pole is drawn in the plane of the centres**, at any height. -/
theorem risingPull_lowerSlice (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {a b : ℝ} (ha : -(ε / 4) ≤ a)
    (hb : |b| ≤ 1 / 20) :
    risingPull ε R (0, a, b) =
      (1 / 2, columnAcross (π + b), columnLevel ε (a + shearWeight ε R (0, π + b, a))) := by
  have h0 : 0 ≤ (a + shearWeight ε R (0, π + b, a)) / ε :=
    div_nonneg (lowerSlice_height_nonneg hε ha hb) hε.le
  simp only [risingPull, Function.comp_apply]
  rw [polesUndo_lowerPole hε hε1 ⟨by linarith, by norm_num⟩ (hb.trans (by norm_num))]
  simp only [risingShear, bendUndo, zero_mul, add_zero, cubeDepth_of_nonneg h0, mul_zero,
    columnUndo_mk]
  norm_num

/-- The slice at the upper pole likewise. -/
theorem risingPull_upperSlice (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 32)
    {a b : ℝ} (ha : a ≤ 0) (hb : |b| ≤ 1 / 4) :
    risingPull ε R (π, a, b) =
      (1 / 2, columnAcross b, columnLevel ε (-a + shearWeight ε R (0, b, -a))) := by
  rw [risingPull_upperPole hε hε1 hR hRε ha hb, columnUndo_mk]
  norm_num

/-- **The window at the lower pole is drawn as it is**, raised by `ε / 4`. -/
theorem risingPull_window (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {l : ℝ} (hl : 0 < l)
    (hlε : l ≤ ε / 64) {z : Plane} (h0 : |z 0| ≤ 16) (h1 : |z 1 - 3| ≤ 16) :
    risingPull ε R (windowPlace false l 3 z) =
      (1 / 2, columnAcross (π + l * z 0), columnLevel ε (l * (z 1 - 3) + ε / 4)) := by
  have e : windowPlace false l 3 z = (0, l * (z 1 - 3), l * z 0) := by
    simp [windowPlace, capAngle, side]
  have ha : |l * (z 1 - 3)| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos hl]
    calc l * |z 1 - 3| ≤ ε / 64 * 16 := mul_le_mul hlε h1 (abs_nonneg _) (by positivity)
      _ = ε / 4 := by ring
  have hb : |l * z 0| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos hl]
    calc l * |z 0| ≤ ε / 64 * 16 := mul_le_mul hlε h0 (abs_nonneg _) (by positivity)
      _ = ε / 4 := by ring
  have hb' : |l * z 0| ≤ 1 / 20 := hb.trans (by linarith)
  rw [e, risingPull_lowerSlice hε hε1 (by linarith [(abs_le.1 ha).1]) hb',
    shearWeight_slice hε (show |π + l * z 0 - π| ≤ 1 / 20 by rwa [add_sub_cancel_left])
      (ha.trans (by linarith))]

/-- **Along a vertical of a slice the height grows.** -/
theorem exists_hasDerivAt_sliceLevel (hε : 0 < ε) (hR : 0 < R) (hRε : R ≤ ε / 32) (x t : ℝ) :
    ∃ d > 0, HasDerivAt (fun t => columnLevel ε (t + shearWeight ε R (0, x, t))) d t := by
  have hF : HasFDerivAt (shearWeight ε R) (fderiv ℝ (shearWeight ε R) (0, x, t)) (0, x, t) :=
    (contDiff_shearWeight.differentiable (by simp) _).hasFDerivAt
  have hd : HasDerivAt (fun t => t + shearWeight ε R (0, x, t))
      (1 + fderiv ℝ (shearWeight ε R) (0, x, t) (0, 0, 1)) t :=
    (hasDerivAt_id t).add (hF.comp_hasDerivAt (f := fun t => ((0 : ℝ), x, t)) t
      ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))))
  refine ⟨_, div_pos ?_ (show (0 : ℝ) < 50 * ε by positivity),
    (hd.div_const (50 * ε)).add_const (1 / 2 : ℝ)⟩
  linarith [(abs_lt.1 (abs_fderiv_shearWeight_lt hε hR hRε (0, x, t))).1]

/-- Across a curve in the plane of the centres a framing with a positive depth is on the side of
the depth. -/
theorem re_depthCoord_pos {T ν : ℝ × ℝ × ℝ} (hT : T.1 = 0) (hT' : T.2.1 ≠ 0 ∨ T.2.2 ≠ 0)
    (hν : 0 < ν.1) : 0 < (depthCoord T ν).re := by
  rw [re_depthCoord, hT, zero_mul, sub_zero]
  refine mul_pos hν ?_
  rcases hT' with h | h <;> positivity

/-- The pull carries the framing of the window at the lower pole to one with the depth `5/12`
and no part along the places. -/
theorem fderiv_risingPull_lowerSlice (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {a b : ℝ}
    (hb : |b| ≤ 1 / 20) (hz : 0 < a + shearWeight ε R (0, π + b, a)) :
    (fderiv ℝ (risingPull ε R) (0, a, b) (1, 0, 0)).1 = 5 / 12 ∧
      (fderiv ℝ (risingPull ε R) (0, a, b) (1, 0, 0)).2.1 = 0 := by
  have hπ := pi_gt_three
  have hb4 : |b| ≤ 1 / 4 := hb.trans (by norm_num)
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hq : DifferentiableAt ℝ (risingPull ε R) ((fun s : ℝ => (s, a, b)) 0) :=
    (contDiffAt_risingPull (by
      rw [polesUndo_lowerPole hε hε1 ⟨by linarith, by norm_num⟩ hb4]
      exact ⟨by linarith, by linarith⟩)).differentiableAt (by simp)
  have h : HasDerivAt (fun s => risingPull ε R (s, a, b))
      (fderiv ℝ (risingPull ε R) (0, a, b) (1, 0, 0)) 0 :=
    (hq.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, a, b)) 0
      ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) a).prodMk
        (hasDerivAt_const (0 : ℝ) b))) :)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), risingPull ε R (s, a, b) = columnUndo ε
      (s, π + b, a + shearWeight ε R (s, π + b, a)) := by
    have hw : Continuous fun s : ℝ => a + shearWeight ε R (s, π + b, a) :=
      continuous_const.add (contDiff_shearWeight.continuous.comp (by fun_prop))
    filter_upwards [Icc_mem_nhds (show -(ε / 16) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < 1 / 5 by norm_num), (hw.tendsto 0).eventually (Ioi_mem_nhds hz)] with s hs hs'
    simp only [risingPull, Function.comp_apply]
    rw [polesUndo_lowerPole hε hε1 hs hb4]
    simp only [risingShear, bendUndo, lowerWeight_div_of_ge hε hs.1, mul_zero, zero_mul, add_zero,
      cubeDepth_of_nonneg (div_nonneg (le_of_lt hs') hε.le)]
  refine ⟨?_, ?_⟩
  · refine (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h :) :
      HasDerivAt (fun s => (risingPull ε R (s, a, b)).1) _ 0).unique ?_
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ)).congr_deriv
      (by simp) |>.congr_of_eventuallyEq
        (hev.mono fun s e => by simp only [Function.comp_apply, e]; simp [columnUndo_mk])
  · refine ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 h :) :
      HasDerivAt (fun s => (risingPull ε R (s, a, b)).2.1) _ 0).unique ?_
    exact (hasDerivAt_const (0 : ℝ) (columnAcross (π + b))).congr_of_eventuallyEq
      (hev.mono fun s e => by simp only [Function.comp_apply, e]; simp [columnUndo_mk])

/-- And the framing of the window at the upper pole. -/
theorem fderiv_risingPull_upperSlice (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {a b : ℝ}
    (hb : |b| ≤ 1 / 20) (hz : 0 < -a + shearWeight ε R (0, b, -a)) :
    (fderiv ℝ (risingPull ε R) (π, a, b) (-1, 0, 0)).1 = 5 / 12 ∧
      (fderiv ℝ (risingPull ε R) (π, a, b) (-1, 0, 0)).2.1 = 0 := by
  have hπ := pi_gt_three
  have hb4 : |b| ≤ 1 / 4 := hb.trans (by norm_num)
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hq : DifferentiableAt ℝ (risingPull ε R) ((fun s : ℝ => (π - s, a, b)) 0) :=
    (contDiffAt_risingPull (by
      dsimp only
      rw [polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ hb4]
      exact ⟨by linarith, by linarith⟩)).differentiableAt (by simp)
  have h : HasDerivAt (fun s => risingPull ε R (π - s, a, b))
      (fderiv ℝ (risingPull ε R) (π, a, b) (-1, 0, 0)) 0 := by
    have h := hq.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (π - s, a, b)) 0
      (((hasDerivAt_id (0 : ℝ)).const_sub π).prodMk ((hasDerivAt_const (0 : ℝ) a).prodMk
        (hasDerivAt_const (0 : ℝ) b)))
    simpa [Function.comp_def] using h
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), risingPull ε R (π - s, a, b) = columnUndo ε
      (s, b, -a + shearWeight ε R (s, b, -a)) := by
    have hw : Continuous fun s : ℝ => -a + shearWeight ε R (s, b, -a) :=
      continuous_const.add (contDiff_shearWeight.continuous.comp (by fun_prop))
    filter_upwards [Icc_mem_nhds (show -(ε / 16) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < 1 / 5 by norm_num), (hw.tendsto 0).eventually (Ioi_mem_nhds hz)] with s hs hs'
    simp only [risingPull, Function.comp_apply]
    rw [polesUndo_upperPole hε hε1 ⟨by linarith [hs.2], by linarith [hs.1]⟩ hb4, sub_sub_cancel]
    simp only [risingShear, bendUndo, lowerWeight_div_of_ge hε hs.1, mul_zero, zero_mul, add_zero,
      cubeDepth_of_nonneg (div_nonneg (le_of_lt hs') hε.le)]
  refine ⟨?_, ?_⟩
  · refine (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 h :) :
      HasDerivAt (fun s => (risingPull ε R (π - s, a, b)).1) _ 0).unique ?_
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (5 / 12 : ℝ)).add_const (1 / 2 : ℝ)).congr_deriv
      (by simp) |>.congr_of_eventuallyEq
        (hev.mono fun s e => by simp only [Function.comp_apply, e]; simp [columnUndo_mk])
  · refine ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 h :) :
      HasDerivAt (fun s => (risingPull ε R (π - s, a, b)).2.1) _ 0).unique ?_
    exact (hasDerivAt_const (0 : ℝ) (columnAcross b)).congr_of_eventuallyEq
      (hev.mono fun s e => by simp only [Function.comp_apply, e]; simp [columnUndo_mk])

end DefectTQFT.FRS.Horseshoe

end
