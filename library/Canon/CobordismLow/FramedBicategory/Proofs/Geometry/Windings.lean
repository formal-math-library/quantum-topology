import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.FoldIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles

/-!
# The turns of the standard one-arc bordisms

The coevaluation framed along its fold in the sense `k` is the coevaluation turned `-k` times.

## Main results

* `CobordismLow.FramedModel.nonempty_coevFold_iso_stateTurn`.
-/

open Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

namespace FramedModel

open Canon.Bord2 (sheet elbowFn)

/-- The value on which the fold field of the coevaluation turns the tangential one, seen after
undoing the turn `π y` and half a turn more: it avoids the closed left half of the axis. -/
def foldTip (x : ℝ × ℝ) : ℂ :=
  let c := Real.cos (π * x.2)
  let s := Real.sin (π * x.2)
  let d := deriv (fun t ↦ -elbowFn t) x.1
  let N := (d * d + 4 * (1 - 2 * x.2) ^ 2) / 4
  ⟨d * (c ^ 2 + N * s ^ 2), -(1 - 2 * x.2 + d * s * c * (1 - N))⟩

/-- The tip is continuous. -/
theorem continuous_foldTip : Continuous foldTip := by
  have hd : Continuous fun x : ℝ × ℝ ↦ deriv (fun t ↦ -elbowFn t) x.1 :=
    ((contDiff_infty_iff_deriv.1 Canon.Bord2.contDiff_elbowFn.neg).2.continuous).comp
      continuous_fst
  have hc : Continuous fun x : ℝ × ℝ ↦ Real.cos (π * x.2) := by fun_prop
  have hs : Continuous fun x : ℝ × ℝ ↦ Real.sin (π * x.2) := by fun_prop
  have hN : Continuous fun x : ℝ × ℝ ↦
      (deriv (fun t ↦ -elbowFn t) x.1 * deriv (fun t ↦ -elbowFn t) x.1 +
        4 * (1 - 2 * x.2) ^ 2) / 4 :=
    ((hd.mul hd).add (by fun_prop)).div_const 4
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    ((hd.mul ((hc.pow 2).add (hN.mul (hs.pow 2)))).prodMk
      (((continuous_const.sub (continuous_const.mul continuous_snd)).add
        (((hd.mul hs).mul hc).mul (continuous_const.sub hN))).neg))).congr fun _ ↦ rfl

/-- On the coevaluation the tip is nonzero with nonnegative real part. -/
theorem foldTip_mem_slitPlane {t y : ℝ} (h : (2 * y - 1) ^ 2 = -elbowFn t) :
    foldTip (t, y) ∈ Complex.slitPlane := by
  have hderiv : deriv (fun t ↦ -elbowFn t) t = -deriv elbowFn t := deriv.neg
  set d := deriv (fun t ↦ -elbowFn t) t with hd
  have hd0 : 0 ≤ d := by
    rw [hderiv]
    linarith [Canon.Bord2.deriv_elbowFn_nonpos t]
  have hd1 : 1 - 2 * y = 0 → 0 < d := fun hy ↦ by
    rw [hderiv, neg_pos]
    refine (Canon.Bord2.deriv_elbowFn_nonpos t).lt_of_ne (Canon.Bord2.deriv_elbowFn_ne_zero ?_)
    rw [show elbowFn t = -((2 * y - 1) ^ 2) by linarith, show 2 * y - 1 = 0 by linarith]
    norm_num
  set N := (d * d + 4 * (1 - 2 * y) ^ 2) / 4 with hN
  have hN0 : 0 < N := by
    by_cases hy : 1 - 2 * y = 0
    · nlinarith [hd1 hy, mul_pos (hd1 hy) (hd1 hy)]
    · nlinarith [sq_pos_of_ne_zero hy, mul_self_nonneg d]
  have hp : 0 < Real.cos (π * y) ^ 2 + N * Real.sin (π * y) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (π * y), sq_nonneg (Real.sin (π * y)),
      sq_nonneg (Real.cos (π * y)), mul_nonneg hN0.le (sq_nonneg (Real.sin (π * y)))]
  rcases hd0.eq_or_lt with h0 | h0
  · refine Or.inr fun him ↦ ?_
    have hy : 1 - 2 * y ≠ 0 := fun hy ↦ (hd1 hy).ne h0
    simp only [foldTip, ← hd, ← h0] at him
    exact hy (by linarith [show -(1 - 2 * y + 0 * Real.sin (π * y) * Real.cos (π * y) *
      (1 - (0 * 0 + 4 * (1 - 2 * y) ^ 2) / 4)) = 0 from him])
  · refine Or.inl ?_
    simp only [foldTip, ← hd, ← hN]
    exact mul_pos h0 hp

/-- The angle of the change of frame from the coevaluation to the one folded in the sense `k`,
normalised to be zero near the first axis point. -/
def coevFoldAngle (k : ℤˣ) (x : ℝ × Ambient) : ℝ :=
  ((k : ℤ) : ℝ) *
    (π * Canon.firstCoord x.2 + π / 2 + (foldTip (x.1, Canon.firstCoord x.2)).arg - 2 * π)

/-- On the coevaluation the angle `coevFoldAngle` is that of the change to the folded frame. -/
theorem isAngle_coevFoldAngle (k : ℤˣ) {x : ℝ × Ambient}
    (hb : (2 * Canon.firstCoord x.2 - 1) ^ 2 = -elbowFn x.1) :
    IsAngle (foldChange (fun t ↦ -elbowFn t) k (x.1, Canon.firstCoord x.2))
      (coevFoldAngle k x) := by
  set w := foldTip (x.1, Canon.firstCoord x.2) with hw
  have hslit : w ∈ Complex.slitPlane := foldTip_mem_slitPlane hb
  refine ⟨‖w‖, norm_pos_iff.2 (Complex.slitPlane_ne_zero hslit), ?_⟩
  have hre := Complex.norm_mul_cos_arg w
  have him := Complex.norm_mul_sin_arg w
  set α := w.arg with hα
  simp only [coevFoldAngle, ← hw, ← hα]
  set y := Canon.firstCoord x.2
  have hw0 := congrArg Complex.re hw
  have hw1 := congrArg Complex.im hw
  simp only [foldTip] at hw0 hw1
  rw [hw0] at hre
  rw [hw1] at him
  have hcs := Real.sin_sq_add_cos_sq (π * y)
  rw [show π * y + π / 2 + α - 2 * π = (π * y + α + π / 2) - 2 * π by ring]
  rcases Int.units_eq_one_or k with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, Real.cos_sub_two_pi, Real.sin_sub_two_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [Real.sin_add, Real.cos_add, foldChange, Units.val_one, Int.cast_one, one_mul,
      sub_self, zero_div, zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set d := deriv (fun t ↦ -elbowFn t) x.1
    set N := (d * d + 4 * (1 - 2 * y) ^ 2) / 4
    constructor
    · linear_combination Real.sin (π * y) * hre + Real.cos (π * y) * him +
        d * Real.sin (π * y) * N * hcs
    · linear_combination -Real.cos (π * y) * hre + Real.sin (π * y) * him -
        d * Real.cos (π * y) * hcs
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      Real.cos_neg, Real.sin_neg, Real.cos_sub_two_pi, Real.sin_sub_two_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [Real.sin_add, Real.cos_add, foldChange, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [show π * ((1 - -1) / 2 + -1 * y) = π - π * y by ring, Real.cos_pi_sub,
      Real.sin_pi_sub]
    set d := deriv (fun t ↦ -elbowFn t) x.1
    set N := (d * d + 4 * (1 - 2 * y) ^ 2) / 4
    constructor
    · linear_combination Real.sin (π * y) * hre + Real.cos (π * y) * him +
        d * Real.sin (π * y) * N * hcs
    · linear_combination Real.cos (π * y) * hre - Real.sin (π * y) * him +
        d * Real.cos (π * y) * hcs

/-- On the coevaluation the change to the folded frame keeps the orientation. -/
theorem det2_foldChange_pos (k : ℤˣ) {τ y : ℝ} (hb : (2 * y - 1) ^ 2 = -elbowFn τ) :
    0 < det2 (foldChange (fun t ↦ -elbowFn t) k (τ, y)) := by
  have hs := foldTip_mem_slitPlane hb
  set d := deriv (fun t ↦ -elbowFn t) τ with hd
  have e : det2 (foldChange (fun t ↦ -elbowFn t) k (τ, y)) =
      (1 - 2 * y) ^ 2 + d * (d * ((d * d + 4 * (1 - 2 * y) ^ 2) / 4)) := by
    simp only [det2, foldChange, Matrix.cons_val_zero, Matrix.cons_val_one, ← hd,
      Matrix.cons_val_fin_one]
    rcases Int.units_eq_one_or k with rfl | rfl <;> push_cast <;>
      linear_combination ((1 - 2 * y) ^ 2 + d * (d * ((d * d + 4 * (1 - 2 * y) ^ 2) / 4))) *
        Real.sin_sq_add_cos_sq _
  rw [e]
  by_cases hy : 1 - 2 * y = 0
  · have hd0 : d ≠ 0 := fun h0 ↦ by
      rcases hs with h | h <;> simp [foldTip, ← hd, h0, hy] at h
    have : 0 < d * d := mul_self_pos.2 hd0
    rw [hy]
    nlinarith
  · nlinarith [sq_pos_of_ne_zero hy, mul_nonneg (mul_self_nonneg d)
      (show 0 ≤ (d * d + 4 * (1 - 2 * y) ^ 2) / 4 by nlinarith [mul_self_nonneg d])]

/-- The coevaluation folded in the sense `k` is the coevaluation turned `-k` times. -/
theorem nonempty_coevFold_iso_stateTurn (k : ℤˣ) :
    Nonempty (coevFold k ≅ stateTurn (-(k : ℤ))) := by
  have hband : ∀ q ∈ coev.toSurface.carrier,
      (2 * Canon.firstCoord q.2.2 - 1) ^ 2 = -elbowFn q.2.1 := fun q hq ↦ by
    have h := hq.1
    simp only [bandCoords_apply, sheet, timeFn] at h
    linarith
  have hch : ∀ q ∈ coev.toSurface.carrier,
      FramedSurface.changeMatrix coev.toSurface (coevFold k).toSurface q =
        foldChange (fun t ↦ -elbowFn t) k (q.2.1, Canon.firstCoord q.2.2) := fun q hq ↦ by
    refine FramedSurface.changeMatrix_eq hq ?_
    funext i
    change recombine _ ((tangentialFraming isRegularFunction_neg_elbowFn).surface.frame q) i =
      (foldBand isRegularFunction_neg_elbowFn k).surface.frame q i
    rw [BandFraming.frame_surface (foldBand isRegularFunction_neg_elbowFn k) hq,
      ← recombine_foldChange isRegularFunction_neg_elbowFn k (bandCoords q)]
    simp only [recombine, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [BandFraming.frame_surface (tangentialFraming isRegularFunction_neg_elbowFn) hq]
    rfl
  have hangle : ∀ q ∈ coev.toSurface.carrier, IsAngle
      (foldChange (fun t ↦ -elbowFn t) k (q.2.1, Canon.firstCoord q.2.2))
      (coevFoldAngle k q.2) := fun q hq ↦ isAngle_coevFoldAngle k (hband q hq)
  refine FramedBordism.nonempty_iso_rotate (M := coev) (N := coevFold k)
    (φ := coevFoldAngle k) rfl (fun q hq ↦ ?_)
    (fun x hx ↦ ContinuousAt.continuousWithinAt ?_) (fun q hq ↦ (hch q hq).symm ▸ hangle q hq)
    _ (isWholeNearEnds_stateAngle (-(k : ℤ))) (a := 1 / 4) (b := 7 / 8) (by norm_num)
    fun x hx hxt ↦ ?_
  · rw [hch q hq]
    exact det2_foldChange_pos k (hband q hq)
  · have hc : Continuous fun x : ℝ × Ambient ↦ foldTip (x.1, Canon.firstCoord x.2) :=
      continuous_foldTip.comp (by fun_prop)
    have harg : ContinuousAt (fun x : ℝ × Ambient ↦
        (foldTip (x.1, Canon.firstCoord x.2)).arg) x :=
      ContinuousAt.comp (g := Complex.arg)
        (Complex.continuousAt_arg (foldTip_mem_slitPlane (hband ((0 : ℝ), x) hx))) hc.continuousAt
    exact continuousAt_const.mul ((((continuousAt_const.mul
      (Canon.firstCoord.continuous.comp continuous_snd).continuousAt).add continuousAt_const).add
        harg).sub continuousAt_const)
  · have hb := hband ((0 : ℝ), x) hx
    simp only at hb
    rcases hxt with h | h
    · exfalso
      rw [Canon.Bord2.elbowFn_of_le h.le] at hb
      nlinarith [sq_nonneg (2 * Canon.firstCoord x.2 - 1)]
    · have hd : deriv (fun t ↦ -elbowFn t) x.1 = 0 := by
        have he : (fun t ↦ -elbowFn t) =ᶠ[𝓝 x.1] fun _ ↦ (1 : ℝ) :=
          (eventually_gt_nhds (show 3 / 4 < x.1 by linarith)).mono fun s hs ↦ by
            simp only [Canon.Bord2.elbowFn_of_ge hs.le, neg_neg]
        rw [he.deriv_eq, deriv_const]
      rw [stateAngle_of_ge h.le]
      rcases coev_curve_of_gt hx (show 3 / 4 < x.1 by linarith) with e | e
      · have ha : (foldTip (x.1, 0)).arg = -(π / 2) := by
          rw [show foldTip (x.1, 0) = -Complex.I by
            apply Complex.ext <;> norm_num [foldTip, hd]]
          exact Complex.arg_neg_I
        simp [coevFoldAngle, e, ha]
      · have ha : (foldTip (x.1, 1)).arg = π / 2 := by
          rw [show foldTip (x.1, 1) = Complex.I by
            apply Complex.ext <;> norm_num [foldTip, hd]]
          exact Complex.arg_I
        simp [coevFoldAngle, e, ha, Canon.firstCoord_firstAxis]
        ring

end FramedModel

end CobordismLow
