/-
The framings of the columns in the drawing with a valley.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledSlice
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ValleyColumns

/-!
# The framings of the columns in the drawing with a valley

The framing of a column is across the core and turns to the vertical over the sheet near its
field.  Drawn, it keeps to one side of the ribbon, the side of the column.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.coreCoord`: the framing across the core in the drawing.

## Main results

* `DefectTQFT.FRS.Horseshoe.coreCoord_pos`, `DefectTQFT.FRS.Horseshoe.coreCoord_neg`: its side.
* `DefectTQFT.FRS.Horseshoe.depthCoord_columnStrand`: the framing of a column.
-/

open Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε l s₀ s : ℝ}

/-! ### Derivatives in the column -/

/-- The image of a direction, from a line in it. -/
theorem fderiv_valleyPull_eq {q v ν : ℝ × ℝ × ℝ} (hG : DifferentiableAt ℝ (valleyPull ε) q)
    (h : HasDerivAt (fun t : ℝ => valleyPull ε (q + t • v)) ν 0) :
    fderiv ℝ (valleyPull ε) q v = ν := by
  have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h0 : HasFDerivAt (valleyPull ε) (fderiv ℝ (valleyPull ε) q)
      ((fun t : ℝ => q + t • v) 0) := by
    simpa using hG.hasFDerivAt
  exact ((h0.comp_hasDerivAt (f := fun t : ℝ => q + t • v) 0 hl :).unique h :)

/-- Scaling the velocity and the framing scales the place across the ribbon. -/
theorem depthCoord_smul (a c : ℝ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord (a • T) (c • ν)).re = a ^ 2 * c * (depthCoord T ν).re ∧
      (depthCoord (a • T) (c • ν)).im = a * c * (depthCoord T ν).im := by
  simp only [re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ring

/-- The line across the core at an angle. -/
theorem across_eq (u t : ℝ) :
    (u, (0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (u, 0, t) := by
  simp

/-! ### The framing across the core -/

/-- The place across the ribbon of the framing across the core, drawn, at the distance `w` from
the pole of the side `b`, with the velocity away from the pole. -/
def coreCoord (ε : ℝ) (b : Bool) (w : ℝ) : ℂ :=
  depthCoord (deriv (fun y => valleyPull ε (capAngle b - side b * y, 0, 0)) w)
    (fderiv ℝ (valleyPull ε) (capAngle b - side b * w, 0, 0) (0, 0, 1))

/-- From the drawing of the core and of the lines across it. -/
theorem coreCoord_eq (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ} {T ν : ℝ × ℝ × ℝ}
    (hx : (polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * w, 0, 0)))).2.1 ∈
      Icc 0 π)
    (hT : HasDerivAt (fun y => valleyPull ε (capAngle b - side b * y, 0, 0)) T w)
    (hν : HasDerivAt (fun t : ℝ => valleyPull ε (capAngle b - side b * w, 0, t)) ν 0) :
    coreCoord ε b w = depthCoord T ν := by
  have hd := (contDiffAt_valleyPull hε hε1
    (q := (capAngle b - side b * w, 0, 0))
    ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt (by simp)
  rw [coreCoord, hT.deriv, fderiv_valleyPull_eq hd (v := (0, 0, 1)) (ν := ν)
    (hν.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      show valleyPull ε (_ + t • _) = _
      rw [across_eq]))]

/-- Within `7 / 20` of a pole the steps before the shear turn the line across by the weight below
the slice. -/
theorem polesUndo_acrossPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w t : ℝ}
    (hw : t ^ 2 + w ^ 2 ≤ 49 / 400) (ht : |t| ≤ ε) :
    polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * w, 0, t))) =
      (w, (if b then 0 else π) + t * cos (π / 2 * lowerWeight (w / ε)),
        t * sin (π / 2 * lowerWeight (w / ε))) := by
  have hπ := pi_gt_three
  obtain ⟨w1, w2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := w) (b := 7 / 20)
    (by nlinarith [sq_nonneg t]) (by norm_num))
  obtain ⟨e1, e2⟩ := polesUndo_near_pole hε hε1 (h := w) (s := -t) (by rwa [abs_neg])
  cases b
  · have e0 : tubeUndo (capAngle false - side false * w, 0, t) = (t, π - w, 0) := by
      simp [capAngle, side, tubeUndo, planeSpin,
        tubeTurn_of_ge (show 6 / 5 ≤ π - w by linarith)]
    have h := (spirals_near (h := w) (x := π + t) (z := 0)).1 (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at h
    rw [e0, ← h, spiralsUndo_spirals, show π + t = π - -t by ring, e1]
    simp only [Bool.false_eq_true, if_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · have e0 : tubeUndo (capAngle true - side true * w, 0, t) = (-t, w, 0) := by
      simp [capAngle, side, tubeUndo, planeSpin, tubeTurn_of_le (show w ≤ 4 / 5 by linarith)]
    have h := (spirals_near (h := w) (x := t) (z := 0)).2 hw
    rw [e0, ← h, spiralsUndo_spirals, show polesUndo ε (w, t, 0) = _ from neg_neg t ▸ e2]
    simp only [if_true, zero_add]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The pull within `7 / 20` of a pole on the lines across the core. -/
theorem valleyPull_acrossPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {y t : ℝ}
    (hy : t ^ 2 + y ^ 2 ≤ 49 / 400) (ht : |t| ≤ ε) :
    valleyPull ε (capAngle b - side b * y, 0, t) = columnUndo ε
      (y + ε * cubeDepth ((t * sin (π / 2 * lowerWeight (y / ε)) + valleyRise ε y y) / ε),
        (if b then 0 else π) + t * cos (π / 2 * lowerWeight (y / ε)),
        t * sin (π / 2 * lowerWeight (y / ε)) + valleyRise ε y y) := by
  have hπ := pi_gt_three
  set xb : ℝ := if b then 0 else π with hxb
  have hxb' : xb ∈ Icc 0 π := by
    cases b <;> simp only [hxb, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
      constructor <;> linarith
  have hrise : ∀ y, valleyRise ε y (capAngle b - side b * y) = valleyRise ε y y := fun y => by
    cases b
    · simp [capAngle, side]
    · simp [capAngle, side, valleyRise, valleyShift_pi_sub]
  obtain ⟨y1, y2⟩ := abs_le.1 (abs_le_of_sq_le_sq (a := y) (b := 7 / 20)
    (by nlinarith [sq_nonneg t]) (by norm_num))
  have hc : |t * cos (π / 2 * lowerWeight (y / ε))| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)).trans ht
  have hs : |t * sin (π / 2 * lowerWeight (y / ε))| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) (abs_sin_le_one _)).trans ht
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  rw [← hrise y]
  refine valleyPull_of_place hε (w := y) (polesUndo_acrossPole hε hε1 b hy ht)
    ⟨y1, by linarith⟩ ⟨by linarith [hxb'.1], by linarith [hxb'.2]⟩ ?_
    (hs.trans (by linarith)) ?_ (Or.inl ⟨rfl, ?_⟩)
  · cases b <;> simp only [hxb, Bool.false_eq_true, if_false, if_true] <;> rw [le_abs]
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have hq : (t * cos (π / 2 * lowerWeight (y / ε))) ^ 2 + y ^ 2 ≤ 49 / 400 := by
      nlinarith [mul_le_mul_of_nonneg_left (cos_sq_le_one (π / 2 * lowerWeight (y / ε)))
        (sq_nonneg t)]
    cases b
    · simp [hxb, sliceAngle, (spirals_near (h := y) (z := 0)
        (x := π + t * cos (π / 2 * lowerWeight (y / ε)))).1 (by rwa [add_sub_cancel_left]),
        capAngle, side]
    · simp [hxb, sliceAngle, (spirals_near (h := y) (z := 0)
        (x := t * cos (π / 2 * lowerWeight (y / ε)))).2 hq, capAngle, side]
  · cases b <;> simp only [hxb, Bool.false_eq_true, if_false, if_true]
    · exact Or.inr (by rw [add_sub_cancel_left]; exact hc.trans (by linarith))
    · exact Or.inl (by rw [zero_add]; exact hc.trans (by linarith))

/-- Well below a pole the pull takes the distance along the core to the height and the line
across the core to depth and height. -/
theorem valleyPull_below (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {y t : ℝ}
    (hy : y ≤ -(ε / 4)) (hq : t ^ 2 + y ^ 2 ≤ 49 / 400) (ht : |t| ≤ ε / 16) :
    valleyPull ε (capAngle b - side b * y, 0, t) =
      columnUndo ε (-t, if b then 0 else π, y + t) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  rw [valleyPull_acrossPole hε hε1 b hq (ht.trans (by linarith)),
    (cubeWeights_of_low ((div_le_iff₀ hε).2 (by linarith))).2, mul_one, cos_pi_div_two,
    sin_pi_div_two, mul_zero, add_zero, mul_one, (valleyRise_of_le hε hy y).1,
    cubeDepth_of_le (by rw [div_le_iff₀ hε]; linarith), mul_neg, mul_div_cancel₀ _ hε.ne',
    add_comm t y]
  exact congrArg (columnUndo ε) (Prod.ext (by ring) rfl)

/-- Within `7 / 20` of a pole. -/
theorem coreCoord_nearPole (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ}
    (hw : |w| < 7 / 20) : ∃ p d, 0 < d ∧ HasDerivAt (fun y => valleyRise ε y y) p w ∧
      (coreCoord ε b w).im = d * cos (π / 2 * lowerWeight (w / ε)) * (p / (50 * ε)) ∧
      (coreCoord ε b w).re =
        -(5 / 12 * p * sin (π / 2 * lowerWeight (w / ε)) / (50 * ε) ^ 2) := by
  have hπ := pi_gt_three
  obtain ⟨w1, w2⟩ := abs_lt.1 hw
  set xb : ℝ := if b then 0 else π with hxb
  have hxb' : xb ∈ Icc 0 π := by
    cases b <;> simp only [hxb, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
      constructor <;> linarith
  obtain ⟨p, hp, -, -, -⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := w)
    ⟨w1.le, by linarith⟩
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := xb)
    ⟨by linarith [hxb'.1], by linarith [hxb'.2]⟩
  set φ := π / 2 * lowerWeight (w / ε)
  have hform := fun y t => valleyPull_acrossPole (y := y) (t := t) hε hε1 b
  set c := deriv cubeDepth (valleyRise ε w w / ε) with hc0
  have hC : HasDerivAt cubeDepth c (valleyRise ε w w / ε) :=
    (contDiff_cubeDepth.differentiable (by simp) _).hasDerivAt
  have hdepth : ∀ {z : ℝ → ℝ} {z' t : ℝ}, HasDerivAt z z' t → z t = valleyRise ε w w →
      HasDerivAt (fun t => ε * cubeDepth (z t / ε)) (c * z') t := fun {z z' t} hz e => by
    have h := (HasDerivAt.comp_of_eq t hC (hz.div_const ε) (by rw [e])).const_mul ε
    exact h.congr_deriv (by field_simp)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 + w ^ 2 ≤ 49 / 400 ∧ |t| ≤ ε := by
    refine (((show Continuous fun t : ℝ => t ^ 2 + w ^ 2 by fun_prop).tendsto' 0 (w ^ 2)
      (by simp)).eventually (Iic_mem_nhds (by nlinarith))).and ?_
    exact (continuous_abs.tendsto' 0 0 abs_zero).eventually (Iic_mem_nhds hε)
  have hT : HasDerivAt (fun y => valleyPull ε (capAngle b - side b * y, 0, 0))
      (5 / 12 * (1 + c * p), d * 0, p / (50 * ε)) w := by
    refine (hasDerivAt_columnUndo (x := fun _ => xb) hA ((hasDerivAt_id' w).add (hdepth hp rfl))
      (hasDerivAt_const w xb) hp).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds w1 w2] with y hy
    rw [hform y 0 (by nlinarith [hy.1, hy.2]) (by rw [abs_zero]; positivity)]
    simp [hxb]
  have hν : HasDerivAt (fun t : ℝ => valleyPull ε (capAngle b - side b * w, 0, t))
      (5 / 12 * (c * sin φ), d * cos φ, sin φ / (50 * ε)) 0 := by
    have hz : HasDerivAt (fun t : ℝ => t * sin φ + valleyRise ε w w) (sin φ) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const (sin φ)).add_const _).congr_deriv (one_mul _)
    refine (hasDerivAt_columnUndo (x := fun t => xb + t * cos φ) (by rwa [zero_mul, add_zero])
      ((hdepth hz (by simp)).const_add w)
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (cos φ)).const_add xb).congr_deriv (one_mul _))
      hz).congr_of_eventuallyEq ?_
    filter_upwards [hsmall] with t ht
    exact hform w t ht.1 ht.2
  have hx : (polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * w, 0, 0)))).2.1 ∈
      Icc 0 π := by
    rw [polesUndo_acrossPole hε hε1 b (by nlinarith) (by rw [abs_zero]; positivity)]
    simpa using hxb'
  refine ⟨p, d, hd, hp, ?_, ?_⟩ <;> rw [coreCoord_eq hε hε1 b hx hT hν]
  · rw [im_depthCoord]
    ring
  · rw [re_depthCoord]
    ring

/-- On the turn about a pole. -/
theorem coreCoord_turn (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ}
    (hw : w ∈ Ico (7 / 20) (13 / 10)) (hb : b = true → w < 4 / 5) :
    (coreCoord ε b w).im ≤ 0 ∧ coreCoord ε b w ≠ 0 := by
  have hπ := pi_gt_d2
  have hπ' := pi_lt_d2
  obtain ⟨w1, w2⟩ := hw
  set xb : ℝ := if b then 0 else π with hxb
  set θ := fun t : ℝ => spiralTurn (w ^ 2 + t ^ 2) with hθdef
  have hθ : HasDerivAt θ 0 0 := hasDerivAt_spiralTurn_across w
  obtain ⟨p, hp, -, -, p2⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := w)
    ⟨by linarith, by linarith⟩
  have p3 : p < 0 := p2 (by linarith) (by
    have := sin_gt_sub_cube (x := π / 2 - w) (by linarith)
    rw [sin_pi_div_two_sub] at this
    nlinarith [mul_le_mul_of_nonneg_left
      (show (π / 2 - w) ^ 2 ≤ 2 by nlinarith) (show 0 ≤ π / 2 - w by linarith)])
  obtain ⟨a, e, ha, he, a0, a1, hae⟩ := exists_hasDerivAt_pole (t := w) (by linarith)
  obtain ⟨-, h2, h3⟩ := polePlace_mem (t := w) ⟨by linarith, by linarith⟩
  have h4 : polePlace w ≤ w := mul_le_of_le_one_right (by linarith) (cos_le_one _)
  have hx0 : xb + side b * polePlace w ∈ Icc 0 π := by
    cases b <;> simp [hxb, side] <;> constructor <;> linarith
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := xb + side b * polePlace w)
    ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  have hrise : ∀ y, valleyShift ε (capAngle b - side b * y) = valleyShift ε y := fun y => by
    cases b
    · simp [capAngle, side]
    · simp [capAngle, side, valleyShift_pi_sub]
  have hform : ∀ y t : ℝ, y ∈ Ioo (3 / 10) (13 / 10) → (b = true → y < 4 / 5) → |t| < ε / 16 →
      polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * y, 0, t))) =
          (y * sin (spiralTurn (y ^ 2 + t ^ 2)) - side b * (t * cos (spiralTurn (y ^ 2 + t ^ 2))),
            xb + side b * (y * cos (spiralTurn (y ^ 2 + t ^ 2))) +
              t * sin (spiralTurn (y ^ 2 + t ^ 2)), 0) ∧
        valleyPull ε (capAngle b - side b * y, 0, t) = columnUndo ε
          (y * sin (spiralTurn (y ^ 2 + t ^ 2)) - side b * (t * cos (spiralTurn (y ^ 2 + t ^ 2))),
            xb + side b * (y * cos (spiralTurn (y ^ 2 + t ^ 2))) +
              t * sin (spiralTurn (y ^ 2 + t ^ 2)), valleyShift ε y) := by
    intro y t hy hyb ht
    obtain ⟨t1, t2⟩ := abs_lt.1 ht
    obtain ⟨y1, y2⟩ := hy
    set α := spiralTurn (y ^ 2 + t ^ 2)
    obtain ⟨c0, s0⟩ := spiralTurn_mem (y ^ 2 + t ^ 2)
    have b1 : 0 ≤ y * sin α := mul_nonneg (by linarith) s0
    have b2 : y * sin α ≤ y := mul_le_of_le_one_right (by linarith) (sin_le_one _)
    have b3 : 0 ≤ y * cos α := mul_nonneg (by linarith) c0
    have b4 : y * cos α ≤ y := mul_le_of_le_one_right (by linarith) (cos_le_one _)
    have b5 : y * sin α ≤ 3 / 5 := by
      rcases le_or_gt y (3 / 5) with h | h
      · linarith
      · rw [show α = 0 from spiralTurn_of_ge (by nlinarith [sq_nonneg t]), sin_zero, mul_zero]
        norm_num
    have a1 : |t * cos α| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)).trans ht.le
    have a2 : |t * sin α| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (abs_sin_le_one _)).trans ht.le
    obtain ⟨a11, a12⟩ := abs_le.1 a1
    obtain ⟨a21, a22⟩ := abs_le.1 a2
    have key : ∀ h x : ℝ, -(ε / 16) ≤ h → polesUndo ε (h, x, 0) = (h, x, 0) :=
      fun h x => polesUndo_of_ge hε (p := (h, x, 0))
    have e3 : spiralsUndo (tubeUndo (capAngle b - side b * y, 0, t)) =
        (y * sin α - side b * (t * cos α), xb + side b * (y * cos α) + t * sin α, 0) := by
      cases b
      · rw [show tubeUndo (capAngle false - side false * y, 0, t) = (t, π - y, 0) by
          simp [capAngle, side, tubeUndo, planeSpin,
            tubeTurn_of_ge (show 6 / 5 ≤ π - y by linarith)]]
        have e4 : spiral π (-1) (t, π - y, 0) =
            (y * sin α + t * cos α, π - y * cos α + t * sin α, 0) := by
          simp only [spiral, sub_sub_cancel_left, neg_sq, neg_one_mul, planeSpin, cos_neg,
            sin_neg, α]
          refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
        simp only [spiralsUndo, Function.comp_apply, e4, hxb, side, Bool.false_eq_true, if_false,
          neg_one_mul, sub_neg_eq_add]
        rw [spiral_of_far _ (by nlinarith [sq_nonneg (y * sin α + t * cos α)])]
        simp only [Prod.mk.injEq, and_true, true_and]
        ring
      · have hy4 := hyb rfl
        rw [show tubeUndo (capAngle true - side true * y, 0, t) = (-t, y, 0) by
          simp [capAngle, side, tubeUndo, planeSpin, tubeTurn_of_le (show y ≤ 4 / 5 by linarith)]]
        simp only [spiralsUndo, Function.comp_apply]
        rw [spiral_of_far _ (c := π) (p := (-t, y, 0)) (by nlinarith)]
        simp only [spiral, sub_zero, neg_sq, one_mul, planeSpin, hxb, side, if_true, α]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
    have hpl : polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * y, 0, t))) =
        (y * sin α - side b * (t * cos α), xb + side b * (y * cos α) + t * sin α, 0) := by
      rw [e3, key]
      cases b <;> simp [side] <;> linarith
    refine ⟨hpl, ?_⟩
    have hsl : sliceAngle (y * sin α - side b * (t * cos α),
        xb + side b * (y * cos α) + t * sin α, 0) = capAngle b - side b * y := by
      rw [sliceAngle, ← e3, spirals_spiralsUndo]
      simp [tubeUndo]
    rw [valleyPull_of_place hε (w := y) hpl ?_ ?_ ?_ (by rw [abs_zero]; positivity) hsl
      (Or.inr ⟨?_, by linarith⟩), zero_add, valleyRise_of_ge hε (by linarith), hrise,
      cubeDepth_of_nonneg (div_nonneg ((by linarith : (0 : ℝ) ≤ ε / 4).trans
        (valleyShift_ge hε y)) hε.le), mul_zero, add_zero]
    · cases b <;> simp [side] <;> constructor <;> linarith
    · cases b <;> simp [hxb, side] <;> constructor <;> linarith
    · cases b <;> simp [hxb, side, le_abs]
      · left; linarith
      · right; linarith
    · cases b <;> simp [side] <;> linarith
  have hnear : ∀ᶠ y in 𝓝 w, y ∈ Ioo (3 / 10 : ℝ) (13 / 10) ∧ (b = true → y < 4 / 5) := by
    have h1 : ∀ᶠ y in 𝓝 w, y ∈ Ioo (3 / 10 : ℝ) (13 / 10) := Ioo_mem_nhds (by linarith) w2
    refine h1.and ?_
    cases b
    · exact Eventually.of_forall fun y h => absurd h Bool.false_ne_true
    · exact (eventually_lt_nhds (hb rfl)).mono fun y h _ => h
  have hp' : HasDerivAt (valleyShift ε) p w := hp.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < w by linarith)] with y hy
    exact (valleyRise_of_ge hε (by linarith [mem_Ioi.1 hy]) y).symm)
  have hT : HasDerivAt (fun y => valleyPull ε (capAngle b - side b * y, 0, 0))
      (5 / 12 * e, d * (side b * a), p / (50 * ε)) w := by
    refine (hasDerivAt_columnUndo (x := fun y => xb + side b * polePlace y) hA he
      ((ha.const_mul (side b)).const_add xb) hp').congr_of_eventuallyEq ?_
    filter_upwards [hnear] with y hy
    rw [(hform y 0 hy.1 hy.2 (by rw [abs_zero]; positivity)).2]
    simp [polePlace, poleDepth]
  have hν : HasDerivAt (fun t : ℝ => valleyPull ε (capAngle b - side b * w, 0, t))
      (5 / 12 * (-side b * cos (θ 0)), d * sin (θ 0), 0 / (50 * ε)) 0 := by
    refine (hasDerivAt_columnUndo (x := fun t => xb + side b * (w * cos (θ t)) + t * sin (θ t))
      (by simpa [θ, polePlace] using hA) (((hθ.sin.const_mul w).sub
        (((hasDerivAt_id' (0 : ℝ)).mul hθ.cos).const_mul (side b))).congr_deriv (by simp))
      ((((hθ.cos.const_mul w).const_mul (side b)).const_add xb |>.add
        ((hasDerivAt_id' (0 : ℝ)).mul hθ.sin)).congr_deriv (by simp))
      (hasDerivAt_const (0 : ℝ) (valleyShift ε w))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with t ht
    exact (hform w t ⟨by linarith, w2⟩ hb ht).2
  have hx : (polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * w, 0, 0)))).2.1 ∈
      Icc 0 π := by
    rw [(hform w 0 ⟨by linarith, w2⟩ hb (by rw [abs_zero]; positivity)).1]
    simpa [polePlace] using hx0
  rw [coreCoord_eq hε hε1 b hx hT hν]
  have hθ0 : θ 0 = spiralTurn (w ^ 2) := by simp [θ]
  obtain ⟨c0, s0⟩ := spiralTurn_mem (w ^ 2)
  rw [hθ0]
  set σ := side b with hσ
  have hσ2 : σ * σ = 1 := by cases b <;> simp [hσ, side]
  set θ₀ := spiralTurn (w ^ 2)
  refine ⟨?_, fun h => ?_⟩
  · rw [im_depthCoord, zero_div, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd.le s0)
      (div_nonpos_of_nonpos_of_nonneg p3.le (by positivity))
  · rcases eq_or_lt_of_le w1 with hw | hw
    · have h' := congrArg Complex.im h
      rw [im_depthCoord, zero_div, zero_mul, sub_zero, Complex.zero_im] at h'
      have hs : sin θ₀ = 1 := by
        rw [show θ₀ = π / 2 from spiralTurn_of_le (by rw [← hw]; norm_num), sin_pi_div_two]
      rw [hs, mul_one] at h'
      exact (mul_neg_of_pos_of_neg hd (div_neg_of_neg_of_pos p3 (by positivity))).ne h'
    · have h' := congrArg Complex.re h
      rw [re_depthCoord, Complex.zero_re] at h'
      have hpos : 0 < d ^ 2 * a + cos θ₀ * (p / (50 * ε)) ^ 2 :=
        add_pos_of_pos_of_nonneg (mul_pos (pow_pos hd 2) (a1 hw)) (mul_nonneg c0 (sq_nonneg _))
      have key : 5 / 12 * (-σ * cos θ₀) * ((d * (σ * a)) ^ 2 + (p / (50 * ε)) ^ 2) -
          5 / 12 * e * (d * (σ * a) * (d * sin θ₀) + p / (50 * ε) * (0 / (50 * ε))) =
          -σ * (5 / 12 * (d ^ 2 * a + cos θ₀ * (p / (50 * ε)) ^ 2)) := by
        linear_combination (5 / 12 * (-σ * d ^ 2 * a)) * hae +
          (5 / 12 * (-σ * cos θ₀ * d ^ 2 * a ^ 2)) * hσ2
      rw [key] at h'
      rcases mul_eq_zero.1 h' with h'' | h''
      · rw [neg_eq_zero] at h''
        rw [h''] at hσ2
        norm_num at hσ2
      · linarith

/-- Where the half turn of the disc is used up. -/
theorem coreCoord_upperArc (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {w : ℝ}
    (hw : w ∈ Ioo (3 / 5) (13 / 10)) :
    (coreCoord ε true w).im ≤ 0 ∧ coreCoord ε true w ≠ 0 := by
  have hπ := pi_gt_d2
  obtain ⟨w1, w2⟩ := hw
  set τ := tubeTurn w with hτ
  obtain ⟨p, hp, -, -, -⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := w)
    ⟨by linarith, by linarith⟩
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := w) ⟨by linarith, by linarith⟩
  have hform : ∀ y t : ℝ, y ∈ Ioo (3 / 5) (13 / 10) → |t| < ε / 16 →
      polesUndo ε (spiralsUndo (tubeUndo (capAngle true - side true * y, 0, t))) =
          (t * cos (tubeTurn y), y, t * sin (tubeTurn y)) ∧
        valleyPull ε (capAngle true - side true * y, 0, t) = columnUndo ε
          (t * cos (tubeTurn y), y, t * sin (tubeTurn y) + valleyShift ε y) := by
    intro y t hy ht
    obtain ⟨y1, y2⟩ := hy
    set τ := tubeTurn y with hτy
    have a1 : |t * cos τ| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)).trans ht.le
    have a2 : |t * sin τ| ≤ ε / 16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (abs_sin_le_one _)).trans ht.le
    obtain ⟨a11, a12⟩ := abs_le.1 a1
    obtain ⟨a21, a22⟩ := abs_le.1 a2
    have e0 : tubeUndo (capAngle true - side true * y, 0, t) = (t * cos τ, y, t * sin τ) := by
      simp only [capAngle, side, if_true, one_mul, tubeUndo, planeSpin, sub_sub_cancel, cos_neg,
        sin_neg, ← hτy]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring
    have f0 : ∀ σ z, spiral 0 σ (t * cos τ, y, z) = (t * cos τ, y, z) := fun σ z =>
      spiral_of_far _ (by nlinarith)
    have f1 : ∀ σ z, spiral π σ (t * cos τ, y, z) = (t * cos τ, y, z) := fun σ z =>
      spiral_of_far _ (by nlinarith)
    have hpl : polesUndo ε (spiralsUndo (tubeUndo (capAngle true - side true * y, 0, t))) =
        (t * cos τ, y, t * sin τ) := by
      rw [e0, spiralsUndo, Function.comp_apply, f1, f0, polesUndo_of_ge hε a11]
    refine ⟨hpl, ?_⟩
    have hsl : sliceAngle (t * cos τ, y, 0) = π - y := by
      simp only [sliceAngle, spirals, Function.comp_apply, f0, f1]
    rw [valleyPull_of_place hε (w := y) hpl ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (le_abs.2 (Or.inr (by linarith)))
      (a2.trans (by linarith)) hsl (Or.inr ⟨by linarith, by linarith⟩),
      valleyRise_of_ge hε (by linarith), valleyShift_pi_sub,
      cubeDepth_of_nonneg (div_nonneg (by linarith [valleyShift_ge hε y]) hε.le), mul_zero,
      add_zero]
  have hp' : HasDerivAt (valleyShift ε) p w := hp.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < w by linarith)] with y hy
    exact (valleyRise_of_ge hε (by linarith [mem_Ioi.1 hy]) y).symm)
  have h0 : |(0 : ℝ)| < ε / 16 := by rw [abs_zero]; positivity
  have hT : HasDerivAt (fun y => valleyPull ε (capAngle true - side true * y, 0, 0))
      (5 / 12 * 0, d * 1, p / (50 * ε)) w := by
    refine (hasDerivAt_columnUndo (x := fun y => y) hA (hasDerivAt_const w (0 : ℝ))
      (hasDerivAt_id' w) hp').congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds w1 w2] with y hy
    rw [(hform y 0 hy h0).2]
    simp
  have hν : HasDerivAt (fun t : ℝ => valleyPull ε (capAngle true - side true * w, 0, t))
      (5 / 12 * cos τ, d * 0, sin τ / (50 * ε)) 0 := by
    refine (hasDerivAt_columnUndo (x := fun _ => w) hA
      (((hasDerivAt_id' (0 : ℝ)).mul_const (cos τ)).congr_deriv (one_mul _))
      (hasDerivAt_const (0 : ℝ) w) ((((hasDerivAt_id' (0 : ℝ)).mul_const (sin τ)).add_const
        (valleyShift ε w)).congr_deriv (one_mul _))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (Iio_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with t ht
    exact (hform w t ⟨w1, w2⟩ ht).2
  have hx : (polesUndo ε (spiralsUndo (tubeUndo (capAngle true - side true * w, 0, 0)))).2.1 ∈
      Icc 0 π := by
    rw [(hform w 0 ⟨w1, w2⟩ h0).1]
    exact ⟨by linarith, by linarith⟩
  rw [coreCoord_eq hε hε1 true hx hT hν]
  have hs : 0 ≤ sin τ := sin_nonneg_of_mem_Icc ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
    mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [im_depthCoord]
    simp only [mul_zero, zero_mul, mul_one, zero_sub, Left.neg_nonpos_iff]
    positivity
  · have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp [im_depthCoord] at h1
    simp [re_depthCoord] at h2
    have hs0 : sin τ = 0 := by
      rcases h1 with h1 | h1
      · rcases h1 with h1 | h1 <;> [exact h1; exact absurd h1 hε.ne']
      · exact absurd h1 hd.ne'
    rcases h2 with h2 | h2
    · have := sin_sq_add_cos_sq τ
      rw [hs0, h2] at this
      norm_num at this
    · nlinarith [sq_nonneg (p / (50 * ε)), pow_pos hd 2]

/-- Near the middle of the arc. -/
theorem coreCoord_middle (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ}
    (hw : w ∈ Ioo (5 / 4) (π / 2)) :
    (coreCoord ε b w).im = 0 ∧ coreCoord ε b w ≠ 0 := by
  have hπ := pi_gt_d2
  have hπ' := pi_lt_d2
  obtain ⟨w1, w2⟩ := hw
  set k := side b with hk
  have hk2 : k = 1 ∨ k = -1 := by cases b <;> simp [hk, side]
  have hang : ∀ y, capAngle b - side b * y = π / 2 + k * (π / 2 - y) := fun y => by
    cases b
    · simp [hk, capAngle, side]
    · simp [hk, capAngle, side]
      ring
  set D := k * (π / 2 - w) with hD
  obtain ⟨hD0, hD1⟩ : D ≠ 0 ∧ |D| < 7 / 20 := by
    refine ⟨mul_ne_zero (by rcases hk2 with h | h <;> simp [h]) (by linarith), ?_⟩
    rcases hk2 with h | h <;> rw [hD, h, abs_lt] <;> constructor <;> linarith
  obtain ⟨a, a', hst, hlift, hne⟩ : ∃ a a', HasDerivAt (middleStep ε) a D ∧
      HasDerivAt (middleLift ε) a' D ∧ (a ≠ 0 ∨ a' ≠ 0) := by
    rcases lt_or_gt_of_ne hD0 with h | h
    · obtain ⟨a, ha, -, a1⟩ := exists_hasDerivAt_middleStep hε (d := -D) (by linarith)
      have hst : HasDerivAt (middleStep ε) a D := by
        have := (ha.comp D (hasDerivAt_neg D)).neg
        rw [mul_neg, mul_one, neg_neg] at this
        exact this.congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [middleStep_neg])
      obtain ⟨c, hc, -, -, -⟩ := exists_hasDerivAt_valleyShift hε hε1 (D := middleStep ε (-D))
        ⟨(middleStep_le ε (by linarith)).1, (middleStep_le ε (show 0 ≤ -D by linarith)).2.trans
          (by linarith [(abs_lt.1 hD1).1])⟩
      have hc' : HasDerivAt (fun D => valleyShift ε (π / 2 + D)) (-c) (middleStep ε D) := by
        have := hc.comp_of_eq (middleStep ε D) (hasDerivAt_neg _) (by rw [middleStep_neg])
        rw [mul_neg, mul_one] at this
        exact this.congr_of_eventuallyEq
          (Eventually.of_forall fun y => (valleyShift_middle_neg ε y).symm)
      have hang : ∃ e, HasDerivAt (middleTurnAngle ε) e D ∧
          (|D| ≤ ε / 80 → e = 0) := by
        refine ⟨_, ((contDiff_middleTurnAngle hε).differentiable (by simp) D).hasDerivAt,
          fun hle => ?_⟩
        have hmax : IsLocalMax (middleTurnAngle ε) D := Eventually.of_forall fun y => by
          rw [middleTurnAngle_of_le hε hle]
          exact (middleTurnAngle_mem ε y).2
        exact hmax.deriv_eq_zero
      obtain ⟨e, he, he0⟩ := hang
      refine ⟨a, _, hst, ((hasDerivAt_id' D).mul he.sin).add
        (hc'.comp (h := middleStep ε) D hst), ?_⟩
      rcases le_or_gt |D| (ε / 80) with hle | hgt
      · right
        have ha0 : a = 0 := by
          have h2 := hst.unique ((hasDerivAt_id' D).mul he.cos)
          rw [h2, middleTurnAngle_of_le hε hle, cos_pi_div_two, he0 hle]
          ring
        rw [ha0, he0 hle, middleTurnAngle_of_le hε hle, sin_pi_div_two]
        norm_num
      · exact Or.inl (a1 (by rwa [abs_of_neg h] at hgt)).ne'
    · obtain ⟨a', ha', a'0⟩ := exists_hasDerivAt_middleLift hε hε1 h
        (by linarith [(abs_lt.1 hD1).2])
      obtain ⟨a, ha, -, -⟩ := exists_hasDerivAt_middleStep hε h
      exact ⟨a, a', ha, ha', Or.inr a'0.ne'⟩
  obtain ⟨s1, s2⟩ := abs_lt.1 hD1
  have hsb : |middleStep ε D| ≤ |D| := by
    rw [middleStep, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  obtain ⟨m1, m2⟩ := abs_le.1 hsb
  have m3 := abs_lt.1 hD1
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := π / 2 - middleStep ε D)
    ⟨by linarith, by linarith⟩
  have hT : HasDerivAt (fun y => valleyPull ε (capAngle b - side b * y, 0, 0))
      (5 / 12 * 0, d * -(a * (k * -1)), a' * (k * -1) / (50 * ε)) w := by
    have hin : HasDerivAt (fun y => k * (π / 2 - y)) (k * -1) w :=
      ((hasDerivAt_id' w).const_sub (π / 2)).const_mul k
    refine (hasDerivAt_columnUndo (x := fun y => π / 2 - middleStep ε (k * (π / 2 - y))) hA
      (hasDerivAt_const w (0 : ℝ)) ((hst.comp w hin).const_sub (π / 2))
      (hlift.comp w hin)).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 w, |k * (π / 2 - y)| < 7 / 20 :=
      ((show Continuous fun y => |k * (π / 2 - y)| by fun_prop).tendsto w).eventually
        (Iio_mem_nhds hD1)
    filter_upwards [hev] with y hy
    rw [hang, valleyPull_middle hε hε1 hy.le (by rw [abs_zero]; positivity)]
    rfl
  have hν : HasDerivAt (fun t : ℝ => valleyPull ε (capAngle b - side b * w, 0, t))
      (5 / 12 * 1, d * 0, 0 / (50 * ε)) 0 := by
    refine (hasDerivAt_columnUndo (x := fun _ => π / 2 - middleStep ε D) hA
      (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
      (hasDerivAt_const (0 : ℝ) (middleLift ε D))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually
      (Iic_mem_nhds (show (0 : ℝ) < ε / 16 by positivity))] with t ht
    rw [hang, valleyPull_middle hε hε1 hD1.le ht]
  have hx : (polesUndo ε (spiralsUndo (tubeUndo (capAngle b - side b * w, 0, 0)))).2.1 ∈
      Icc 0 π := by
    rw [hang]
    rw [((polesUndo_core hε hε1).1 ⟨by linarith, by linarith⟩)]
    obtain ⟨-, h1, h2⟩ := polePlace_mem (t := π / 2 + D) ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  rw [coreCoord_eq hε hε1 b hx hT hν]
  refine ⟨by simp [im_depthCoord], fun h => ?_⟩
  have hk0 : k ≠ 0 := by rcases hk2 with h | h <;> simp [h]
  refine ((re_depthCoord_pos (T := (5 / 12 * 0, d * -(a * (k * -1)), a' * (k * -1) / (50 * ε)))
    (ν := (5 / 12 * 1, d * 0, 0 / (50 * ε))) (mul_zero _) ?_ (by norm_num)).ne' ?_)
  · rcases hne with hne | hne
    · exact Or.inl (mul_ne_zero hd.ne' (neg_ne_zero.2 (mul_ne_zero hne (by simpa using hk0))))
    · exact Or.inr (div_ne_zero (mul_ne_zero hne (by simpa using hk0)) (by positivity))
  · rw [h, Complex.zero_re]

/-- **Between the pole and the middle** the framing across the core is on one side. -/
theorem coreCoord_pos (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ}
    (hw : w ∈ Ioo 0 (π / 2)) : (coreCoord ε b w).im ≤ 0 ∧ coreCoord ε b w ≠ 0 := by
  rcases lt_or_ge w (7 / 20) with h | h
  · obtain ⟨p, d, hd, hp, him, -⟩ :=
      coreCoord_nearPole hε hε1 b (abs_lt.2 ⟨by linarith [hw.1], h⟩)
    have hp0 : p < 0 := by
      obtain ⟨p', hp', -, -, p2⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := w)
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [hp.unique hp']
      exact p2 hw.1 (by nlinarith [one_sub_sq_div_two_le_cos (x := w), hw.1])
    have him' : (coreCoord ε b w).im < 0 := by
      rw [him, lowerWeight_div_of_ge hε (by linarith [hw.1]), mul_zero, cos_zero, mul_one]
      exact mul_neg_of_pos_of_neg hd (div_neg_of_neg_of_pos hp0 (by positivity))
    exact ⟨him'.le, fun e => by rw [e, Complex.zero_im] at him'; exact lt_irrefl _ him'⟩
  rcases lt_or_ge (5 / 4) w with h' | h'
  · obtain ⟨e, hne⟩ := coreCoord_middle hε hε1 b ⟨h', hw.2⟩
    exact ⟨e.le, hne⟩
  cases b
  · exact coreCoord_turn hε hε1 false ⟨h, by linarith⟩ fun e => absurd e Bool.false_ne_true
  · rcases lt_or_ge w (4 / 5) with h'' | h''
    · exact coreCoord_turn hε hε1 true ⟨h, by linarith⟩ fun _ => h''
    · exact coreCoord_upperArc hε hε1 ⟨by linarith, by linarith⟩

/-- **Below the pole** it is on the other. -/
theorem coreCoord_neg (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (b : Bool) {w : ℝ}
    (hw : w ∈ Ioo (-(7 / 20)) 0) : 0 ≤ (coreCoord ε b w).im ∧ coreCoord ε b w ≠ 0 := by
  obtain ⟨p, d, hd, hp, him, hre⟩ :=
    coreCoord_nearPole hε hε1 b (abs_lt.2 ⟨hw.1, by linarith [hw.2]⟩)
  have hp0 : 0 < p := by
    obtain ⟨p', hp', p0, -, -⟩ := exists_hasDerivAt_valleyRise_lower hε hε1 (u := w)
      ⟨hw.1.le, by linarith [hw.2, pi_gt_three]⟩
    rw [hp.unique hp']
    exact p0 hw.2
  set φ := π / 2 * lowerWeight (w / ε)
  have hc : 0 ≤ cos φ := by
    have h0 : 0 ≤ φ := mul_nonneg (by positivity) (smoothTransition.nonneg _)
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],
      mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩
  refine ⟨by rw [him]; positivity, fun e => ?_⟩
  have h1 : cos φ = 0 := by
    by_contra hne
    have : 0 < (coreCoord ε b w).im := by
      have : 0 < cos φ := lt_of_le_of_ne hc (Ne.symm hne)
      rw [him]
      positivity
    rw [e, Complex.zero_im] at this
    exact lt_irrefl _ this
  have h2 : sin φ ^ 2 = 1 := by
    have := sin_sq_add_cos_sq φ
    rw [h1] at this
    linarith
  have h3 : sin φ ≠ 0 := fun h => by simp [h] at h2
  rw [e, Complex.zero_re, zero_eq_neg, div_eq_zero_iff] at hre
  rcases hre with hre | hre
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hp0.ne') h3 hre
  · exact absurd hre (by positivity)

/-! ### The framing of a column -/

/-- A column is in the slab after the steps before the shear. -/
theorem polesUndo_columnStrand_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (b above : Bool)
    (hs : s ≤ 1) (hway : columnWay s ≤ if above then π / 2 else 7 / 20) :
    (polesUndo ε (spiralsUndo (tubeUndo (columnStrand b above l s₀ s)))).2.1 ∈
      Ioo (-(1 / 16)) (π + 1 / 16) := by
  have hπ := pi_gt_three
  have h0 : 0 ≤ columnWay s := mul_nonneg (by positivity) (sq_nonneg _)
  rcases le_or_gt s s₀ with h | h
  · rw [(columnStrand_of_le b above l h₀ h).1, columnTurn_eq]
    have key : ∀ u ∈ Icc (-(7 / 20) : ℝ) (π + 7 / 20),
        (polesUndo ε (spiralsUndo (tubeUndo (u, 0, 0)))).2.1 ∈
          Ioo (-(1 / 16)) (π + 1 / 16) := by
      intro u hu
      rcases le_or_gt u (π - 3 / 5) with h | h
      · rw [(polesUndo_core hε hε1).1 ⟨hu.1, h⟩]
        obtain ⟨-, h1, h2⟩ := polePlace_mem (t := u) ⟨hu.1, h⟩
        exact ⟨by linarith, by linarith⟩
      · rw [(polesUndo_core hε hε1).2 ⟨by linarith, hu.2⟩]
        obtain ⟨-, h1, h2⟩ :=
          polePlace_mem (t := π - u) ⟨by linarith [hu.2], by linarith⟩
        exact ⟨by linarith, by linarith⟩
    refine key _ ?_
    cases above <;> cases b <;> simp [capAngle, side] at hway ⊢ <;> constructor <;> linarith
  obtain ⟨hA, -, -⟩ := columnAside_mem hl h₀ hs above
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  have hw : |side above * columnWay s| ≤ ε / 16 := by
    have h1 : columnWay s ≤ ε / 16 := by
      rw [columnWay]
      nlinarith [pi_lt_d2, mul_le_mul_of_nonneg_left
        (show (1 - s) ^ 2 ≤ ε / 256 by nlinarith) (show 0 ≤ π / 2 by positivity)]
    cases above <;> simp [side, abs_of_nonneg h0, h1]
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  rw [columnStrand_eq]
  cases b
  · rw [show capAngle false - side false * (side above * columnWay s) = side above * columnWay s by
        cases above <;> simp [capAngle, side],
      polesUndo_lowerPole hε hε1 ⟨h1, by linarith⟩ (hA.trans (by linarith))]
    exact ⟨by linarith, by linarith⟩
  · rw [show capAngle true - side true * (side above * columnWay s) =
        π - side above * columnWay s by cases above <;> simp [capAngle, side],
      polesUndo_upperPole hε hε1 ⟨by linarith, by linarith⟩ (hA.trans (by linarith))]
    exact ⟨by linarith, by linarith⟩

/-- Near its pole a column keeps the form of the drawing there for nearby times too. -/
theorem eventually_valleyPull_columnStrand (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (b above : Bool) (h₀ : s₀ < 1) (hs : s ≤ 1)
    (hway : (1 - s) ^ 2 < ε / 32) :
    ∀ᶠ y in 𝓝 s, valleyPull ε (columnStrand b above l s₀ y) = columnUndo ε
      (side above * columnWay y, (if b then 0 else π) + columnAside above l s₀ y,
        columnRise ε l s₀ y) := by
  obtain ⟨hA, -, hB⟩ := columnAside_mem hl h₀ hs above
  obtain ⟨r, hr, -, -⟩ := exists_hasDerivAt_columnReach h₀ s
  obtain ⟨a, ha, -, -⟩ := exists_hasDerivAt_columnAbove hl h₀ s
  have hside : ContinuousAt (columnAside above l s₀) s := by
    refine (((((hr.continuousAt.const_mul (columnFactor above)).div_const 2).sub
      ((((CapPiece.contDiff_fieldShift 8).continuous.continuousAt).comp
        hr.continuousAt).const_mul (5 / 2 : ℝ))).const_mul (l / 16))).congr
      (Eventually.of_forall fun y => ?_)
    simp [columnAside, CapPiece.fieldMap]
  filter_upwards [((show Continuous fun y : ℝ => (1 - y) ^ 2 by fun_prop).tendsto s).eventually
    (Iio_mem_nhds hway), ha.continuousAt.eventually (Iio_mem_nhds (show _ < 4 * ε by linarith)),
    hside.abs.eventually (Iio_mem_nhds (show _ < 1 / 20 by linarith))] with y y1 y2 y3
  have y1' : (1 - y) ^ 2 < ε / 32 := y1
  have h0 : 0 ≤ columnWay y := mul_nonneg (by positivity) (sq_nonneg _)
  have h1 : |side above * columnWay y| ≤ ε / 16 := by
    have : columnWay y ≤ ε / 16 := by
      rw [columnWay]
      nlinarith [pi_lt_d2, mul_le_mul_of_nonneg_left y1'.le (show 0 ≤ π / 2 by positivity)]
    cases above <;> simp [side, abs_of_nonneg h0, this]
  have h2 : 0 ≤ columnAbove l s₀ y := by
    have := columnReach_nonneg h₀ y
    have := smoothTransition.nonneg (5 / 4 * columnReach s₀ y)
    simp only [columnAbove, CapPiece.fieldShift]
    positivity
  rw [columnStrand_eq, valleyPull_nearPole hε hε1 b h1 ⟨h2, le_of_lt y2⟩ (le_of_lt y3)]
  have : valleyShift ε (side above * columnWay y) = valleyShift ε (columnWay y) := by
    cases above <;> simp [side, valleyShift_neg]
  rw [this, columnRise]

/-- **The framing of a column** is on the side of the column and never along it. -/
theorem depthCoord_columnStrand (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (h₀ : s₀ < 1) (hs₀ : (1 - s₀) ^ 2 ≤ ε / 256) (b above : Bool)
    (hs : s ≤ 1) (hway : columnWay s < if above then π / 2 else 7 / 20) :
    let c := depthCoord (deriv (valleyPull ε ∘ columnStrand b above l s₀) s)
      (fderiv ℝ (valleyPull ε) (columnStrand b above l s₀ s) (columnFraming b above s₀ s))
    0 ≤ side above * c.im ∧ c ≠ 0 := by
  intro c
  have hπ := pi_gt_three
  have hσ : side above * side above = 1 := by cases above <;> simp [side]
  rcases lt_or_ge (ε / 64) ((1 - s) ^ 2) with hfar | hnear
  · -- along the core
    have hss : s < s₀ := by
      by_contra hn
      nlinarith [not_lt.1 hn]
    set w := side above * columnWay s with hw
    have hway0 : 0 < columnWay s :=
      mul_pos (by positivity) (lt_trans (by positivity) hfar)
    have hst : columnStrand b above l s₀ s = (capAngle b - side b * w, 0, 0) := by
      rw [(columnStrand_of_le b above l h₀ hss.le).1, columnTurn_eq]
    set Φ := fun y => valleyPull ε (capAngle b - side b * y, 0, 0) with hΦ
    have hdiff : DifferentiableAt ℝ Φ w := by
      have hq : DifferentiableAt ℝ (valleyPull ε) (capAngle b - side b * w, 0, 0) :=
        hst ▸ (contDiffAt_valleyPull hε hε1
          (polesUndo_columnStrand_mem hε hε1 hl hlε h₀ hs₀ b above hs hway.le)).differentiableAt
          (by simp)
      have hp : DifferentiableAt ℝ (fun y => (capAngle b - side b * y, (0 : ℝ), (0 : ℝ))) w := by
        fun_prop
      exact DifferentiableAt.comp (f := fun y => (capAngle b - side b * y, (0 : ℝ), (0 : ℝ))) w hq
        hp
    set a := side above * -(π * (1 - s)) with ha
    have hT : HasDerivAt (valleyPull ε ∘ columnStrand b above l s₀) (a • deriv Φ w) s := by
      refine (hdiff.hasDerivAt.scomp (h := fun y => side above * columnWay y) s
        ((hasDerivAt_columnWay s).const_mul (side above))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hss] with y hy
      simp only [Function.comp_apply, (columnStrand_of_le b above l h₀ (le_of_lt hy)).1,
        columnTurn_eq, hΦ]
    have hνe : fderiv ℝ (valleyPull ε) (columnStrand b above l s₀ s)
        (columnFraming b above s₀ s) =
          side above • fderiv ℝ (valleyPull ε) (capAngle b - side b * w, 0, 0) (0, 0, 1) := by
      rw [hst, (columnStrand_of_le b above l h₀ hss.le).2, ← map_smul]
      simp
    have hc : c = depthCoord (a • deriv Φ w)
        (side above • fderiv ℝ (valleyPull ε) (capAngle b - side b * w, 0, 0) (0, 0, 1)) := by
      simp only [c, hT.deriv, hνe]
    obtain ⟨hre, him⟩ := depthCoord_smul a (side above) (deriv Φ w)
      (fderiv ℝ (valleyPull ε) (capAngle b - side b * w, 0, 0) (0, 0, 1))
    rw [← hc] at hre him
    change c.re = a ^ 2 * side above * (coreCoord ε b w).re at hre
    change c.im = a * side above * (coreCoord ε b w).im at him
    have ha0 : a ≠ 0 := by
      have : 0 < π * (1 - s) := mul_pos pi_pos (by nlinarith)
      cases above <;> simp [ha, side, this.ne']
    have hspec : 0 ≤ a * (coreCoord ε b w).im ∧ coreCoord ε b w ≠ 0 := by
      have h1 : 0 ≤ π * (1 - s) := mul_nonneg pi_pos.le (by linarith)
      cases above
      · simp only [Bool.false_eq_true, if_false] at hway
        simp only [hw, ha, side, Bool.false_eq_true, if_false, neg_one_mul] at ha0 ⊢
        obtain ⟨e, hne⟩ := coreCoord_neg hε hε1 b (w := -columnWay s)
          ⟨by linarith, by linarith⟩
        exact ⟨by rw [neg_neg]; exact mul_nonneg h1 e, hne⟩
      · simp only [if_true] at hway
        simp only [hw, ha, side, if_true, one_mul] at ha0 ⊢
        obtain ⟨e, hne⟩ := coreCoord_pos hε hε1 b (w := columnWay s) ⟨hway0, hway⟩
        exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 h1) e, hne⟩
    refine ⟨?_, fun e => hspec.2 ?_⟩
    · rw [him, show side above * (a * side above * (coreCoord ε b w).im) =
        side above * side above * (a * (coreCoord ε b w).im) by ring, hσ, one_mul]
      exact hspec.1
    · have hs0 : side above ≠ 0 := by cases above <;> simp [side]
      rw [e, Complex.zero_re] at hre
      rw [e, Complex.zero_im] at him
      exact Complex.ext (by simpa [ha0, hs0] using hre.symm) (by simpa [ha0, hs0] using him.symm)
  -- near the pole
  have hway' : (1 - s) ^ 2 < ε / 32 := by linarith
  obtain ⟨av, q, p, hav, a0, hq, q0, hp, hpa, p0⟩ :=
    exists_hasDerivAt_columnRise hε hε1 hl h₀ hs hway'.le
  set σ := side above with hσdef
  set xb : ℝ := if b then 0 else π with hxb
  obtain ⟨hA0, hB0, hB1⟩ := columnAside_mem hl h₀ hs above
  obtain ⟨A1, A2⟩ := abs_le.1 hA0
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := xb + columnAside above l s₀ s)
    (by cases b <;> simp [hxb] <;> constructor <;> linarith)
  have hside : Differentiable ℝ (columnAside above l s₀) := by
    intro y
    obtain ⟨r, hr, -, -⟩ := exists_hasDerivAt_columnReach h₀ y
    have := (hr.differentiableAt.const_mul (columnFactor above)).div_const 2 |>.sub
      ((((CapPiece.contDiff_fieldShift 8).differentiable (by simp) _).comp y
        hr.differentiableAt).const_mul (5 / 2 : ℝ)) |>.const_mul (l / 16)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [columnAside, CapPiece.fieldMap]
  have hw' : ∀ {y : ℝ}, (1 - y) ^ 2 < ε / 32 → |σ * columnWay y| < ε / 17 := fun {y} hy => by
    have h0 : 0 ≤ columnWay y := mul_nonneg (by positivity) (sq_nonneg _)
    have h1 : columnWay y < ε / 17 := by
      rw [columnWay]
      nlinarith [pi_lt_d2, mul_lt_mul_of_pos_left hy (show 0 < π / 2 by positivity)]
    cases above <;> simp [hσdef, side, abs_of_nonneg h0, h1]
  have hshift : ∀ h, valleyShift ε (σ * h) = valleyShift ε h := fun h => by
    cases above <;> simp [hσdef, side, valleyShift_neg]
  set v := deriv (columnAside above l s₀) s
  have hT : HasDerivAt (valleyPull ε ∘ columnStrand b above l s₀)
      (5 / 12 * (σ * -(π * (1 - s))), d * v, p / (50 * ε)) s := by
    refine (hasDerivAt_columnUndo (x := fun y => xb + columnAside above l s₀ y) hA
      ((hasDerivAt_columnWay s).const_mul σ) ((hside s).hasDerivAt.const_add xb)
      hp).congr_of_eventuallyEq ?_
    filter_upwards [eventually_valleyPull_columnStrand hε hε1 hl hlε b above h₀ hs hway'] with y hy
    exact hy
  set lean := columnLean s₀ s with hlean
  obtain ⟨le0, le1⟩ : 0 ≤ lean ∧ lean ≤ 1 := by
    rw [hlean, columnLean]
    constructor <;>
      linarith [smoothTransition.nonneg (4 * ((s - s₀) / (1 - s₀)) - 2),
        smoothTransition.le_one (4 * ((s - s₀) / (1 - s₀)) - 2)]
  have hline : HasDerivAt (fun t : ℝ => valleyPull ε (columnStrand b above l s₀ s +
      t • columnFraming b above s₀ s))
      (5 / 12 * (1 - lean), d * (σ * lean), σ * q * (1 - lean) / (50 * ε)) 0 := by
    have hh : HasDerivAt (fun t : ℝ => σ * columnWay s + t * (1 - lean)) (1 - lean) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const (1 - lean)).const_add _).congr_deriv (one_mul _)
    have hx : HasDerivAt (fun t : ℝ => xb + (columnAside above l s₀ s + t * (σ * lean)))
        (σ * lean) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (σ * lean)).const_add _).const_add _).congr_deriv
        (one_mul _)
    have hq' : HasDerivAt (valleyShift ε) (σ * q) (σ * columnWay s) := by
      have h := hq.comp_of_eq (σ * columnWay s) ((hasDerivAt_id' _).const_mul σ)
        (by rw [← mul_assoc, hσ, one_mul])
      rw [mul_one, mul_comm] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => (hshift y).symm)
    have hz : HasDerivAt (fun t : ℝ => columnAbove l s₀ s +
        valleyShift ε (σ * columnWay s + t * (1 - lean))) (σ * q * (1 - lean)) 0 :=
      (hq'.comp_of_eq 0 hh (by simp)).const_add _
    refine (hasDerivAt_columnUndo (by simpa using hA) hh hx hz).congr_of_eventuallyEq ?_
    have hsm : ∀ᶠ t in 𝓝 (0 : ℝ), |σ * columnWay s + t * (1 - lean)| < ε / 16 ∧
        |columnAside above l s₀ s + t * (σ * lean)| < 1 / 20 := by
      refine (((show Continuous fun t : ℝ => |σ * columnWay s + t * (1 - lean)| by
        fun_prop).tendsto' 0 _ rfl).eventually (Iio_mem_nhds ?_)).and
        (((show Continuous fun t : ℝ => |columnAside above l s₀ s + t * (σ * lean)| by
          fun_prop).tendsto' 0 _ rfl).eventually (Iio_mem_nhds ?_))
      · rw [zero_mul, add_zero]
        linarith [hw' hway']
      · rw [zero_mul, add_zero]
        linarith
    filter_upwards [hsm] with t ⟨t1, t2⟩
    rw [← valleyPull_nearPole hε hε1 b t1.le ⟨hB0, by linarith⟩ t2.le, columnStrand_eq]
    simp only [columnFraming, ← hlean, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
      add_zero, hσdef]
    congr 1
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · ring
    · rfl
  have hdiffat : DifferentiableAt ℝ (valleyPull ε) (columnStrand b above l s₀ s) :=
    (contDiffAt_valleyPull hε hε1
      (polesUndo_columnStrand_mem hε hε1 hl hlε h₀ hs₀ b above hs hway.le)).differentiableAt
      (by simp)
  have hv : 0 < 1 - lean → 0 < v := by
    intro hpos
    have hx : 1 / 2 < (s - s₀) / (1 - s₀) := by
      by_contra hn
      rw [hlean, columnLean, smoothTransition.zero_of_nonpos (by linarith)] at hpos
      linarith
    have hev' : columnAside above l s₀ =ᶠ[𝓝 s] fun y =>
        l / 16 * (columnFactor above * ((y - s₀) / (1 - s₀)) / 2 - 5 / 2) := by
      have hc : Continuous fun y : ℝ => (y - s₀) / (1 - s₀) := by fun_prop
      filter_upwards [(hc.tendsto s).eventually (Ioi_mem_nhds hx)] with y hy
      have hy' : (1 : ℝ) / 2 < (y - s₀) / (1 - s₀) := hy
      simp [columnAside, CapPiece.fieldMap, CapPiece.fieldShift, columnReach,
        smoothTransition.one_of_one_le (show 1 ≤ 2 * ((y - s₀) / (1 - s₀)) by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 8 * ((y - s₀) / (1 - s₀)) by linarith)]
    have : v = l / 16 * (columnFactor above * (1 / (1 - s₀)) / 2) := by
      simp only [v, hev'.deriv_eq]
      exact (((((((hasDerivAt_id' s).sub_const s₀).div_const _).const_mul _).div_const 2
        ).sub_const _).const_mul _).deriv
    rw [this]
    have h1 : 0 < 1 - s₀ := by linarith
    cases above <;> simp [columnFactor] <;> positivity
  have hc : c = depthCoord (5 / 12 * (σ * -(π * (1 - s))), d * v, p / (50 * ε))
      (5 / 12 * (1 - lean), d * (σ * lean), σ * q * (1 - lean) / (50 * ε)) := by
    simp only [c, hT.deriv, fderiv_valleyPull_eq hdiffat hline]
  have e50 : 0 < 50 * ε := by positivity
  have him : σ * c.im = d * (lean * p + (1 - lean) * (-q) * v) / (50 * ε) := by
    rw [hc, im_depthCoord]
    linear_combination (d * lean * p / (50 * ε) - q * (1 - lean) * d * v / (50 * ε)) * hσ
  have hterm : 0 ≤ (1 - lean) * (-q) * v := by
    rcases eq_or_lt_of_le (sub_nonneg.2 le1) with h | h
    · rw [← h, zero_mul, zero_mul]
    · exact mul_nonneg (mul_nonneg h.le (neg_nonneg.2 q0)) (hv h).le
  refine ⟨?_, fun e => ?_⟩
  · rw [him]
    have := add_nonneg (mul_nonneg le0 p0.le) hterm
    positivity
  · rw [e, Complex.zero_im, mul_zero] at him
    have hzero : lean * p + (1 - lean) * (-q) * v = 0 := by
      have := him.symm
      simpa [hd.ne', e50.ne'] using this
    have hlean0 : lean = 0 := by
      have : lean * p = 0 := by linarith [mul_nonneg le0 p0.le]
      exact (mul_eq_zero.1 this).resolve_right p0.ne'
    have hre : c.re = 5 / 12 * ((d * v) ^ 2 + p / (50 * ε) * (av / (50 * ε))) := by
      rw [hc, re_depthCoord, hlean0]
      linear_combination (5 / 12 * (p / (50 * ε)) / (50 * ε)) * hpa +
        (5 / 12 * π * (1 - s) * q * (p / (50 * ε)) / (50 * ε)) * hσ
    have hv0 := hv (by rw [hlean0]; norm_num)
    have : 0 < c.re := by rw [hre]; positivity
    rw [e, Complex.zero_re] at this
    exact lt_irrefl _ this

end DefectTQFT.FRS.Horseshoe

end
