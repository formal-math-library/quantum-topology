/-
The rectangles of the drawing of the ring and the legs of those of the window.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingCurves
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PullDomain
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArc
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledSlice
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Stagewise

/-!
# The rectangles of the drawing of the ring

In the drawing the five rectangles of the picture of the ring are upright in the plane of the
centres and inside the cube.  A curve of the window at the lower pole is drawn in that plane with
a positive depth of the framing, so its legs are seen at the slots of the window.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_hasDerivAt_windowCurve`,
  `DefectTQFT.FRS.Horseshoe.windowFraming_depth`: a curve of the window in the drawing.
* `DefectTQFT.FRS.Horseshoe.ring_boxes`: the rectangles and the legs.
-/

open Set Filter RibbonGraphB
open Real hiding smoothStep smoothStep_of_le smoothStep_of_ge monotone_smoothStep
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open Net (Plane)
open CapPiece (apexWidth apexHeight loop segTime loopVel hasDerivAt_loop)

variable {ε R l w : ℝ}

/-! ### The heights in the column -/

/-- The slab lies in the column. -/
theorem columnLevel_mem (hε : 0 < ε) {z : ℝ} (hz : |z| < 25 * ε) :
    columnLevel ε z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hz
  have hc : 0 < 50 * ε := by positivity
  have h1' : -(1 / 2) < z / (50 * ε) := by rw [lt_div_iff₀ hc]; linarith
  have h2' : z / (50 * ε) < 1 / 2 := by rw [div_lt_iff₀ hc]; linarith
  constructor <;> simp only [columnLevel] <;> linarith

/-! ### A curve of the window -/

/-- A curve of the window at the lower pole in the drawing. -/
theorem exists_hasDerivAt_windowCurve (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) {z : ℝ → Plane} {v : Plane} {s : ℝ} (hz : HasDerivAt z v s)
    (h0 : |z s 0| < 16) (h1 : |z s 1 - 3| < 16) :
    ∃ d > 0, HasDerivAt (fun t => risingPull ε R (windowPlace false l 3 (z t)))
      (0, d * (l * v 0), l * v 1 / (50 * ε)) s := by
  obtain ⟨b0, b1⟩ := abs_lt.1 h0
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (x := π + l * z s 0)
    ⟨by nlinarith [pi_gt_three], by nlinarith⟩
  have hc : ∀ i : Fin 2, HasDerivAt (fun t => z t i) (v i) s := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hz
  have hy := hA.comp s (((hc 0).const_mul l).const_add π)
  have hh : HasDerivAt (fun t => columnLevel ε (l * (z t 1 - 3) + ε / 4))
      (l * v 1 / (50 * ε)) s :=
    (((((hc 1).sub_const 3).const_mul l).add_const (ε / 4)).div_const (50 * ε)).add_const (1 / 2)
  refine ⟨d, hd, ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hy.prodMk hh)).congr_of_eventuallyEq ?_⟩
  have hn0 := (hc 0).continuousAt.abs.eventually_lt continuousAt_const h0
  have hn1 := ((hc 1).continuousAt.sub continuousAt_const).abs.eventually_lt continuousAt_const h1
  filter_upwards [hn0, hn1] with t e0 e1
  exact risingPull_window hε hε1 hl hlε (le_of_lt e0) (le_of_lt e1)

/-- The framing of the window has a positive depth in the drawing. -/
theorem windowFraming_depth (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) {z : Plane} (h0 : |z 0| < 16) (h1 : |z 1 - 3| < 16) :
    (fderiv ℝ (risingPull ε R) (windowPlace false l 3 z) (windowFraming false)).1 = 5 / 12 := by
  obtain ⟨b0, b1⟩ := abs_lt.1 h0
  obtain ⟨a0, a1⟩ := abs_lt.1 h1
  have e : windowPlace false l 3 z = (0, l * (z 1 - 3), l * z 0) := by
    simp [windowPlace, capAngle, side]
  have e' : windowFraming false = ((1, 0, 0) : ℝ × ℝ × ℝ) := by simp [windowFraming, side]
  rw [e, e']
  have hb : |l * z 0| ≤ 1 / 20 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine (fderiv_risingPull_lowerSlice hε hε1 hb ?_).1
  rw [shearWeight_slice hε (show |π + l * z 0 - π| ≤ 1 / 20 by rwa [add_sub_cancel_left])
    (abs_le.2 ⟨by nlinarith, by nlinarith⟩)]
  nlinarith

/-- The loop is in the region of the window that the pull draws as it is. -/
theorem loop_near (t : ℝ) : |loop t 0| < 16 ∧ |loop t 1 - 3| < 16 := by
  rw [CapPiece.loop_zero_apply, CapPiece.loop_one_apply, CapPiece.height, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [cos_le_one t, neg_one_le_cos t, sin_le_one t, neg_one_le_sin t]

/-! ### The rectangles -/

private theorem place_smooth {a k : ℝ} (hk : 0 < k)
    (h : ∀ y ∈ Icc (-(1 / 20) : ℝ) (21 / 20), a + k * y ∈ Ioo (-(1 / 8)) (π + 1 / 8)) :
    ContDiff ℝ ∞ (fun x => columnAcross (a + k * stepClamp x)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (fun x => columnAcross (a + k * stepClamp x)) x := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => (contDiffAt_columnAcross (h _ (stepClamp_mem x))).comp
    (f := fun x => a + k * stepClamp x) x
    (contDiff_const.add (contDiff_const.mul contDiff_stepClamp)).contDiffAt, fun x hx => ?_⟩
  obtain ⟨d, hd, hA⟩ := exists_hasDerivAt_columnAcross (h _ (stepClamp_mem x))
  have hc : HasDerivAt stepClamp 1 x := (hasDerivAt_id x).congr_of_eventuallyEq <| by
    filter_upwards [Icc_mem_nhds (show -(1 / 100) < x by linarith [hx.1])
      (show x < 101 / 100 by linarith [hx.2])] with y hy using stepClamp_of_mem hy
  have hQ : HasDerivAt (fun y => columnAcross (a + k * stepClamp y)) (d * (k * 1)) x :=
    HasDerivAt.comp (h₂ := columnAcross) (h := fun y => a + k * stepClamp y) x hA
      ((hc.const_mul k).const_add a)
  rw [hQ.deriv, _root_.mul_one]
  exact mul_pos hd hk

private theorem window_bounds (hl : 0 < l) (hlε : l ≤ ε / 64) (i : Fin 4) :
    (∀ y ∈ Icc (-(1 / 20) : ℝ) (21 / 20),
      |l * (apexCorner i 0 + 2 * apexWidth i * y)| ≤ ε / 8) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, |l * (apexCorner i 1 + 2 * apexHeight i * t - 3)| ≤ ε / 8 := by
  have h3 : √3 < 2 := (sqrt_lt' two_pos).2 (by norm_num)
  have h3' := sqrt_nonneg (3 : ℝ)
  constructor <;> intro y hy <;> rw [abs_mul, abs_of_pos hl]
  · refine (mul_le_mul hlε (?_ : _ ≤ (8 : ℝ)) (abs_nonneg _) (by linarith)).trans_eq (by ring)
    rw [abs_le]
    fin_cases i <;> simp [apexCorner, CapPiece.place, apexWidth] <;> constructor <;>
      linarith [hy.1, hy.2]
  · refine (mul_le_mul hlε (?_ : _ ≤ (8 : ℝ)) (abs_nonneg _) (by linarith)).trans_eq (by ring)
    rw [abs_le]
    fin_cases i <;> simp [apexCorner, CapPiece.place, apexHeight] <;> constructor <;>
      linarith [hy.1, hy.2]

private theorem windowBox (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (i : Fin 4) :
    (ContDiff ℝ ∞ (windowBoxPlace l i) ∧ ContDiff ℝ ∞ (windowBoxLevel ε l i)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (windowBoxPlace l i) x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (windowBoxLevel ε l i) t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, windowBoxPlace l i x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, windowBoxLevel ε l i t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hQ, hZ⟩ := window_bounds hl hlε i
  obtain ⟨hW, hH, -⟩ := CapPiece.apex_pos i
  have e : windowBoxPlace l i = fun x =>
      columnAcross (π + l * apexCorner i 0 + l * (2 * apexWidth i) * stepClamp x) :=
    funext fun x => congrArg columnAcross (by ring)
  obtain ⟨hs, hp⟩ := place_smooth (a := π + l * apexCorner i 0) (k := l * (2 * apexWidth i))
    (by positivity) fun y hy => by
      obtain ⟨a, b⟩ := abs_le.1 (hQ y hy)
      constructor <;> linarith [pi_gt_three]
  rw [← e] at hs hp
  refine ⟨⟨hs, by unfold windowBoxLevel columnLevel; fun_prop⟩, hp, fun t _ => ?_,
    fun x hx => ?_, fun t ht => ?_⟩
  · have hd := (((((((hasDerivAt_id t).const_mul (2 * apexHeight i)).const_add
      (apexCorner i 1)).sub_const 3).const_mul l).const_add (ε / 4)).div_const
        (50 * ε)).add_const (1 / 2 : ℝ)
    rw [show windowBoxLevel ε l i = _ from rfl]
    refine lt_of_lt_of_eq ?_ hd.deriv.symm
    positivity
  · obtain ⟨a, b⟩ := abs_le.1 (hQ _ (stepClamp_mem x))
    exact columnAcross_mem ⟨by linarith [pi_gt_three], by linarith⟩
  · obtain ⟨a, b⟩ := abs_le.1 (hZ t ht)
    exact columnLevel_mem hε (abs_lt.2 ⟨by linarith, by linarith⟩)

private theorem handleBox (hε : 0 < ε) (hw : 0 < w) (hw' : w ≤ 1 / 100) :
    (ContDiff ℝ ∞ (ringBoxPlace l w 4) ∧ ContDiff ℝ ∞ (ringBoxLevel ε l 4)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (ringBoxPlace l w 4) x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (ringBoxLevel ε l 4) t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ringBoxPlace l w 4 x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ringBoxLevel ε l 4 t ∈ Ioo (0 : ℝ) 1 := by
  have e : ringBoxPlace l w 4 = fun x => columnAcross (-(w / 2) + w * stepClamp x) :=
    funext fun x => congrArg columnAcross (by ring)
  obtain ⟨hs, hp⟩ := place_smooth (a := -(w / 2)) (k := w) hw fun y hy => by
    constructor <;> nlinarith [hy.1, hy.2, pi_gt_three]
  rw [← e] at hs hp
  have eZ : ringBoxLevel ε l 4 = fun t => columnLevel ε (-(16 * ε) + 4 * ε * t) := rfl
  refine ⟨⟨hs, by rw [eZ]; unfold columnLevel; fun_prop⟩, hp, fun t _ => ?_, fun x hx => ?_,
    fun t ht => ?_⟩
  · have hd := ((((hasDerivAt_id t).const_mul (4 * ε)).const_add (-(16 * ε))).div_const
      (50 * ε)).add_const (1 / 2 : ℝ)
    rw [eZ]
    refine lt_of_lt_of_eq ?_ hd.deriv.symm
    positivity
  · rw [e]
    refine columnAcross_mem ⟨?_, ?_⟩ <;>
      nlinarith [(stepClamp_mem x).1, (stepClamp_mem x).2, pi_gt_three]
  · exact columnLevel_mem hε (abs_lt.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)

/-- A rectangle of the drawing is upright. -/
theorem isUprightBox_ringPulledSquare (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (hw : 0 < w) (hw' : w ≤ 1 / 100) (c : Fin 5) :
    IsUprightBox (ringPulledSquare ε l w c) (ringBoxPlace l w c) (ringBoxLevel ε l c) ∧
      ∀ q ∈ unitSquare, ringPulledSquare ε l w c q ∈ openCube := by
  have key : (ContDiff ℝ ∞ (ringBoxPlace l w c) ∧ ContDiff ℝ ∞ (ringBoxLevel ε l c)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (ringBoxPlace l w c) x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (ringBoxLevel ε l c) t) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ringBoxPlace l w c x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ringBoxLevel ε l c t ∈ Ioo (0 : ℝ) 1 := by
    fin_cases c
    exacts [windowBox hε hε1 hl hlε 0, windowBox hε hε1 hl hlε 1, windowBox hε hε1 hl hlε 2,
      windowBox hε hε1 hl hlε 3, handleBox hε hw hw']
  obtain ⟨hs, hp, hz, hQ, hZ⟩ := key
  exact ⟨⟨fun q => rfl, hs, hp, hz⟩,
    fun q hq => ⟨⟨⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩,
      hQ _ hq.1⟩, hZ _ hq.2⟩⟩

/-! ### The legs -/

/-- A rising curve in the plane of the centres makes a leg of an upright rectangle. -/
private theorem legAt {γ : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : ℝ → ℝ} {v : ℝ × ℝ × ℝ}
    {e top : Bool} {x : ℝ} (hbox : IsUprightBox κ Q Z) (hx : x ∈ Icc (0 : ℝ) 1)
    (hpt : γ (level e) = (1 / 2, Q x, Z (level top))) (hd : HasDerivAt γ v (level e))
    (hv : v.1 = 0) (hv' : 0 < v.2.2) (he : outward e * outward top = -1) :
    IsLegAt γ (fun _ => (1, 0, 0)) κ e top x := by
  have hQ := hbox.rising x hx
  have hZ := hbox.climbing (level top) (by cases top <;> simp [level])
  have hos : -outward e = outward top := by
    cases e <;> cases top <;> simp [outward] at he ⊢ <;> norm_num at he
  refine ⟨by rw [hpt, hbox.eq], ⟨outward top * v.2.1 / deriv Q x,
    v.2.2 / deriv Z (level top), div_pos hv' hZ, ?_⟩, ?_⟩
  · rw [hd.deriv, hbox.fderiv_apply, hbox.fderiv_apply, hos]
    refine Prod.ext (by simp [hv]) (Prod.ext ?_ ?_) <;> simp <;> field_simp
  · simp only [hbox.fderiv_apply, det3, zero_mul, one_mul, mul_zero, zero_sub, sub_zero,
      mul_one, add_zero, mul_neg, neg_neg]
    exact mul_pos hQ hZ

/-- A leg at a rectangle of the window. -/
private theorem windowLeg (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    {γ : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {i : Fin 4} {z : ℝ → Plane} {v : Plane}
    (hκ : IsUprightBox κ (windowBoxPlace l i) (windowBoxLevel ε l i)) {e top : Bool} {x : ℝ}
    (hγ : γ = fun t => risingPull ε R (windowPlace false l 3 (z t)))
    (hz : HasDerivAt z v (level e)) (h0 : |z (level e) 0| < 16) (h1 : |z (level e) 1 - 3| < 16)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hz0 : z (level e) 0 = apexCorner i 0 + 2 * apexWidth i * x)
    (hz1 : z (level e) 1 = apexCorner i 1 + 2 * apexHeight i * level top) (hv : 0 < v 1)
    (he : outward e * outward top = -1) :
    IsLegAt γ (fun _ => (1, 0, 0)) κ e top x := by
  subst hγ
  obtain ⟨d, -, hd⟩ := exists_hasDerivAt_windowCurve (R := R) hε hε1 hl hlε hz h0 h1
  refine legAt hκ (Ioo_subset_Icc_self hx) ?_ hd rfl (show 0 < l * v 1 / (50 * ε) by positivity) he
  show risingPull ε R (windowPlace false l 3 (z (level e))) = _
  rw [risingPull_window hε hε1 hl hlε h0.le h1.le, windowBoxPlace, windowBoxLevel,
    stepClamp_of_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩, hz0, hz1]
  refine Prod.ext rfl (Prod.ext rfl (congrArg _ ?_))
  ring

/-- A leg from a segment of the loop. -/
private theorem segmentLeg (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    {r : Fin 8} {σ : Fin 4} (hr : ringTubePlace ε R l r =
      fun s => windowPlace false l 3 (loop (segTime true σ s)))
    (hfr : ringTubeFraming ε R l r = fun _ => windowFraming false)
    (hb : ringBlend ε r = fun _ => 0) {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {i : Fin 4}
    (hκ : IsUprightBox κ (windowBoxPlace l i) (windowBoxLevel ε l i)) {e top : Bool} {θ : ℝ}
    (hθ : segTime true σ (level e) = θ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hθ0 : 2 * cos θ = apexCorner i 0 + 2 * apexWidth i * x)
    (hθ1 : CapPiece.height (sin θ) = apexCorner i 1 + 2 * apexHeight i * level top)
    (hv : 0 < CapPiece.segDir σ * ((2 - 4 * sin θ) * cos θ))
    (he : outward e * outward top = -1) :
    IsLegAt (ringPulled ε R l r) (fun _ => (1, 0, 0)) κ e top x ∧
      0 < (ringPulledFraming ε R l r (level e)).1 := by
  subst hθ
  have hd := (hasDerivAt_loop (segTime true σ (level e))).scomp (level e)
    (((hasDerivAt_id (level e)).const_mul
      (CapPiece.segDir σ * CapPiece.segLength true σ)).const_add (CapPiece.segStart true σ))
  obtain ⟨h0, h1⟩ := loop_near (segTime true σ (level e))
  refine ⟨windowLeg (R := R) hε hε1 hl hlε hκ (funext fun s => ?_) hd h0 h1 hx
    (by rw [Function.comp_apply]; exact hθ0) ((CapPiece.loop_one_apply _).trans hθ1) ?_ he, ?_⟩
  · rw [ringPulled, hr]
    rfl
  · show 0 < (CapPiece.segDir σ * CapPiece.segLength true σ * 1) *
      loopVel (segTime true σ (level e)) 1
    rw [_root_.mul_one, mul_comm (CapPiece.segDir σ), mul_assoc]
    exact mul_pos (CapPiece.segLength_pos true σ) hv
  · rw [ringPulledFraming, hr, hfr, hb]
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    rw [windowFraming_depth hε hε1 hl hlε h0 h1]
    norm_num

/-- The exit leaves the upper vertex. -/
private theorem exitLeg (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hbox : IsUprightBox (ringPulledSquare ε l w 1) (windowBoxPlace l 1)
      (windowBoxLevel ε l 1)) :
    IsLegAt (ringPulled ε R l 6) (fun _ => (1, 0, 0)) (ringPulledSquare ε l w 1) false true
        (1 / 2) ∧
      0 < (ringPulledFraming ε R l 6 (level false)).1 := by
  have hk : 1000 < 25 * ε / l - 2 - apexHeight 1 := by
    have : 1600 ≤ 25 * ε / l := (le_div_iff₀ hl).2 (by linarith)
    norm_num [apexHeight]
    linarith
  have hz : HasDerivAt (fun s => (!₂[0, exitTime ε l s] : Plane))
      ((25 * ε / l - 2 - apexHeight 1) • !₂[0, 1]) (level false) :=
    ((((hasDerivAt_id' (level false)).const_mul (25 * ε / l - 2 - apexHeight 1)).const_add
      (5 + apexHeight 1)).smul_const (!₂[0, 1] : Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => by
          ext j
          fin_cases j <;> simp [exitTime]) |>.congr_deriv (by simp)
  refine ⟨windowLeg (R := R) hε hε1 hl hlε hbox rfl hz (by simp) ?_ ⟨by norm_num, by norm_num⟩
    ?_ ?_ (by simp; linarith) (by simp [outward]), by simp [ringPulledFraming, ringBlend]⟩
  · simp [exitTime, level, apexHeight, abs_lt]
    constructor <;> norm_num
  · simp [apexCorner, CapPiece.place, apexWidth]
    norm_num
  · simp [exitTime, level, apexCorner, CapPiece.place, apexHeight]
    norm_num

/-- The middle leg leaves the lower vertex. -/
private theorem middleLeg (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64)
    (hbox : IsUprightBox (ringPulledSquare ε l w 0) (windowBoxPlace l 0)
      (windowBoxLevel ε l 0)) :
    IsLegAt (ringPulled ε R l 3) (fun _ => (1, 0, 0)) (ringPulledSquare ε l w 0) false true
        (1 / 2) ∧
      0 < (ringPulledFraming ε R l 3 (level false)).1 := by
  have hl : 0 < l := by linarith
  set H := apexHeight 0 with hH
  have hH' : H = 148 / 625 := rfl
  -- the abscissa begins on the vertical and falls
  have hg0 : middleTime ε R l 0 = l * (2 - H) := by
    rw [middleTime, smoothStep_of_le (by norm_num) le_rfl,
      smoothStep_of_le (by norm_num) (by norm_num)]
    ring
  have hg : HasDerivAt (middleTime ε R l) (-(29 / 10 * R)) 0 := by
    have hs : HasDerivAt (smoothStep 0 (17 / 100)) 0 0 := by
      have h := ((RibbonGraphB.contDiff_smoothStep 0 (17 / 100)).differentiable
        (by simp) 0).hasDerivAt
      have hmin : IsLocalMin (smoothStep 0 (17 / 100)) 0 := Eventually.of_forall fun t => by
        rw [smoothStep_of_le (by norm_num) (le_refl (0 : ℝ))]
        exact smoothStep_nonneg _ _ _
      rwa [hmin.deriv_eq_zero] at h
    have h := (((((hasDerivAt_id' (0 : ℝ)).sub_const (19 / 100)).const_mul (29 / 10 : ℝ)).const_sub
      (4 / 5)).const_mul R).add
        ((hs.const_sub 1).const_mul (l * (2 - H) - R * middleProfile 0))
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)] with t ht
    rw [mem_Iio] at ht
    simp only [middleTime, Pi.add_apply, ← hH]
    rw [middleProfile, smoothStep_of_le (show (12 / 19 : ℝ) < 131 / 200 by norm_num) (by linarith),
      smoothStep_of_le (show (7 / 10 : ℝ) < 1 by norm_num) (by linarith)]
    ring
  have hx0 : 4 / 5 * R < l * (2 - H) ∧ l * (2 - H) < ε / 4 := by
    rw [hH']; constructor <;> linarith
  have hγ : ringPulled ε R l 3 =ᶠ[𝓝 0] fun t =>
      ((1 / 2 : ℝ), (3 / 4 : ℝ), columnLevel ε (ε / 4 - middleTime ε R l t)) := by
    filter_upwards [hg.continuousAt.eventually (Icc_mem_nhds (hg0 ▸ hx0.1) (hg0 ▸ hx0.2))] with t ht
    exact (arcPulled_line hε hε1 hR (by linarith)).1 _ ht
  have hd : HasDerivAt (ringPulled ε R l 3) (0, 0, 29 / 10 * R / (50 * ε)) 0 := by
    have h : HasDerivAt (fun t =>
        ((1 / 2 : ℝ), (3 / 4 : ℝ), columnLevel ε (ε / 4 - middleTime ε R l t)))
        (0, 0, 29 / 10 * R / (50 * ε)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (3 / 4 : ℝ)).prodMk
        (((hg.const_sub (ε / 4)).div_const (50 * ε)).add_const (1 / 2 : ℝ) |>.congr_deriv
          (by rw [neg_neg])))
    exact h.congr_of_eventuallyEq hγ
  refine ⟨legAt hbox ⟨by norm_num, by norm_num⟩ ?_ (by simpa [level] using hd) rfl
    (by show 0 < 29 / 10 * R / (50 * ε); positivity) (by simp [outward]), ?_⟩
  · show ringPulled ε R l 3 0 = _
    rw [hγ.self_of_nhds]
    dsimp only
    rw [hg0, windowBoxPlace, windowBoxLevel,
      stepClamp_of_mem ⟨by norm_num, by norm_num⟩]
    refine Prod.ext rfl (Prod.ext ?_ (congrArg (columnLevel ε) ?_))
    · rw [show apexCorner 0 0 + 2 * apexWidth 0 * (1 / 2) = 0 by
        norm_num [apexCorner, CapPiece.place, apexWidth], mul_zero, add_zero, columnAcross_pi]
    · simp [level, apexCorner, CapPiece.place, ← hH]
      ring
  · show 0 < ((1 - smoothStep (9 / 10) (19 / 20) 0) •
      fderiv ℝ (risingPull ε R) (arcPlace R (middleTime ε R l 0))
        (arcFraming R (middleTime ε R l 0)) +
      smoothStep (9 / 10) (19 / 20) 0 • ((1, 0, 0) : ℝ × ℝ × ℝ)).1
    obtain ⟨e1, e2⟩ := arcPlace_of_le hR (hg0 ▸ hx0.1.le)
    rw [smoothStep_of_le (by norm_num) (by norm_num), sub_zero, one_smul, zero_smul, add_zero,
      e1, e2, hg0, show ((1 / (l * (2 - H)), 0, 0) : ℝ × ℝ × ℝ) =
        (1 / (l * (2 - H))) • ((1, 0, 0) : ℝ × ℝ × ℝ) by simp, map_smul, Prod.smul_fst, smul_eq_mul]
    have hpos : 0 < l * (2 - H) := by linarith [hx0.1]
    refine mul_pos (div_pos one_pos hpos) ?_
    rw [(fderiv_risingPull_lowerSlice hε hε1 (b := 0) (by norm_num) ?_).1]
    · norm_num
    · rw [shearWeight_slice hε (by norm_num) (abs_le.2 ⟨by linarith [hx0.2], by linarith⟩)]
      linarith [hx0.2]

/-- The cosines at the slots. -/
private theorem slot_cos :
    cos (arcsin (24 / 25 : ℝ)) = 7 / 25 ∧ cos (arcsin (3 / 5 : ℝ)) = 4 / 5 ∧
      91 / 100 < cos (arcsin (2 / 5 : ℝ)) ∧ cos (arcsin (2 / 5 : ℝ)) < 92 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [cos_arcsin]
  · rw [show (1 : ℝ) - (24 / 25) ^ 2 = (7 / 25) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  · rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  · exact (lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (sqrt_lt' (by norm_num)).2 (by norm_num)

variable (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l) (hlε : l ≤ ε / 64)
  (hw : 0 < w) (hwR : w < 3 / 5 * R)
include hε hε1 hR hRl hlε hw hwR

/-- **The rectangles of the drawing and the legs of those of the window.** -/
theorem ring_boxes :
    (∀ c, IsUprightBox (ringPulledSquare ε l w c) (ringBoxPlace l w c) (ringBoxLevel ε l c)) ∧
    (∀ c, ∀ q ∈ unitSquare, ringPulledSquare ε l w c q ∈ openCube) ∧
    (ringBoxLevel ε l 4 1 < ringBoxLevel ε l 0 0 ∧
      ringBoxLevel ε l 0 1 < columnLevel ε (ε / 4) ∧
      columnLevel ε (ε / 4) < columnLevel ε (ε / 4 + 12 * R) ∧
      columnLevel ε (ε / 4 + 12 * R) ≤ ringBoxLevel ε l 1 0 ∧
      ringBoxLevel ε l 1 1 < ringBoxLevel ε l 2 0 ∧
      ringBoxLevel ε l 1 1 < ringBoxLevel ε l 3 0) ∧
    (columnAcross (π - 1 / 10) ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧
      (ringBoxPlace l w 4 1 < 3 / 4 ∧ columnAcross (π - 1 / 10) ≤ ringBoxPlace l w 0 0 ∧
        columnAcross (π - 1 / 10) ≤ ringBoxPlace l w 1 0 ∧
        columnAcross (π - 1 / 10) ≤ ringBoxPlace l w 2 0 ∧
        ringBoxPlace l w 2 1 < 3 / 4 ∧ 3 / 4 < ringBoxPlace l w 3 0)) ∧
    ∀ c : Fin 5, c ≠ 4 → ∀ top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (LegData ε R l w c top) (ringColumnLegs c top) xs := by
  have hl : 0 < l := by linarith
  have hw' : w ≤ 1 / 100 := by linarith
  have hbox := fun c => isUprightBox_ringPulledSquare hε hε1 hl hlε hw hw' c
  have hπ := pi_gt_three
  have h3 : √3 < 174 / 100 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3' : 173 / 100 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have hc1 : stepClamp 1 = 1 := stepClamp_of_mem ⟨by norm_num, by norm_num⟩
  have hc0 : stepClamp 0 = 0 := stepClamp_of_mem ⟨by norm_num, by norm_num⟩
  refine ⟨fun c => (hbox c).1, fun c => (hbox c).2, ?_, ?_, ?_⟩
  · have hm : StrictMono (columnLevel ε) := fun a b h =>
      add_lt_add_left (div_lt_div_of_pos_right h (by positivity)) _
    refine ⟨hm ?_, hm ?_, hm (by linarith), hm.monotone ?_, hm ?_, hm ?_⟩ <;>
      simp [apexCorner, CapPiece.place, apexHeight] <;> nlinarith
  · have hm := strictMonoOn_columnAcross
    obtain ⟨W0, -⟩ := window_bounds hl hlε 0
    obtain ⟨W1, -⟩ := window_bounds hl hlε 1
    obtain ⟨W2, -⟩ := window_bounds hl hlε 2
    have hI : ∀ {x : ℝ}, -(1 / 100) ≤ x → x ≤ π + 1 / 100 → x ∈ Ioo (-(1 / 8)) (π + 1 / 8) :=
      fun h h' => ⟨by linarith, by linarith⟩
    have hP : π - 1 / 10 ∈ Ioo (-(1 / 8)) (π + 1 / 8) := hI (by linarith) (by linarith)
    have hlow : ∀ {i : Fin 4}, (∀ y ∈ Icc (-(1 / 20) : ℝ) (21 / 20),
        |l * (apexCorner i 0 + 2 * apexWidth i * y)| ≤ ε / 8) →
        columnAcross (π - 1 / 10) ≤ windowBoxPlace l i 0 := fun {i} W => by
      obtain ⟨a, b⟩ := abs_le.1 (W 0 ⟨by norm_num, by norm_num⟩)
      rw [windowBoxPlace, hc0]
      exact (hm hP (hI (by linarith) (by linarith)) (by linarith)).le
    rw [← columnAcross_zero, ← columnAcross_pi]
    have h0 : (0 : ℝ) ∈ Ioo (-(1 / 8)) (π + 1 / 8) := hI (by norm_num) (by linarith)
    have hp : π ∈ Ioo (-(1 / 8)) (π + 1 / 8) := hI (by linarith) (by linarith)
    refine ⟨⟨hm h0 hP (by linarith), hm hP hp (by linarith)⟩, ?_, hlow W0, hlow W1, hlow W2, ?_, ?_⟩
    · show columnAcross (w * (stepClamp 1 - 1 / 2)) < _
      rw [hc1]
      exact hm (hI (by linarith) (by linarith)) hp (by linarith)
    · show columnAcross (π + l * (apexCorner 2 0 + 2 * apexWidth 2 * stepClamp 1)) < _
      rw [hc1]
      refine hm (hI ?_ ?_) hp ?_ <;> simp [apexCorner, CapPiece.place, apexWidth] <;> nlinarith
    · show _ < columnAcross (π + l * (apexCorner 3 0 + 2 * apexWidth 3 * stepClamp 0))
      rw [hc0]
      refine hm hp (hI ?_ ?_) ?_ <;> simp [apexCorner, CapPiece.place, apexWidth] <;> nlinarith
  intro c hc top
  have hB : ∀ c, IsUprightBox (ringPulledSquare ε l w c) (ringBoxPlace l w c)
      (ringBoxLevel ε l c) := fun c => (hbox c).1
  obtain ⟨c24, c35, cb, cb'⟩ := slot_cos
  obtain ⟨-, s24, s35, s25⟩ := CapPiece.sin_arcsin_slot
  fin_cases c <;> cases top <;> simp only [ringColumnLegs, Fin.isValue, ne_eq] at hc ⊢
  -- the lower vertex
  · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, .nil⟩
  · refine ⟨[1 / 58, 1 / 2, 57 / 58], by norm_num [List.sortedLT_iff_pairwise], by norm_num,
      .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
    · refine segmentLeg hε hε1 hl hlε (σ := 3) rfl rfl rfl (hB 0)
        (θ := -π + arcsin (24 / 25)) ?_ ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, CapPiece.leftAngle, level, cos_add,
          sin_add, c24, s24, CapPiece.height, apexCorner, CapPiece.place, apexWidth, apexHeight] <;>
        norm_num
    · exact middleLeg hε hε1 hR hRl hlε (hB 0)
    · refine segmentLeg hε hε1 hl hlε (σ := 0) rfl rfl rfl (hB 0)
        (θ := -arcsin (24 / 25)) ?_ ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, level, c24, s24, CapPiece.height,
          apexCorner, CapPiece.place, apexWidth, apexHeight] <;>
        norm_num
  -- the upper vertex
  · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, .nil⟩
  · refine ⟨[1 / 58, 1 / 2, 57 / 58], by norm_num [List.sortedLT_iff_pairwise], by norm_num,
      .cons ?_ (.cons ?_ (.cons ?_ .nil))⟩
    · refine segmentLeg hε hε1 hl hlε (σ := 2) rfl rfl rfl (hB 1)
        (θ := π - arcsin (24 / 25)) ?_ ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, level, c24, s24, CapPiece.height,
          apexCorner, CapPiece.place, apexWidth, apexHeight] <;>
        norm_num
    · exact exitLeg hε hε1 hl hlε (hB 1)
    · refine segmentLeg hε hε1 hl hlε (σ := 1) rfl rfl rfl (hB 1)
        (θ := arcsin (24 / 25)) ?_ ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, level, c24, s24, CapPiece.height,
          apexCorner, CapPiece.place, apexWidth, apexHeight] <;>
        norm_num
  -- the two edges
  · set cc := cos (arcsin (2 / 5 : ℝ))
    refine ⟨[(√3 + 3 / 20 - 2 * cc) * (10 / 3), (√3 + 3 / 20 - 8 / 5) * (10 / 3)], ?_, ?_,
      .cons ?_ (.cons ?_ .nil)⟩
    · simp [List.sortedLT_iff_pairwise]
      linarith
    · intro y hy
      simp at hy
      rcases hy with rfl | rfl <;> constructor <;> linarith
    · refine segmentLeg hε hε1 hl hlε (σ := 3) rfl rfl rfl (hB 2)
        (θ := -π - arcsin (2 / 5)) ?_ ⟨by linarith, by linarith⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, CapPiece.segLength, CapPiece.leftAngle,
          level, cos_sub, sin_sub, s25, CapPiece.height, apexCorner, CapPiece.place, apexWidth,
          apexHeight] <;> linarith
    · refine segmentLeg hε hε1 hl hlε (σ := 2) rfl rfl rfl (hB 2)
        (θ := π - arcsin (3 / 5)) ?_ ⟨by linarith, by linarith⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, CapPiece.segLength, level, c35, s35,
          CapPiece.height, apexCorner, CapPiece.place, apexWidth, apexHeight] <;> linarith
  · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, .nil⟩
  · set cc := cos (arcsin (2 / 5 : ℝ))
    refine ⟨[(8 / 5 - √3 + 3 / 20) * (10 / 3), (2 * cc - √3 + 3 / 20) * (10 / 3)], ?_, ?_,
      .cons ?_ (.cons ?_ .nil)⟩
    · simp [List.sortedLT_iff_pairwise]
      linarith
    · intro y hy
      simp at hy
      rcases hy with rfl | rfl <;> constructor <;> linarith
    · refine segmentLeg hε hε1 hl hlε (σ := 1) rfl rfl rfl (hB 3)
        (θ := arcsin (3 / 5)) ?_ ⟨by linarith, by linarith⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, CapPiece.segLength, level, c35, s35,
          CapPiece.height, apexCorner, CapPiece.place, apexWidth, apexHeight] <;> linarith
    · refine segmentLeg hε hε1 hl hlε (σ := 0) rfl rfl rfl (hB 3)
        (θ := arcsin (2 / 5)) ?_ ⟨by linarith, by linarith⟩ ?_ ?_ ?_ (by simp [outward]) <;>
        simp [segTime, CapPiece.segStart, CapPiece.segDir, CapPiece.segLength, level, s25,
          CapPiece.height, apexCorner, CapPiece.place, apexWidth, apexHeight] <;> linarith
  · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, .nil⟩
  -- the coupon of the handle
  · exact absurd rfl hc
  · exact absurd rfl hc

end DefectTQFT.FRS.Horseshoe

end
