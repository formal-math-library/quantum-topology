/-
The segments of the loop of the window and the exit in the drawing of the ring.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingBoxes
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target

/-!
# The segments in the drawing of the ring

Four ribbons of the drawing run along the loop of the window and the exit runs up from its top.
They lie in the plane of the centres, rise, and are framed on the side of the depth.  Where two
segments on one side of the middle have the same height, the one from the bottom is outside.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.ring_segments`: the segments and the exit in the drawing.
-/

open Set Real Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

open CapPiece (loop segTime segStart segDir segLength leftAngle height apexHeight apexWidth)
open Net (Plane)

variable {ε R l w : ℝ}

/-- A curve in the plane of the centres which rises, framed with a positive depth. -/
private theorem slice_rules {f : ℝ → ℝ × ℝ × ℝ} {ν : ℝ × ℝ × ℝ} {s p d : ℝ}
    (h : HasDerivAt f (0, p, d) s) (hd : 0 < d) (hν : 0 < ν.1) :
    0 < deriv (fun t => (f t).2.2) s ∧ LinearIndependent ℝ ![deriv f s, ν] ∧
      0 < (depthCoord (deriv f s) ν).re := by
  have hz : HasDerivAt (fun t => (f t).2.2) d s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s h
  rw [hz.deriv, h.deriv]
  refine ⟨hd, LinearIndependent.pair_iff.2 fun a b e => ?_,
    re_depthCoord_pos rfl (.inr hd.ne') hν⟩
  have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) e
  have e3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    zero_add, Prod.fst_zero, Prod.snd_zero] at e1 e3
  obtain rfl : b = 0 := (mul_eq_zero.1 e1).resolve_right hν.ne'
  rw [zero_mul, add_zero] at e3
  exact ⟨(mul_eq_zero.1 e3).resolve_right hd.ne', rfl⟩

/-- A point of the window is drawn in the plane of the centres. -/
private theorem risingPull_loop (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) (t : ℝ) :
    risingPull ε R (windowPlace false l 3 (loop t)) =
      (1 / 2, columnAcross (π + l * (2 * cos t)),
        columnLevel ε (l * (height (sin t) - 3) + ε / 4)) := by
  obtain ⟨h0, h1⟩ := loop_near t
  rw [risingPull_window hε hε1 hl hlε h0.le h1.le, CapPiece.loop_zero_apply,
    CapPiece.loop_one_apply]

/-- The sines and cosines along the four segments. -/
private theorem segment_angles {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (0 < cos (segTime true 0 s) ∧ sin (segTime true 0 s) ∈ Icc (-(24 / 25)) (2 / 5)) ∧
    (0 < cos (segTime true 1 s) ∧ sin (segTime true 1 s) ∈ Icc (3 / 5) (24 / 25)) ∧
    (cos (segTime true 2 s) < 0 ∧ sin (segTime true 2 s) ∈ Icc (3 / 5) (24 / 25)) ∧
    cos (segTime true 3 s) < 0 ∧ sin (segTime true 3 s) ∈ Icc (-(24 / 25)) (2 / 5) := by
  have key : ∀ {a b u : ℝ}, -1 < a → a < 1 → -1 < b → b < 1 →
      u ∈ Icc (arcsin a) (arcsin b) → 0 < cos u ∧ sin u ∈ Icc a b := by
    intro a b u a0 a1 b0 b1 hu
    have ha := neg_pi_div_two_lt_arcsin.2 a0
    have hb := arcsin_lt_pi_div_two.2 b1
    refine ⟨cos_pos_of_mem_Ioo ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩, ?_, ?_⟩
    · calc a = sin (arcsin a) := (sin_arcsin a0.le a1.le).symm
        _ ≤ sin u := sin_le_sin_of_le_of_le_pi_div_two ha.le (hu.2.trans hb.le) hu.1
    · calc sin u ≤ sin (arcsin b) :=
            sin_le_sin_of_le_of_le_pi_div_two (ha.le.trans hu.1) hb.le hu.2
        _ = b := sin_arcsin b0.le b1.le
  have h0 := CapPiece.segTime_mem true 0 hs
  have h1 := CapPiece.segTime_mem true 1 hs
  have h2 := CapPiece.segTime_mem true 2 hs
  have h3 := CapPiece.segTime_mem true 3 hs
  simp [leftAngle] at h0 h1 h2 h3
  have k0 := key (a := -(24 / 25)) (b := 2 / 5) (u := segTime true 0 s) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [arcsin_neg]; exact h0)
  have k1 := key (a := 3 / 5) (b := 24 / 25) (u := segTime true 1 s) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1
  have k2 := key (a := 3 / 5) (b := 24 / 25) (u := π - segTime true 2 s) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩
  have k3 := key (a := -(2 / 5)) (b := 24 / 25) (u := segTime true 3 s + π) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨by rw [arcsin_neg]; linarith, by linarith⟩
  rw [sin_pi_sub, cos_pi_sub] at k2
  rw [sin_add_pi, cos_add_pi] at k3
  exact ⟨k0, k1, ⟨by linarith [k2.1], k2.2⟩, by linarith [k3.1],
    by linarith [k3.2.2], by linarith [k3.2.1]⟩

/-- The heights of the ends of the segments. -/
private theorem segment_ends :
    height (sin (segTime true 3 0)) = 1 + 148 / 625 ∧
    height (sin (segTime true 0 0)) = 1 + 148 / 625 ∧
    height (sin (segTime true 2 0)) = 5 + 48 / 625 ∧
    height (sin (segTime true 1 0)) = 5 + 48 / 625 ∧
    height (sin (segTime true 3 1)) = 11 / 2 - 1 / 50 ∧
    height (sin (segTime true 2 1)) = 11 / 2 - 1 / 50 ∧
    height (sin (segTime true 0 1)) = 11 / 2 - 1 / 50 ∧
    height (sin (segTime true 1 1)) = 11 / 2 - 1 / 50 := by
  have h : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → sin (arcsin x) = x ∧
      sin (-π + arcsin x) = -x ∧ sin (π - arcsin x) = x ∧ sin (-π - arcsin x) = x :=
    fun x a b => by
      refine ⟨sin_arcsin a b, ?_, ?_, ?_⟩
      · rw [show -π + arcsin x = arcsin x - π by ring, sin_sub_pi, sin_arcsin a b]
      · rw [sin_pi_sub, sin_arcsin a b]
      · rw [show -π - arcsin x = -(arcsin x + π) by ring, sin_neg, sin_add_pi, neg_neg,
          sin_arcsin a b]
  obtain ⟨a1, a2, a3, -⟩ := h (24 / 25) (by norm_num) (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := h (2 / 5) (by norm_num) (by norm_num)
  obtain ⟨c1, -, c3, -⟩ := h (3 / 5) (by norm_num) (by norm_num)
  simp only [segTime, segStart, segDir, segLength, leftAngle, Matrix.cons_val, mul_zero,
    add_zero, mul_one, one_mul, neg_mul, if_true, sin_neg, a1]
  ring_nf
  ring_nf at a1 a2 a3 b1 b4 c1 c3
  simp only [a2, a3, b1, b4, c1, c3, height]
  norm_num

/-- A curve of the slice at the lower pole is drawn smoothly, with its framings. -/
private theorem contDiff_pull_slice (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hb' : ∀ s, |b s| ≤ 1 / 20) :
    ContDiff ℝ ∞ (fun s => risingPull ε R (0, a s, b s)) ∧
      ∀ v, ContDiff ℝ ∞ (fun s => fderiv ℝ (risingPull ε R) (0, a s, b s) v) := by
  have hg : ContDiff ℝ ∞ fun s => ((0 : ℝ), a s, b s) := contDiff_const.prodMk (ha.prodMk hb)
  have hat : ∀ s, ContDiffAt ℝ ∞ (risingPull ε R) (0, a s, b s) := fun s =>
    contDiffAt_risingPull (by
      rw [polesUndo_lowerPole hε hε1 ⟨by linarith, by norm_num⟩ ((hb' s).trans (by norm_num))]
      exact ⟨by linarith [pi_pos, (abs_le.1 (hb' s)).1], by linarith [(abs_le.1 (hb' s)).2]⟩)
  exact ⟨contDiff_iff_contDiffAt.2 fun s =>
      ContDiffAt.comp (g := risingPull ε R) (f := fun s => ((0 : ℝ), a s, b s)) s (hat s)
        hg.contDiffAt,
    fun v => contDiff_iff_contDiffAt.2 fun s =>
      (ContDiffAt.comp (g := fderiv ℝ (risingPull ε R)) (f := fun s => ((0 : ℝ), a s, b s)) s
        ((hat s).fderiv_right (by simp)) hg.contDiffAt).clm_apply contDiffAt_const⟩

/-- A ribbon along a segment: it rises in the plane of the centres, framed towards the depth. -/
private theorem segment_rules (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l)
    (hlε : l ≤ ε / 64) {r : Fin 8} (σ : Fin 4)
    (hr : ∀ s, ringTubePlace ε R l r s = windowPlace false l 3 (loop (segTime true σ s)))
    (hν : ∀ s, ringPulledFraming ε R l r s =
      fderiv ℝ (risingPull ε R) (ringTubePlace ε R l r s) (windowFraming false))
    (hsign : ∀ s ∈ Icc (0 : ℝ) 1,
      0 < (2 - 4 * sin (segTime true σ s)) * cos (segTime true σ s) * segDir σ) :
    ContDiff ℝ ∞ (ringPulled ε R l r) ∧ ContDiff ℝ ∞ (ringPulledFraming ε R l r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t => (ringPulled ε R l r t).2.2) s ∧
        (ringPulled ε R l r s).1 = 1 / 2 ∧
        LinearIndependent ℝ ![deriv (ringPulled ε R l r) s, ringPulledFraming ε R l r s] ∧
        0 < (depthCoord (deriv (ringPulled ε R l r) s) (ringPulledFraming ε R l r s)).re ∧
        ringPulled ε R l r s ∈ openCube := by
  set k := segDir σ * segLength true σ with hk
  have ht : ∀ s, HasDerivAt (segTime true σ) k s := fun s =>
    (((hasDerivAt_id s).const_mul k).const_add (segStart true σ)).congr_deriv (mul_one k)
  have ht' : ContDiff ℝ ∞ (segTime true σ) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hab : ∀ s, ringTubePlace ε R l r s = (0, l * (height (sin (segTime true σ s)) - 3),
      l * (2 * cos (segTime true σ s))) := fun s => by
    rw [hr]
    simp [windowPlace, capAngle, side, CapPiece.loop_one_apply]
  obtain ⟨hc, hc'⟩ := contDiff_pull_slice (R := R) hε hε1
    (a := fun s => l * (height (sin (segTime true σ s)) - 3))
    (b := fun s => l * (2 * cos (segTime true σ s)))
    (by simp only [height]; fun_prop) (by fun_prop) (fun s => by
      have := abs_le.1 (abs_cos_le_one (segTime true σ s))
      rw [abs_le]
      constructor <;> nlinarith)
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · rw [show ringPulled ε R l r = fun s => risingPull ε R (0,
        l * (height (sin (segTime true σ s)) - 3), l * (2 * cos (segTime true σ s))) from
      funext fun s => by rw [ringPulled, hab]]
    exact hc
  · rw [show ringPulledFraming ε R l r = fun s => fderiv ℝ (risingPull ε R) (0,
        l * (height (sin (segTime true σ s)) - 3), l * (2 * cos (segTime true σ s)))
          (windowFraming false) from funext fun s => by rw [hν, hab]]
    exact hc' _
  obtain ⟨h0, h1⟩ := loop_near (segTime true σ s)
  obtain ⟨d, -, hd⟩ := exists_hasDerivAt_windowCurve (R := R) hε hε1 hl hlε
    ((CapPiece.hasDerivAt_loop _).scomp s (ht s)) h0 h1
  have e : ringPulled ε R l r =
      fun t => risingPull ε R (windowPlace false l 3 (loop (segTime true σ t))) :=
    funext fun t => by rw [ringPulled, hr]
  have hν1 : 0 < (ringPulledFraming ε R l r s).1 := by
    rw [hν, hr, windowFraming_depth hε hε1 hl hlε h0 h1]
    norm_num
  obtain ⟨r1, r2, r3⟩ := slice_rules (f := ringPulled ε R l r) (e ▸ hd)
    (div_pos (mul_pos hl (by
      have h := mul_pos (hsign s hs) (CapPiece.segLength_pos true σ)
      simp [CapPiece.loopVel, hk]
      linarith)) (by positivity)) hν1
  have hf : ringPulled ε R l r s = _ :=
    (congrFun e s).trans (risingPull_loop hε hε1 hl hlε (segTime true σ s))
  refine ⟨r1, by rw [hf], r2, r3, ?_⟩
  rw [hf]
  have := abs_le.1 (abs_cos_le_one (segTime true σ s))
  have hπ := pi_gt_three
  rw [CapPiece.loop_one_apply, abs_lt] at h1
  exact ⟨⟨by norm_num, columnAcross_mem ⟨by nlinarith, by nlinarith⟩⟩,
    columnLevel_mem hε (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)⟩

/-- The exit: it runs up the vertical of the lower pole to the top of the column. -/
private theorem exit_rules (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) :
    ContDiff ℝ ∞ (ringPulled ε R l 6) ∧ (∀ s, ringPulledFraming ε R l 6 s = (1, 0, 0)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t => (ringPulled ε R l 6 t).2.2) s ∧
        (ringPulled ε R l 6 s).1 = 1 / 2 ∧ (ringPulled ε R l 6 s).2.1 = 3 / 4 ∧
        LinearIndependent ℝ ![deriv (ringPulled ε R l 6) s, ringPulledFraming ε R l 6 s] ∧
        0 < (depthCoord (deriv (ringPulled ε R l 6) s) (ringPulledFraming ε R l 6 s)).re ∧
        (s = 1 ∨ ringPulled ε R l 6 s ∈ openCube)) ∧
      (ringPulled ε R l 6 0).2.2 = columnLevel ε (ε / 4 + l * (2 + 48 / 625)) ∧
      ringPulled ε R l 6 1 = (1 / 2, 3 / 4, 1) := by
  have hl : 0 < l := by linarith
  set a := fun s => l * (exitTime ε l s - 3) with ha0
  have ha : ∀ s, a s = l * (2 + 48 / 625) + (25 * ε - l * (2 + 48 / 625)) * s := fun s => by
    simp [ha0, exitTime, apexHeight]
    field_simp
    ring
  have hw : ∀ s, ringTubePlace ε R l 6 s = (0, a s, 0) := fun s => by
    simp [ringTubePlace, windowPlace, capAngle, side, ha0]
  set Z := fun t => columnLevel ε (t + shearWeight ε R (0, π, t)) with hZ
  have hmono : StrictMono Z := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, h0, hd⟩ := exists_hasDerivAt_sliceLevel hε hR (by linarith) π t
    rw [hd.deriv]
    exact h0
  have hf : ∀ s, -(ε / 4) ≤ a s → ringPulled ε R l 6 s = (1 / 2, 3 / 4, Z (a s)) := fun s h => by
    rw [ringPulled, hw, risingPull_lowerSlice hε hε1 h (by norm_num), add_zero, columnAcross_pi]
  have hz : ∀ x, |x| ≤ 4 * ε → Z x = columnLevel ε (x + ε / 4) := fun x hx => by
    simp only [hZ]
    rw [shearWeight_slice hε (by norm_num) hx]
  have hν : ∀ s, ringPulledFraming ε R l 6 s = (1, 0, 0) := fun s => by
    simp [ringPulledFraming, ringBlend]
  have hk : 0 < 25 * ε - l * (2 + 48 / 625) := by linarith
  have hcd : ContDiff ℝ ∞ a := by
    rw [funext ha]
    fun_prop
  have h1 : Z (25 * ε) = 1 := by
    simp only [hZ]
    have h : 20 * ε ≤ |25 * ε| := (le_abs_self _).trans' (by linarith)
    rw [shearWeight_eq_zero hε (.inr (.inr h)), add_zero, columnLevel]
    field_simp
    ring
  refine ⟨?_, hν, fun s hs => ?_, ?_, ?_⟩
  · rw [show ringPulled ε R l 6 = fun s => risingPull ε R (0, a s, 0) from
      funext fun s => by rw [ringPulled, hw]]
    exact (contDiff_pull_slice hε hε1 hcd contDiff_const fun _ => by norm_num).1
  · have has : 0 ≤ a s := by
      rw [ha]; nlinarith [hs.1]
    have hd' : HasDerivAt a (25 * ε - l * (2 + 48 / 625)) s := by
      rw [funext ha]
      simpa using ((hasDerivAt_id s).const_mul (25 * ε - l * (2 + 48 / 625))).const_add
        (l * (2 + 48 / 625))
    obtain ⟨d, h0, hd⟩ := exists_hasDerivAt_sliceLevel hε hR (show R ≤ ε / 32 by linarith) π (a s)
    have hev : ringPulled ε R l 6 =ᶠ[𝓝 s] fun t => (1 / 2, 3 / 4, Z (a t)) := by
      filter_upwards [(hcd.continuous.tendsto s).eventually
        (Ioi_mem_nhds (show -(ε / 4) < a s by linarith))] with t ht using hf t (le_of_lt ht)
    have hD : HasDerivAt (ringPulled ε R l 6)
        (0, 0, d * (25 * ε - l * (2 + 48 / 625))) s :=
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (3 / 4 : ℝ)).prodMk
        (hd.comp s hd'))).congr_of_eventuallyEq hev
    obtain ⟨r1, r2, r3⟩ := slice_rules (ν := ringPulledFraming ε R l 6 s) hD (mul_pos h0 hk)
      (by rw [hν]; norm_num)
    refine ⟨r1, by rw [hf s (by linarith)], by rw [hf s (by linarith)], r2, r3, ?_⟩
    rcases eq_or_lt_of_le hs.2 with h | h
    · exact .inl h
    · refine .inr ?_
      rw [hf s (by linarith)]
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
      · refine lt_of_lt_of_le ?_ (hmono.monotone has)
        rw [hz 0 (by simpa using hε.le), columnLevel]
        positivity
      · rw [← h1]
        exact hmono (by rw [ha]; nlinarith)
  · have e : a 0 = l * (2 + 48 / 625) := by rw [ha]; ring
    rw [hf 0 (by rw [e]; nlinarith), hz _ (by rw [e, abs_of_pos (by positivity)]; linarith), e,
      add_comm]
  · have e : a 1 = 25 * ε := by rw [ha]; ring
    rw [hf 1 (by rw [e]; linarith), e, h1]

/-- The segment on the right which has risen above the centre of the loop is above the bottom
rectangle in the column. -/
private theorem ringColumnHeight_right_ge {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h3 : 3 ≤ height (sin (segTime true 0 s))) : 23 / 5 ≤ ringColumnHeight 4 s := by
  have hπ := pi_gt_three
  rw [ringColumnHeight_of_ne (by decide)]
  norm_num [ringIndex, ringStart, RingRibbon.levels]
  by_contra hlt
  have hA : (9 / 8 : ℝ) ≤ arcsin (24 / 25) := by
    rw [le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
    nlinarith [sin_sq_add_cos_sq (9 / 8 : ℝ), one_sub_sq_div_two_le_cos (x := (9 / 8 : ℝ))]
  obtain ⟨-, -, -, hB, -, -, hA'⟩ := CapPiece.slot_angles
  have hB' : arcsin (2 / 5) < 21 / 40 := by linarith [pi_lt_d2]
  have ht : segTime true 0 s ≤ -(71 / 100) := by
    simp [segTime, segStart, segDir, segLength]
    nlinarith [hs.1]
  have ht' : -(π / 2) ≤ segTime true 0 s := by
    have h := CapPiece.segTime_mem true 0 hs
    simp at h
    linarith [h.1]
  have := sin_le_sin_of_le_of_le_pi_div_two ht' (by linarith) ht
  rw [sin_neg] at this
  have := sin_gt_sub_cube (show (0 : ℝ) < 71 / 100 by norm_num)
  simp only [height] at h3
  nlinarith

/-- **The segments of the loop and the exit in the drawing of the ring**: they are immersed in the
plane of the centres, rise and are framed towards the depth; their sides of the middle; their
heights at the ends; their order at equal heights and beside the upper rectangle; the end of the
exit. -/
theorem ring_segments (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRl : 32 * R ≤ l)
    (hlε : l ≤ ε / 64) :
    (∀ r ∈ ([2, 4, 5, 6, 7] : List (Fin 8)), ContDiff ℝ ∞ (ringPulled ε R l r) ∧
      ContDiff ℝ ∞ (ringPulledFraming ε R l r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t => (ringPulled ε R l r t).2.2) s ∧
        (ringPulled ε R l r s).1 = 1 / 2 ∧
        LinearIndependent ℝ ![deriv (ringPulled ε R l r) s, ringPulledFraming ε R l r s] ∧
        0 < (depthCoord (deriv (ringPulled ε R l r) s) (ringPulledFraming ε R l r s)).re ∧
        ((r = 6 ∧ s = 1) ∨ ringPulled ε R l r s ∈ openCube)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      ((ringPulled ε R l 2 s).2.1 ∈ Ico (columnAcross (π - 1 / 10)) (3 / 4) ∧
        (ringPulled ε R l 5 s).2.1 ∈ Ico (columnAcross (π - 1 / 10)) (3 / 4)) ∧
      3 / 4 < (ringPulled ε R l 4 s).2.1 ∧ 3 / 4 < (ringPulled ε R l 7 s).2.1 ∧
        (ringPulled ε R l 6 s).2.1 = 3 / 4) ∧
    ((ringPulled ε R l 2 0).2.2 = ringBoxLevel ε l 0 1 ∧
      (ringPulled ε R l 4 0).2.2 = ringBoxLevel ε l 0 1 ∧
      (ringPulled ε R l 5 0).2.2 = ringBoxLevel ε l 1 1 ∧
      (ringPulled ε R l 6 0).2.2 = ringBoxLevel ε l 1 1 ∧
      (ringPulled ε R l 7 0).2.2 = ringBoxLevel ε l 1 1 ∧
      (ringPulled ε R l 2 1).2.2 = ringBoxLevel ε l 2 0 ∧
      (ringPulled ε R l 5 1).2.2 = ringBoxLevel ε l 2 0 ∧
      (ringPulled ε R l 4 1).2.2 = ringBoxLevel ε l 3 0 ∧
      (ringPulled ε R l 7 1).2.2 = ringBoxLevel ε l 3 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Icc (0 : ℝ) 1, (ringPulled ε R l 2 s).2.2 = (ringPulled ε R l 5 t).2.2 →
        (ringPulled ε R l 2 s).2.1 < (ringPulled ε R l 5 t).2.1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (ringPulled ε R l 4 s).2.2 = (ringPulled ε R l 7 t).2.2 →
        (ringPulled ε R l 7 t).2.1 < (ringPulled ε R l 4 s).2.1) ∧
      ((ringPulled ε R l 2 s).2.2 ∈ Icc (ringBoxLevel ε l 1 0) (ringBoxLevel ε l 1 1) →
        (ringPulled ε R l 2 s).2.1 < ringBoxPlace l w 1 0) ∧
      ((ringPulled ε R l 4 s).2.2 ∈ Icc (ringBoxLevel ε l 1 0) (ringBoxLevel ε l 1 1) →
        ringBoxPlace l w 1 1 < (ringPulled ε R l 4 s).2.1) ∧
      (columnLevel ε (ε / 4) ≤ (ringPulled ε R l 4 s).2.2 →
        23 / 5 ≤ ringColumnHeight 4 s)) ∧
    (ringPulled ε R l 6 1 = (1 / 2, 3 / 4, 1) ∧
      ∀ s, ringPulledFraming ε R l 6 s = (1, 0, 0)) := by
  have hl : 0 < l := by linarith
  obtain ⟨x1, x2, x3, x4, x5⟩ := exit_rules hε hε1 hR hRl hlε
  have hπ := pi_gt_three
  have hp := fun t => risingPull_loop (R := R) hε hε1 hl hlε t
  have g2 : ∀ s, ringPulled ε R l 2 s = _ := fun s => hp (segTime true 3 s)
  have g4 : ∀ s, ringPulled ε R l 4 s = _ := fun s => hp (segTime true 0 s)
  have g5 : ∀ s, ringPulled ε R l 5 s = _ := fun s => hp (segTime true 2 s)
  have g7 : ∀ s, ringPulled ε R l 7 s = _ := fun s => hp (segTime true 1 s)
  have lt_level : ∀ {y z : ℝ}, columnLevel ε y ≤ columnLevel ε z ↔ y ≤ z := fun {y z} => by
    simp only [columnLevel, add_le_add_iff_right]
    exact div_le_div_iff_of_pos_right (by positivity)
  have across : ∀ {u v : ℝ}, |u| ≤ 1 → |v| ≤ 1 → u < v →
      columnAcross (π + l * (2 * u)) < columnAcross (π + l * (2 * v)) := fun {u v} hu hv h =>
    strictMonoOn_columnAcross
      ⟨by nlinarith [abs_le.1 hu], by nlinarith [abs_le.1 hu]⟩
      ⟨by nlinarith [abs_le.1 hv], by nlinarith [abs_le.1 hv]⟩ (by nlinarith)
  have c0 : columnAcross π = columnAcross (π + l * (2 * 0)) := by simp
  refine ⟨fun r hr => ?_, fun s hs => ?_, ?_, fun s hs => ?_, x5, x2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    by_cases h6 : r = 6
    · subst h6
      refine ⟨x1, by rw [funext x2]; exact contDiff_const, fun s hs => ?_⟩
      obtain ⟨a, b, -, c, d, f⟩ := x3 s hs
      exact ⟨a, b, c, d, f.imp (fun h => ⟨rfl, h⟩) id⟩
    obtain ⟨σ, hσ, hν, hsign⟩ : ∃ σ : Fin 4,
        (∀ s, ringTubePlace ε R l r s = windowPlace false l 3 (loop (segTime true σ s))) ∧
        (∀ s, ringPulledFraming ε R l r s =
          fderiv ℝ (risingPull ε R) (ringTubePlace ε R l r s) (windowFraming false)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          0 < (2 - 4 * sin (segTime true σ s)) * cos (segTime true σ s) * segDir σ := by
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [⟨3, fun _ => rfl, fun _ => by simp [ringPulledFraming, ringBlend, ringTubeFraming],
          fun s hs => by
            obtain ⟨-, -, -, h1, -, h3⟩ := segment_angles hs
            simp [segDir]; nlinarith⟩,
        ⟨0, fun _ => rfl, fun _ => by simp [ringPulledFraming, ringBlend, ringTubeFraming],
          fun s hs => by
            obtain ⟨⟨h1, -, h3⟩, -⟩ := segment_angles hs
            simp [segDir]; nlinarith⟩,
        ⟨2, fun _ => rfl, fun _ => by simp [ringPulledFraming, ringBlend, ringTubeFraming],
          fun s hs => by
            obtain ⟨-, -, ⟨h1, h2, -⟩, -⟩ := segment_angles hs
            simp [segDir]; nlinarith⟩,
        absurd rfl h6,
        ⟨1, fun _ => rfl, fun _ => by simp [ringPulledFraming, ringBlend, ringTubeFraming],
          fun s hs => by
            obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := segment_angles hs
            simp [segDir]; nlinarith⟩]
    obtain ⟨a, b, c⟩ := segment_rules (R := R) hε hε1 hl hlε σ hσ hν hsign
    exact ⟨a, b, fun s hs => (c s hs).imp id (·.imp id (·.imp id (·.imp id .inr)))⟩
  · obtain ⟨⟨p0, -⟩, ⟨p1, -⟩, ⟨p2, -⟩, p3, -⟩ := segment_angles hs
    have low : ∀ u, |u| ≤ 1 → columnAcross (π - 1 / 10) ≤ columnAcross (π + l * (2 * u)) :=
      fun u hu => (strictMonoOn_columnAcross ⟨by linarith, by linarith⟩
        ⟨by nlinarith [abs_le.1 hu], by nlinarith [abs_le.1 hu]⟩
        (by nlinarith [abs_le.1 hu])).le
    rw [g2, g4, g5, g7, ← columnAcross_pi, c0]
    exact ⟨⟨⟨low _ (abs_cos_le_one _), across (abs_cos_le_one _) (by norm_num) p3⟩,
      low _ (abs_cos_le_one _), across (abs_cos_le_one _) (by norm_num) p2⟩,
      across (by norm_num) (abs_cos_le_one _) p0, across (by norm_num) (abs_cos_le_one _) p1,
      by rw [← c0, columnAcross_pi]; exact (x3 s hs).2.2.1⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := segment_ends
    have c : apexCorner 0 1 = 1 - 148 / 625 ∧ apexCorner 1 1 = 5 - 48 / 625 ∧
        apexCorner 2 1 = 11 / 2 - 1 / 50 ∧ apexCorner 3 1 = 11 / 2 - 1 / 50 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [apexCorner, CapPiece.place, apexHeight]
    simp only [g2, g4, g5, g7, x4, e1, e2, e3, e4, e5, e6, e7, e8, ringBoxLevel, windowBoxLevel,
      c.1, c.2.1, c.2.2.1, c.2.2.2]
    simp only [apexHeight, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf
  obtain ⟨⟨p0, u0, u0'⟩, -, -, p3, u3, u3'⟩ := segment_angles hs
  have same : ∀ {u v : ℝ}, u ≤ 2 / 5 → 3 / 5 ≤ v →
      columnLevel ε (l * (height u - 3) + ε / 4) = columnLevel ε (l * (height v - 3) + ε / 4) →
      u ^ 2 < v ^ 2 := fun {u v} hu hv h => by
    have h' := (lt_level.1 h.le).antisymm (lt_level.1 h.ge)
    have h2 : height u = height v := by nlinarith
    simp only [height] at h2
    have h3 : u + v = 1 := by
      have : (u - v) * (1 - (u + v)) = 0 := by linear_combination h2 / 2
      rcases mul_eq_zero.1 this with h | h <;> linarith
    nlinarith
  have band : ∀ {u : ℝ}, u ≤ 2 / 5 →
      columnLevel ε (l * (height u - 3) + ε / 4) ∈
        Icc (ringBoxLevel ε l 1 0) (ringBoxLevel ε l 1 1) → u ^ 2 ≤ 1 / 400 := fun {u} hu h => by
    simp only [ringBoxLevel, windowBoxLevel, mem_Icc, lt_level] at h
    norm_num [apexCorner, CapPiece.place, apexHeight, apexWidth] at h
    have h1 : 5 - 48 / 625 ≤ height u := by nlinarith
    have h2 : height u ≤ 5 + 48 / 625 := by nlinarith
    simp only [height] at h1 h2
    nlinarith
  refine ⟨fun t ht h => ?_, fun t ht h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, -, ⟨q2, v2, -⟩, -⟩ := segment_angles ht
    rw [g2, g5] at h ⊢
    have := same u3' v2 h
    exact across (abs_cos_le_one _) (abs_cos_le_one _) (by
      nlinarith [sin_sq_add_cos_sq (segTime true 3 s), sin_sq_add_cos_sq (segTime true 2 t)])
  · obtain ⟨-, ⟨q1, v1, -⟩, -⟩ := segment_angles ht
    rw [g4, g7] at h ⊢
    have := same u0' v1 h
    exact across (abs_cos_le_one _) (abs_cos_le_one _) (by
      nlinarith [sin_sq_add_cos_sq (segTime true 0 s), sin_sq_add_cos_sq (segTime true 1 t)])
  · rw [g2] at h ⊢
    have := band u3' h
    have hQ : ringBoxPlace l w 1 0 = columnAcross (π + l * (2 * (-(29 / 100)))) := by
      simp [ringBoxPlace, windowBoxPlace, stepClamp_of_mem (s := 0) (by norm_num),
        apexCorner, CapPiece.place, apexWidth]
      norm_num
    rw [hQ]
    exact across (abs_cos_le_one _) (by norm_num) (by
      nlinarith [sin_sq_add_cos_sq (segTime true 3 s)])
  · rw [g4] at h ⊢
    have := band u0' h
    have hQ : ringBoxPlace l w 1 1 = columnAcross (π + l * (2 * (29 / 100))) := by
      simp [ringBoxPlace, windowBoxPlace,
        stepClamp_of_mem (s := 1) (by norm_num), apexCorner, CapPiece.place, apexWidth]
      norm_num
    rw [hQ]
    exact across (by norm_num) (abs_cos_le_one _) (by
      nlinarith [sin_sq_add_cos_sq (segTime true 0 s)])
  · rw [g4, lt_level] at h
    exact ringColumnHeight_right_ge hs (by nlinarith)

end DefectTQFT.FRS.Horseshoe

end
