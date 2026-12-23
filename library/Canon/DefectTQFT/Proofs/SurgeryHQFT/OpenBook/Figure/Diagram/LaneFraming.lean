/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneChords

/-!
# The framings of the strands of a book in the box

In the box of a book a strand moves in height and is framed level.  Away from the seam the moves
only translate it, so its framing keeps its place across: it is seen neither along the framing nor
against it.  At the seam the flattening may stand the framing up, and then it points to the
viewer.  The corrections in the columns shear the depth and change neither.

## Main definitions

* `Cell.BookScene.flat`: the map of space before the columns.

## Main results

* `DefectTQFT.FRS.sign_depthCoord_depthShift`: a shear of the depth keeps the rules.
* `Cell.BookScene.moves_lane`: on a strand the moves only translate.
* `Cell.BookScene.flat_lane_front`: a framing of a strand seen along it points to the viewer.
-/

open Set Filter Function Topology RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {g : ℝ × ℝ → ℝ}

/-- The derivative of a shear of the depth by the places on the screen. -/
theorem fderiv_depthShift (hg : Differentiable ℝ g) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) x v =
      screenMap (fderiv ℝ g x.2 (1, 0), fderiv ℝ g x.2 (0, 1)) (1, 0) (0, 1) v := by
  have h : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) _ x :=
    (hasFDerivAt_fst.add ((hg x.2).hasFDerivAt.comp x hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  have e : fderiv ℝ g x.2 v.2 =
      v.2.1 * fderiv ℝ g x.2 (1, 0) + v.2.2 * fderiv ℝ g x.2 (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [h.fderiv]
  simp [screenMap, e]
  ring

/-- **A shear of the depth keeps the rules**: the side, and where it is none the sign of the
depth. -/
theorem sign_depthCoord_depthShift (hg : Differentiable ℝ g) (x T ν : ℝ × ℝ × ℝ) :
    let L := fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) x
    SignType.sign (depthCoord (L T) (L ν)).im = SignType.sign (depthCoord T ν).im ∧
      ((depthCoord T ν).im = 0 →
        SignType.sign (depthCoord (L T) (L ν)).re = SignType.sign (depthCoord T ν).re) := by
  intro L
  simp only [L, fderiv_depthShift hg]
  simpa [screenMap] using sign_depthCoord_screenMap one_pos
    (fderiv ℝ g x.2 (1, 0), fderiv ℝ g x.2 (0, 1)) (p := (1, 0)) (q := (0, 1)) (by norm_num) T ν

/-- **A level framing of a rising strand**: seen along it, it has no place across and points to
the viewer if it then has a positive depth. -/
theorem re_depthCoord_pos_of_level {V W : ℝ × ℝ × ℝ} (hV : V.2.2 ≠ 0) (hW : W.2.2 = 0)
    (hdepth : W.2.1 = 0 → 0 < W.1) (him : (depthCoord V W).im = 0) :
    0 < (depthCoord V W).re := by
  rw [im_depthCoord, hW, zero_mul, sub_zero, mul_eq_zero] at him
  have h := him.resolve_right hV
  rw [re_depthCoord, h, hW]
  simp only [mul_zero, add_zero, sub_zero]
  exact mul_pos (hdepth h)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero hV))

end DefectTQFT.FRS

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (screen seamScreen seamShift seamPoint seamSlope seamBump slant straightPos
  straightScale screenFrame screenUnframe screenTime screenPage)
open Model (Vertex centres mid rename)
open Stages (Ordered Flip Schedule after rowTable slots renameTri bookFlips bookWord bookSchedule)
open DefectTQFT.FRS (depthCoord)
open DualModel (leg vertex)
open MoveBall (radiusSq squeezeOuterSq)

variable {n : ℕ}

/-- The coordinates about a strand along their first axis. -/
theorem laneMap_fst_axis (c : ℝ → Fin n → ℂ) (t : Ordered (Vertex n)) (x s : ℝ) :
    laneMap c t.1 (x, 0, s) =
      toSpace (centroid (c s) t + x • laneFraming (c s) t) s := by
  unfold laneMap
  congr 1
  simp [centroid, laneFraming, TetraSystem.faceWeights, Fin.sum_univ_three, Complex.real_smul]
  ring

/-- **Beyond the face a line of a leg is out of the squeeze.** -/
theorem le_radiusSq_line {e : ℝ × ℝ} (he : |e.1| < 1 / 2 ∧ |e.2| < 1 / 2) (i : Fin 4) {μ : ℝ}
    (hμ : outward (!DualModel.isUpper i) * μ ≤ 0) :
    squeezeOuterSq < radiusSq (leg i 1 + μ • (e.1, e.2, 1)) := by
  have h₁ := abs_lt.1 he.1
  have h₂ := abs_lt.1 he.2
  have h : 2 / 9 ≤ radiusSq (leg i 1 + μ • (e.1, e.2, (1 : ℝ))) := by
    rw [MoveBall.leg_one_eq]
    fin_cases i <;> simp [DualModel.isUpper, outward, vertex, radiusSq] at hμ ⊢ <;>
      nlinarith [sq_nonneg μ, sq_nonneg (μ * e.1), sq_nonneg (μ * e.2)]
  refine lt_of_lt_of_le ?_ h
  norm_num [MoveBall.squeezeOuterSq, MoveBall.outerRadiusSq]

variable {W : List (Fin (n - 1) × Bool)} {N : ℕ} {l : List (Flip (Vertex n) N)}
  {T : Fin N → Ordered (Vertex n)}

/-- **A face at a time has its triangle in the table nearest to the time.** -/
theorem exists_lane_table (hr : Schedule W T l) {ε : ℝ} (hε : 0 ≤ ε)
    {a : Fin l.length × Fin 4} {s : ℝ} (hs : s ∈ laneTimes l ε a) :
    ∃ k ≤ l.length, (k : ℝ) ≤ l.length * s + 1 / 2 ∧ (l.length : ℝ) * s + 1 / 2 < k + 1 ∧
      ∃ i, (after T (l.take k) i).1 = faceCorners l[a.1.1] a.2 := by
  obtain ⟨k, hk, hkdef, -, b, -, hside⟩ := exists_table hr hε hs
  have hpos : 0 ≤ (l.length : ℝ) * s :=
    mul_nonneg (Nat.cast_nonneg _) (laneTimes_mem_Icc hr hε hs).1
  have h₀ := Nat.floor_le (show 0 ≤ (l.length : ℝ) * s + 1 / 2 by linarith)
  have h₁ := Nat.lt_floor_add_one ((l.length : ℝ) * s + 1 / 2)
  rw [← hkdef] at h₀ h₁
  obtain ⟨i, hi⟩ := exists_isFaceOf_of_mem hr hε hs (k := k) (by linarith) (by linarith)
    (fun h => by
      rcases hside with ⟨hle, -⟩ | ⟨-, e⟩
      · exact hle
      · rw [e, sense_upperFace] at h
        norm_num at h)
    (fun h => by
      rcases hside with ⟨-, e⟩ | ⟨hlt, -⟩
      · rw [e, sense_lowerFace] at h
        norm_num at h
      · exact hlt)
  exact ⟨k, hk, h₀, h₁, i, (hi.after_eq hr hk).1⟩

variable {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ} {C : BookChoices s slack}
  (E : BookScene C)

namespace BookScene

/-- **The map of space before the columns**: the moves, the screen and the flattening. -/
abbrev flat : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  seamScreen n E.margin (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
    E.saturation ∘ screen n E.margin ∘ E.moves

theorem contDiff_flat : ContDiff ℝ ∞ E.flat := by
  refine ContDiff.comp ?_ ((Coordinates.contDiff_screen n _).comp E.isMoved.contDiff)
  have hu : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => seamShift (fun i => seamPoint n (.inl i))
      (seamSlope n) E.seamTime E.seamRoom E.saturation 1 (screenTime E.margin x)
      (screenPage n x) :=
    (Coordinates.contDiff_seamShift _ _ _ _ _).comp
      ((Coordinates.contDiff_screenTime _).prodMk (Coordinates.contDiff_screenPage (n := n)))
  exact (contDiff_const.sub (Complex.imCLM.contDiff.comp hu)).prodMk
    ((((contDiff_const.mul ((Complex.reCLM.contDiff.comp hu).sub contDiff_const)).add
      contDiff_const)).prodMk (contDiff_snd.comp contDiff_snd))

/-- The times of the windows are away from the seam. -/
theorem window_time_still {j : Fin (bookFlips w).length} {t : ℝ}
    (h : |((bookFlips w).length : ℝ) * t - (j.1 + 1 / 2)| ≤ 1 / 20) :
    t ∈ Ioo (2 * E.seamTime) (1 - 2 * E.seamTime) := by
  have hF : (0 : ℝ) < (bookFlips w).length := Nat.cast_pos.2 j.pos
  have hj : (j.1 : ℝ) + 1 ≤ (bookFlips w).length := by exact_mod_cast j.isLt
  have hj₀ : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hε : E.seamTime * (8 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 E.seamTime_le
  obtain ⟨h₀, h₁⟩ := abs_le.1 h
  exact ⟨lt_of_mul_lt_mul_left (by linarith) hF.le, lt_of_mul_lt_mul_left (by linarith) hF.le⟩

/-- Away from the seam the flattening stands still. -/
theorem seamScreen_still {p : ℝ × ℝ × ℝ}
    (h : p.2.2 ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime)) :
    seamScreen n E.margin (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
      E.saturation (screen n E.margin p) = screen n E.margin p := by
  rw [← Coordinates.screenTime_screen n E.one_sub_pos.ne' p] at h
  simp only [seamScreen, Coordinates.seamShift_of_still _ _ _ _ _ E.seamRoom_pos E.seamTime_pos
    E.seamTime_le_quarter (Or.inl h) 1]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only [screenPage] <;> ring

/-- Near a point that is moved to a time away from the seam the map is the moved screen. -/
theorem flat_eventuallyEq {p : ℝ × ℝ × ℝ}
    (h : (E.moves p).2.2 ∈ Ioo (2 * E.seamTime) (1 - 2 * E.seamTime)) :
    E.flat =ᶠ[𝓝 p] screen n E.margin ∘ E.moves :=
  ((E.isMoved.contDiff.continuous.snd.snd.continuousAt (x := p)).eventually
    (isOpen_Ioo.mem_nhds h)).mono fun _ hx => E.seamScreen_still (Ioo_subset_Icc_self hx)

/-- **On a strand the moves stand still or, in its own window, translate at each height.** -/
theorem moves_lane {a : Fin (bookFlips w).length × Fin 4} {t : ℝ}
    (ht : t ∈ laneTimes (bookFlips w) E.margin a) :
    let p := toSpace (centroid ((centres (bookWord w) ∘ (bookSchedule w).time) t)
      ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true)) t
    E.moves =ᶠ[𝓝 p] id ∨
      (|((bookFlips w).length : ℝ) * t - (a.1.1 + 1 / 2)| ≤ 1 / 20 ∧ ∃ (φ : ℝ → ℝ) (u : ℂ),
        E.moves =ᶠ[𝓝 p] fun x => x + φ x.2.2 • toSpace u 0) := by
  intro p
  set hr := bookSchedule w
  have h := E.isShownBook
  have hp : p ∈ straightSupport hr C.straighten :=
    lane_mem_straightSupport hr E.margin_pos.le ht
  refine (h.rest_or_window hp).imp id ?_
  rintro ⟨j, hj, hjt, -⟩
  change |((bookFlips w).length : ℝ) * t - (j.1 + 1 / 2)| < 1 / 20 at hjt
  have hw₁ : |((bookFlips w).length : ℝ) * t - (j.1 + 1 / 2)| ≤ 1 / 10 := by linarith
  obtain rfl : a.1 = j := by
    by_contra hne
    obtain ⟨i, hi, hia⟩ := exists_spectator_of_mem hr E.margin_pos.le ht hw₁ hne
    have hin : centroid ((centres (bookWord w) ∘ hr.time) t)
        ((bookFlips w)[a.1.1].vertex ∘ a.2.succAbove, true) ∈
        place (quadCorner hr j) '' MoveBall.solid := hj.2.1
    rw [← hia.centroid_eq hr j.isLt.le, centres_time_of_window hr j hw₁] at hin
    exact centroid_notMem_place hr j hi hin
  refine ⟨hjt.le, ?_⟩
  obtain ⟨k, jf⟩ := a
  set B := C.move k
  have hB := C.isWindowMove k
  set i := (bookFlips w)[k.1].order.symm jf
  set d : ℝ × ℝ × ℝ := ((slope (hr.ratios k)).1, (slope (hr.ratios k)).2, 1)
  set F := ((bookFlips w).length : ℝ)
  have hF : 0 < F := Nat.cast_pos.2 k.pos
  set μ := 4 * (F * t - (k.1 + 1 / 2)) / MoveBall.rate - (leg i 1).2.2 with hμ
  set v := leg i 1 + μ • d
  have htime : windowTime (bookFlips w).length k v = t := by
    simp only [windowTime, v, d, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, hμ]
    rw [div_eq_iff hF.ne']
    field_simp [show MoveBall.rate ≠ 0 by norm_num [MoveBall.rate]]
    ring
  have hplace : toSpace (place (quadCorner hr k) v)
      (windowTime (bookFlips w).length k v) = p := by
    rw [htime, place_add_smul_slope (isCut_quadCorner hr k)]
    simp only [p]
    rw [centres_time_of_window hr k hw₁, centroid_eq_legEnd hr k jf true, legEnd, slot_leg_one]
  have hframe : B.frame.symm (screenFrame B.origin p) = v := by
    rw [← hplace, hB.frame_apply, B.frame.symm_apply_apply]
  have hside : outward (!DualModel.isUpper i) * μ ≤ 0 := by
    have h₀ := ht.1
    simp only [windowEdge] at h₀
    have hr₀ : (0 : ℝ) < MoveBall.rate := by norm_num [MoveBall.rate]
    have key : sense (bookFlips w)[k.1] jf *
        (F * t - (k.1 + 1 / 2) + sense (bookFlips w)[k.1] jf * (MoveBall.rate / 12)) ≤ 0 := by
      have := mul_nonneg hF.le h₀
      rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hF.ne'] at this
      linarith [this, mul_sub (sense (bookFlips w)[k.1] jf) ((k.1 : ℝ) + 1 / 2 -
        sense (bookFlips w)[k.1] jf * (MoveBall.rate / 12)) (F * t)]
    have e : sense (bookFlips w)[k.1] jf = outward (!DualModel.isUpper i) := rfl
    rw [e] at key
    have hv : ∀ q : Fin 4, (leg q 1).2.2 = -outward (!DualModel.isUpper q) / 3 := fun q => by
      rw [MoveBall.leg_one_eq]
      fin_cases q <;> simp [DualModel.isUpper, outward, vertex] <;> norm_num
    rw [hμ, hv]
    have e' : outward (!DualModel.isUpper i) * (4 * (F * t - (k.1 + 1 / 2)) / MoveBall.rate -
        -outward (!DualModel.isUpper i) / 3) = 4 / MoveBall.rate * (outward (!DualModel.isUpper i) *
          (F * t - (k.1 + 1 / 2) + outward (!DualModel.isUpper i) * (MoveBall.rate / 12))) := by
      field_simp
      ring
    rw [e']
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) key
  have hout : squeezeOuterSq < radiusSq (B.frame.symm (screenFrame B.origin p)) := by
    rw [hframe]
    exact le_radiusSq_line (abs_slope_lt _) i hside
  have hdep : 2 * B.range < |(screenFrame B.origin p).1| := by
    rw [← B.frame.apply_symm_apply (screenFrame B.origin p), hframe, map_add, map_smul,
      frame_slope hB, frame_eq hB]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
    refine C.far k jf _ ?_
    rw [sub_self, norm_zero]
    linarith [C.tol_pos]
  have hcont := (Coordinates.contDiff_screenFrame B.origin).continuous
  refine ⟨fun z => Real.bendProfile B.corner ((B.origin.2.2 - z) / B.height),
    ⟨B.shift.2 + B.shift.1 / 20, -B.shift.1⟩, ?_⟩
  filter_upwards [E.isMoved.eventually_move k p hj,
    (MoveBall.contDiff_radiusSq.continuous.comp
      (B.frame.symm.continuous.comp hcont)).continuousAt.eventually (lt_mem_nhds hout),
    hcont.fst.abs.continuousAt.eventually (lt_mem_nhds hdep)] with x hx h₁ h₂
  simp only [comp_apply] at h₁
  have e : B.frame (MoveBall.squeezeTo B.factor 1 (B.frame.symm (screenFrame B.origin x))) =
      screenFrame B.origin x := by
    rw [MoveBall.squeezeTo_eq_self _ _ h₁.le, B.frame.apply_symm_apply]
  rw [hx]
  show screenUnframe B.origin (B.inFrame 1 (screenFrame B.origin x)) = _
  rw [B.inFrame_of_far hB.toIsFit (by rw [e]; exact h₂.le), e]
  simp only [Coordinates.SpiderMove.bend, Coordinates.SpiderMove.shiftVec, screenUnframe,
    screenFrame, toSpace]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The height of the map before the columns. -/
theorem flat_height (p : ℝ × ℝ × ℝ) :
    (E.flat p).2.2 = (1 - E.margin - (E.moves p).2.2) / (1 - 2 * E.margin) :=
  rfl

/-- Near the seam a strand is a strand of the row. -/
theorem exists_seam_row {a : Fin (bookFlips w).length × Fin 4} {t : ℝ}
    (ht : t ∈ laneTimes (bookFlips w) E.margin a)
    (hseam : t < 2 * E.seamTime ∨ 1 - 2 * E.seamTime < t) :
    ∃ i, centroid ((centres (bookWord w) ∘ (bookSchedule w).time) t)
          (faceCorners (bookFlips w)[a.1.1] a.2, true) = centroid (slots n) (rowTable n i) ∧
      laneFraming ((centres (bookWord w) ∘ (bookSchedule w).time) t)
          (faceCorners (bookFlips w)[a.1.1] a.2, true) =
        laneFraming (slots n) (rowTable n i) := by
  obtain ⟨k, hk, h₀, h₁, i, hi⟩ := exists_lane_table (bookSchedule w) E.margin_pos.le ht
  have hε : E.seamTime * (8 * (bookFlips w).length) ≤ 1 :=
    (le_div_iff₀ (by have := bookFlips_pos w; positivity)).1 E.seamTime_le
  have hF : (0 : ℝ) ≤ (bookFlips w).length := Nat.cast_nonneg _
  rcases hseam with h | h
  · obtain rfl : k = 0 := by
      have := mul_le_mul_of_nonneg_left h.le hF
      have : (k : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.1 (by exact_mod_cast this)
    rw [List.take_zero, Stages.after_nil] at hi
    rw [(E.seam_still t).1 h.le, ← hi]
    exact ⟨i, rfl, rfl⟩
  · obtain rfl : k = (bookFlips w).length := by
      have := mul_le_mul_of_nonneg_left h.le hF
      refine le_antisymm hk (Nat.lt_succ_iff.1 ?_)
      have : ((bookFlips w).length : ℝ) < (k + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    rw [List.take_length] at hi
    refine ⟨Stages.wordIndex (bookWord w) i, ?_⟩
    rw [(E.seam_still t).2 h.le, ← hi, E.closes i]
    simp [centroid, laneFraming, renameTri, Model.position_rename]

/-- **Along a strand a framing seen along it points to the viewer**, before the columns. -/
theorem flat_lane_front {a : Fin (bookFlips w).length × Fin 4} {t : ℝ}
    (ht : t ∈ laneTimes (bookFlips w) E.margin a) :
    let Φ := E.flat ∘ laneMap (centres (bookWord w) ∘ (bookSchedule w).time)
      (faceCorners (bookFlips w)[a.1.1] a.2)
    (depthCoord (fderiv ℝ Φ (0, 0, t) (0, 0, 1)) (fderiv ℝ Φ (0, 0, t) (1, 0, 0))).im = 0 →
      0 < (depthCoord (fderiv ℝ Φ (0, 0, t) (0, 0, 1)) (fderiv ℝ Φ (0, 0, t) (1, 0, 0))).re := by
  intro Φ
  set hr := bookSchedule w
  set c := centres (bookWord w) ∘ hr.time
  set tri : Ordered (Vertex n) := (faceCorners (bookFlips w)[a.1.1] a.2, true)
  have hΛ : ContDiff ℝ ∞ (laneMap c tri.1) := contDiff_laneMap (contDiff_centres_time hr) _
  have hΦ : Differentiable ℝ Φ := (E.contDiff_flat.comp hΛ).differentiable (by simp)
  obtain ⟨φ, u, hM, hzero⟩ : ∃ (φ : ℝ → ℝ) (u : ℂ),
      E.moves =ᶠ[𝓝 (laneMap c tri.1 (0, 0, t))] (fun x => x + φ x.2.2 • toSpace u 0) ∧
      ((t < 2 * E.seamTime ∨ 1 - 2 * E.seamTime < t) → φ t = 0) := by
    rw [laneMap_axis]
    rcases E.moves_lane ht with h | ⟨hw, φ, u, h⟩
    · exact ⟨fun _ => 0, 0, h.trans (Eventually.of_forall fun x => by simp), fun _ => rfl⟩
    · refine ⟨φ, u, h, fun hseam => ?_⟩
      obtain ⟨h₀, h₁⟩ := E.window_time_still hw
      rcases hseam with h' | h' <;> linarith
  have hgerm : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ), t), E.moves (laneMap c tri.1 q) =
      laneMap c tri.1 q + φ q.2.2 • toSpace u 0 :=
    (hΛ.continuous.continuousAt.eventually hM).mono fun q hq => hq
  -- the height
  have hheight : ∀ v, (fderiv ℝ Φ (0, 0, t) v).2.2 = -v.2.2 / (1 - 2 * E.margin) := fun v => by
    have h₁ : HasFDerivAt (fun q => (Φ q).2.2)
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          (fderiv ℝ Φ (0, 0, t))) (0, 0, t) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp _ (hΦ _).hasFDerivAt
    have h₂ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (1 - E.margin - q.2.2) / (1 - 2 * E.margin))
        ((1 - 2 * E.margin)⁻¹ • -((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (0, 0, t) := by
      simpa only [div_eq_inv_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_comp,
      comp_apply, ContinuousLinearMap.coe_snd'] using (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_sub (1 - E.margin)).const_mul
          (1 - 2 * E.margin)⁻¹
    have e : (fun q => (Φ q).2.2) =ᶠ[𝓝 (0, 0, t)]
        fun q => (1 - E.margin - q.2.2) / (1 - 2 * E.margin) := by
      filter_upwards [hgerm] with q hq
      show (E.flat _).2.2 = _
      rw [E.flat_height, hq]
      simp [laneMap, toSpace]
    have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L v)
      (h₁.unique (h₂.congr_of_eventuallyEq e))
    simpa [div_eq_inv_mul] using this
  refine DefectTQFT.FRS.re_depthCoord_pos_of_level ?_ (by simp [hheight]) ?_
  · rw [hheight]
    exact div_ne_zero (by norm_num) E.one_sub_pos.ne'
  -- across
  have hcurve : HasDerivAt (fun x : ℝ => Φ (x, 0, t)) (fderiv ℝ Φ (0, 0, t) (1, 0, 0)) 0 :=
    (hΦ _).hasFDerivAt.comp_hasDerivAt_of_eq (f := fun x : ℝ => (x, (0 : ℝ), t)) 0
      ((hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)) rfl
  set z₀ := centroid (c t) tri
  set ℓ := laneFraming (c t) tri
  have hline : ∀ᶠ x in 𝓝 (0 : ℝ), Φ (x, 0, t) =
      seamScreen n E.margin (fun i => seamPoint n (.inl i)) (seamSlope n) E.seamTime E.seamRoom
        E.saturation (screen n E.margin (toSpace (z₀ + φ t • u + x • ℓ) t)) := by
    filter_upwards [(Continuous.prodMk continuous_id continuous_const).continuousAt.eventually
      (f := fun x : ℝ => (x, (0 : ℝ), t)) hgerm] with x hx
    show E.flat (laneMap c tri.1 (x, 0, t)) = _
    rw [flat, comp_apply, comp_apply, hx]
    simp only [laneMap_fst_axis]
    congr 2
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [toSpace, z₀, ℓ] <;> ring
  have hsc := Coordinates.straightScale_pos n
  set sl := slant (straightPos n (z₀ + φ t • u)) with hsl
  have hpage : ∀ x : ℝ, slant (straightPos n (straightPoint (toSpace (z₀ + φ t • u + x • ℓ) t))) =
      sl + x • ((straightScale n : ℝ) • slant ℓ) := fun x => by
    apply Complex.ext <;>
      simp [hsl, slant, Coordinates.straightPos_eq, straightPoint, toSpace, Complex.real_smul] <;>
      ring
  by_cases hstill : t ∈ Icc (2 * E.seamTime) (1 - 2 * E.seamTime)
  · intro h21
    exfalso
    have hs : (slant ℓ).re ≠ 0 := by
      obtain ⟨k, hk, h₀, h₁, i, hi⟩ := exists_lane_table hr E.margin_pos.le ht
      have := Stages.slant_laneFraming_book w hk
        ⟨Or.inr (by linarith), Or.inr (by linarith)⟩ i (t := t)
      simpa only [laneFraming, hi, ℓ, tri] using this
    have e : (fun x : ℝ => (Φ (x, 0, t)).2.1) =ᶠ[𝓝 0] fun x => 4 / 3 *
        ((sl.re + x * (straightScale n * (slant ℓ).re)) - mid n) + 1 / 2 := by
      filter_upwards [hline] with x hx
      rw [hx, E.seamScreen_still (p := toSpace _ t) hstill]
      simp only [screen, hpage]
      simp [Complex.real_smul]
    have hd : HasDerivAt (fun x : ℝ => (Φ (x, 0, t)).2.1)
        (fderiv ℝ Φ (0, 0, t) (1, 0, 0)).2.1 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hd' := ((((hasDerivAt_id (0 : ℝ)).mul_const (straightScale n * (slant ℓ).re)).const_add
      sl.re |>.sub_const (mid n)).const_mul (4 / 3 : ℝ) |>.add_const
        (1 / 2 : ℝ)).congr_of_eventuallyEq e
    rw [hd.unique hd'] at h21
    exact hs (by simpa [hsc.ne'] using h21)
  · intro _
    have hseam : t < 2 * E.seamTime ∨ 1 - 2 * E.seamTime < t := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hstill
      exact hstill
    obtain ⟨i, hz, hℓ⟩ := E.exists_seam_row ht hseam
    change z₀ = _ at hz
    change ℓ = _ at hℓ
    have hq : sl = seamPoint n (.inl i) := by
      rw [hsl, hzero hseam, zero_smul, add_zero, hz]
      rfl
    have hℓneg : ℓ.im < 0 := hℓ ▸ Stages.laneFraming_rowTable_im_neg i
    set β := seamBump E.seamTime t
    have hnear : ∀ᶠ x in 𝓝 (0 : ℝ),
        |x * (straightScale n * (slant ℓ).re)| < E.seamRoom ∧
          |x * (straightScale n * ℓ.im)| < E.saturation := by
      refine (((continuous_id.mul continuous_const).abs.continuousAt).eventually_lt
        continuousAt_const ?_).and (((continuous_id.mul continuous_const).abs.continuousAt)
          |>.eventually_lt continuousAt_const ?_)
      · simpa using E.seamRoom_pos
      · simpa using E.saturation_pos
    have e : (fun x : ℝ => (Φ (x, 0, t)).1) =ᶠ[𝓝 0] fun x =>
        1 / 2 - (sl.im + x * (straightScale n * ℓ.im) - β * sl.im) := by
      filter_upwards [hline, hnear] with x hx ⟨hre, him⟩
      rw [hx]
      simp only [seamScreen, Coordinates.screenPage_screen, hpage,
        Coordinates.screenTime_screen n E.one_sub_pos.ne']
      rw [Coordinates.seamShift_near _ E.seamTime_pos E.seamTime_le_quarter E.seamRoom_pos
        E.saturation_pos (fun _ _ h => E.seam_apart (Sum.inl_injective.ne h)) _ (i := i)
        (by simpa [hq, Complex.real_smul] using hre.le)
        (by simpa [hq, Complex.real_smul, slant] using him.le)]
      simp [β, toSpace, hq, Complex.real_smul, slant]
    have hd : HasDerivAt (fun x : ℝ => (Φ (x, 0, t)).1)
        (fderiv ℝ Φ (0, 0, t) (1, 0, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hd' := (((hasDerivAt_id (0 : ℝ)).mul_const (straightScale n * ℓ.im)).const_add sl.im
      |>.sub_const (β * sl.im) |>.const_sub (1 / 2 : ℝ)).congr_of_eventuallyEq e
    rw [hd.unique hd']
    linarith [mul_pos hsc (neg_pos.2 hℓneg)]

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
