/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneFraming
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Drawing
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassagePieces

/-!
# The framings of the pieces of a book in the box

The continued leg of a face is first the moved leg in its window, whose framing turns as the table
says, and then a strand.  So in the box its framing points to the viewer wherever it is seen along
it, but for at most one passage before the cut, and none when the leg starts in front.  The
corrections in the columns shear the depth and keep all this.

## Main results

* `Cell.BookScene.shown_leg_rule`: the rule of a continued leg.
* `Cell.BookScene.shown_slot_front`: the slots are framed to the viewer.
* `Cell.BookScene.front_or_passage`: every ribbon of the diagram is in front or has one passage.
-/

open Set Filter Function Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (screen)
open Model (Vertex centres)
open Stages (bookFlips bookWord bookSchedule)
open DefectTQFT.FRS (depthCoord)
open DualModel (leg legFraming)

/-- The place across of a framing in the plane of the velocity and of a second vector. -/
theorem depthCoord_axis (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (θ' x y : ℝ) :
    (depthCoord (A (θ' • (0, 0, 1))) (A (x, 0, y))).im =
        θ' * x * (depthCoord (A (0, 0, 1)) (A (1, 0, 0))).im ∧
      (depthCoord (A (θ' • (0, 0, 1))) (A (x, 0, y))).re =
        θ' ^ 2 * x * (depthCoord (A (0, 0, 1)) (A (1, 0, 0))).re := by
  have h : ((x, 0, y) : ℝ × ℝ × ℝ) = x • (1, 0, 0) + y • (0, 0, 1) := by simp
  rw [h]
  simp only [map_add, map_smul]
  exact DefectTQFT.FRS.depthCoord_smul_add _ _ θ' x y

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack} (E : BookScene C)

namespace BookScene

theorem differentiable_flat : Differentiable ℝ E.flat :=
  E.contDiff_flat.differentiable (by simp)

/-- **In a window the map before the columns is the moved screen.** -/
theorem flat_window {k : Fin (bookFlips w).length} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ windowPart (bookSchedule w) C.straighten k) :
    E.flat =ᶠ[𝓝 p] screen n E.margin ∘ (C.move k).apply 1 := by
  have hM := E.isMoved.eventually_move k p hp
  refine (E.flat_eventuallyEq (E.window_time_still (j := k) ?_)).trans
    (hM.mono fun x hx => congrArg (screen n E.margin) hx)
  rw [hM.self_of_nhds]
  rcases C.maps k 1 ⟨zero_le_one, le_rfl⟩ p hp with h | h
  · exact h.2.le
  · rw [Coordinates.SpiderMove.apply_of_still (C.isWindowMove k).toIsFit h 1]
    exact hp.2.2

/-- The curve of a face. -/
abbrev legPath (a : Fin (bookFlips w).length × Fin 4) : ℝ → ℝ × ℝ × ℝ :=
  legCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten C.depth
    E.margin a

/-- The place across of its framing before the columns. -/
abbrev turnBefore (e : Fin (bookFlips w).length × Fin 4 → ℝ)
    (a : Fin (bookFlips w).length × Fin 4) (t : ℝ) : ℂ :=
  depthCoord (fderiv ℝ E.flat (E.legPath a t) (deriv (E.legPath a) t))
    (fderiv ℝ E.flat (E.legPath a t) (legNormal (centres (bookWord w) ∘ (bookSchedule w).time)
      (bookFlips w) C.straighten C.depth E.margin e a t))

variable (e : Fin (bookFlips w).length × Fin 4 → ℝ) (a : Fin (bookFlips w).length × Fin 4)

/-- The place across of the framing in the box. -/
abbrev turnShown (t : ℝ) : ℂ :=
  depthCoord (deriv (shownCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten C.depth E.margin E.map E.slot (Sum.inl a)) t)
    (shownFrame (κ := Fin n) (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten C.depth E.margin e E.map (Sum.inl a) t)

/-- **The columns keep the rules.** -/
theorem sign_turnShown (t : ℝ) :
    SignType.sign (E.turnShown e a t).im = SignType.sign (E.turnBefore e a t).im ∧
      ((E.turnBefore e a t).im = 0 →
        SignType.sign (E.turnShown e a t).re = SignType.sign (E.turnBefore e a t).re) := by
  set g : ℝ × ℝ → ℝ := fun y => Coordinates.columnDepth C.point
    (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration
    (1 - E.margin - (1 - 2 * E.margin) * y.2) (Model.mid n + 3 / 4 * (y.1 - 1 / 2))
  have hg : Differentiable ℝ g :=
    ((Coordinates.contDiff_columnDepth C.point _ s.slopes C.width C.duration_pos C.duration_lt).comp
      ((contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk
        (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))))).differentiable
      (by simp)
  have hd : DifferentiableAt ℝ (E.legPath a) t :=
    (E.isShownBook.contDiff_legCurve a).differentiable (by simp) t
  have hshift : Differentiable ℝ fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2) :=
    (differentiable_fst.add (hg.comp differentiable_snd)).prodMk differentiable_snd
  have hmap : ∀ v, fderiv ℝ E.map (E.legPath a t) v =
      fderiv ℝ (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) (E.flat (E.legPath a t))
        (fderiv ℝ E.flat (E.legPath a t) v) := fun v => by
    rw [show E.map = (fun y : ℝ × ℝ × ℝ => (y.1 + g y.2, y.2)) ∘ E.flat from rfl,
      fderiv_comp _ (hshift _) (E.differentiable_flat _)]
    rfl
  have hc : deriv (shownCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten C.depth E.margin E.map E.slot (Sum.inl a)) t =
      fderiv ℝ E.map (E.legPath a t) (deriv (E.legPath a) t) :=
    ((E.contDiff_map.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv
  simp only [turnShown, turnBefore, shownFrame, Sum.elim_inl, hc, hmap]
  exact DefectTQFT.FRS.sign_depthCoord_depthShift hg _ _ _

variable {t : ℝ}

private theorem hwindow (k : Fin (bookFlips w).length) (v : ℝ)
    (hv : |((bookFlips w).length : ℝ) * v - (k.1 + 1 / 2)| ≤ 1 / 10) :
    (centres (bookWord w) ∘ (bookSchedule w).time) v =
      (centres (bookWord w) ∘ (bookSchedule w).time)
        ((k.1 + 1 / 2) / (bookFlips w).length) := by
  rw [centres_time_of_window _ k hv, centres_time_middle _ k]

/-- The turn of the moved leg of a window is read before the columns. -/
theorem windowTurn_eq (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := spider ((centres (bookWord w) ∘ (bookSchedule w).time)
      ((a.1.1 + 1 / 2) / (bookFlips w).length)) (bookFlips w)[a.1.1] (C.straighten a.1)
      (bookFlips w).length a.1
    windowTurn (bookSchedule w) a.1 (C.move a.1) (C.straighten a.1) E.margin a.2 t =
      depthCoord (fderiv ℝ E.flat (P (leg a.2 t)) (deriv (P ∘ leg a.2) t))
        (fderiv ℝ E.flat (P (leg a.2 t)) (fderiv ℝ P (leg a.2 t) (legFraming a.2 t))) := by
  intro P
  have hS := C.straightening
  have hP : Differentiable ℝ P :=
    (contDiff_spider _ _ (hS a.1).contDiff _ _).differentiable (by simp)
  have hl : DifferentiableAt ℝ (leg a.2) t :=
    (DualModel.contDiff_leg a.2).differentiable (by simp) t
  have hmem := MoveBall.leg_mem_solid a.2 ht
  have hp : P (leg a.2 t) ∈ windowPart (bookSchedule w) C.straighten a.1 := by
    obtain ⟨h₁, h₂⟩ := spider_mem_window (bookSchedule w) hS a.1 hmem
    exact ⟨Or.inl (mem_iUnion.2 ⟨a.1, mem_image_of_mem _ (Or.inr (mem_iUnion.2
      ⟨a.2, mem_image_of_mem _ ht⟩))⟩), h₁, h₂.trans (by norm_num)⟩
  have hev := E.flat_window hp
  have e : centres (bookWord w) ((bookSchedule w).depth (a.1.1 + 1)) =
      (centres (bookWord w) ∘ (bookSchedule w).time) ((a.1.1 + 1 / 2) / (bookFlips w).length) :=
    (centres_time_middle (bookSchedule w) a.1).symm
  have hF : (fun v => screen n E.margin ((C.move a.1).apply 1 (P v))) =ᶠ[𝓝 (leg a.2 t)]
      E.flat ∘ P :=
    (hP.continuous.continuousAt.eventually hev).mono fun v hv => hv.symm
  have hleg : windowLeg (bookSchedule w) a.1 (C.move a.1) (C.straighten a.1) E.margin a.2 =
      (fun v => screen n E.margin ((C.move a.1).apply 1 (P v))) ∘ leg a.2 := by
    funext v
    simp only [windowLeg, e]
    rfl
  have hd := ((E.differentiable_flat _).hasFDerivAt.comp_hasDerivAt t
    ((hP _).hasFDerivAt.comp_hasDerivAt t hl.hasDerivAt)).congr_of_eventuallyEq
      (f₁ := (fun v => screen n E.margin ((C.move a.1).apply 1 (P v))) ∘ leg a.2)
      (hl.continuousAt.eventually hF)
  simp only [windowTurn, windowFraming, hleg, e]
  rw [hd.deriv,
    show fderiv ℝ (fun v => screen n E.margin ((C.move a.1).apply 1 (P v))) (leg a.2 t) =
      (fderiv ℝ E.flat (P (leg a.2 t))).comp (fderiv ℝ P (leg a.2 t)) from
      hF.fderiv_eq.trans (fderiv_comp _ (E.differentiable_flat _) (hP _)),
    ((hP _).hasFDerivAt.comp_hasDerivAt t hl.hasDerivAt).deriv]
  rfl

/-- The spider of a flip of the book, straight. -/
abbrev bookSpider : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  spider ((centres (bookWord w) ∘ (bookSchedule w).time)
    ((a.1.1 + 1 / 2) / (bookFlips w).length)) (bookFlips w)[a.1.1] (C.straighten a.1)
    (bookFlips w).length a.1

/-- The time of the point of a leg near its face. -/
abbrev collarTime (u : ℝ) : ℝ :=
  rayTime (bookFlips w)[a.1.1] (C.straighten a.1) (bookFlips w).length a.1.1 a.2
    (axisPoint (legDepth u))

/-- The coordinates about the strand of a face. -/
abbrev bookLane : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  laneMap (centres (bookWord w) ∘ (bookSchedule w).time) (faceCorners (bookFlips w)[a.1.1] a.2)

private theorem hcut : IsCut ((bookSchedule w).ratios a.1) (flipCorner
    ((centres (bookWord w) ∘ (bookSchedule w).time)
      ((a.1.1 + 1 / 2) / (bookFlips w).length)) (bookFlips w)[a.1.1]) := by
  rw [spiderCorner_eq]; exact isCut_quadCorner _ _

/-- **Within the collar a leg runs along the strand of its face.** -/
theorem collar_leg {u : ℝ} (hu : u ∈ Ico (legCut (C.depth a.1)) 1) :
    bookSpider (C := C) a ∘ leg a.2 =ᶠ[𝓝 u]
        (fun x => bookLane a (axisPoint (collarTime (C := C) a x))) ∧
      fderiv ℝ (bookSpider (C := C) a) (leg a.2 u) (legFraming a.2 u) =
        fderiv ℝ (bookLane a) (axisPoint (collarTime (C := C) a u))
          (rayTilt (bookFlips w)[a.1.1] (C.straighten a.1) (bookFlips w).length a.1.1 a.2 u) := by
  have hc := contDiff_centres_time (bookSchedule w)
  obtain ⟨h₁, h₂, h₃⟩ := legDepth_lt (C.straightening a.1).pos hu
  refine ⟨?_, (spider_leg_eq_lane hc (C.straightening a.1) a.1.pos (hcut a) (hwindow a.1)
    h₁ h₂.le h₃.le).2⟩
  have hd := contDiff_legDepth.continuous
  filter_upwards [hd.continuousAt.eventually_mem (Ioo_mem_nhds h₁.1 h₁.2),
    hd.continuousAt.eventually_lt continuousAt_const h₂, eventually_ge_nhds h₃] with x x₁ x₂ x₃
  exact (spider_leg_eq_lane hc (C.straightening a.1) a.1.pos (hcut a) (hwindow a.1)
    x₁ x₂.le x₃).1

/-- **Up to the cut the leg turns as in its window.** -/
theorem turnBefore_of_le (ht : t ∈ Icc (0 : ℝ) (legCut (C.depth a.1))) :
    E.turnBefore e a t =
      windowTurn (bookSchedule w) a.1 (C.move a.1) (C.straighten a.1) E.margin a.2 t := by
  have hS := C.straightening a.1
  obtain ⟨hT₀, hT₁⟩ := legCut_mem hS.pos
  rw [E.windowTurn_eq a ⟨ht.1, ht.2.trans hT₁.le⟩]
  have hev : E.legPath a =ᶠ[𝓝 t] bookSpider (C := C) a ∘ leg a.2 := by
    rcases ht.2.lt_or_eq with h | rfl
    · exact (branch_eventually_leg (e := 0) h).1
    refine ((branch_eventually_lane (e := 0) (contDiff_centres_time (bookSchedule w)) hS a.1.pos
      (hcut a) (hwindow a.1) le_rfl).1).trans ?_
    filter_upwards [eventually_le_nhds (show legCut (C.depth a.1) <
        (1 + legCut (C.depth a.1)) / 2 by linarith),
      (collar_leg (C := C) a (left_mem_Ico.2 hT₁)).1] with x x₁ x₂
    rw [branchTime_of_le hS.pos x₁, x₂]
  simp only [turnBefore]
  rw [hev.self_of_nhds, hev.deriv_eq, legNormal, branchFraming, if_pos ht.2]
  rfl

/-- The shown derivative along a strand, before the columns. -/
theorem fderiv_flat_lane (x : ℝ) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ E.flat (bookLane a (axisPoint x)) (fderiv ℝ (bookLane a) (axisPoint x) v) =
      fderiv ℝ (E.flat ∘ bookLane a) (axisPoint x) v := by
  rw [fderiv_comp _ (E.differentiable_flat _)
    ((contDiff_laneMap (contDiff_centres_time (bookSchedule w)) _).differentiable (by simp) _)]
  rfl

/-- The place across of the framing of a strand. -/
abbrev laneTurn (x : ℝ) : ℂ :=
  depthCoord (fderiv ℝ (E.flat ∘ bookLane a) (axisPoint x) (0, 0, 1))
    (fderiv ℝ (E.flat ∘ bookLane a) (axisPoint x) (1, 0, 0))

/-- **Within the collar the framing of the strand is to one side.** -/
theorem laneTurn_collar_ne {u : ℝ} (hu : u ∈ Ico (legCut (C.depth a.1)) 1) :
    (E.laneTurn a (collarTime (C := C) a u)).im ≠ 0 := by
  intro h₀
  have hS := C.straightening a.1
  have hu' : u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (by linarith [(legCut_mem hS.pos).1]) hu.1, hu.2.le⟩
  refine (C.turn a.1 E.margin E.margin_lt_half a.2).1.1 u ⟨hu.1, hu.2.le⟩ ?_
  show (windowTurn (bookSchedule w) a.1 (C.move a.1) (C.straighten a.1) E.margin a.2 u).im = 0
  have hrd : HasDerivAt (collarTime (C := C) a)
      (fderiv ℝ (rayTime (bookFlips w)[a.1.1] (C.straighten a.1) (bookFlips w).length a.1.1 a.2)
        (axisPoint (legDepth u)) (-(17 / 20 : ℝ) • (0, 0, 1))) u :=
    ((contDiff_rayTime _ hS.contDiff).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_axisPoint (hasDerivAt_legDepth u))
  obtain ⟨hev, hfr⟩ := collar_leg (C := C) a hu
  have hd : deriv (bookSpider (C := C) a ∘ leg a.2) u =
      fderiv ℝ (bookLane a) (axisPoint (collarTime (C := C) a u))
        (fderiv ℝ (rayTime (bookFlips w)[a.1.1] (C.straighten a.1) (bookFlips w).length a.1.1 a.2)
          (axisPoint (legDepth u)) (-(17 / 20 : ℝ) • (0, 0, 1)) • (0, 0, 1)) :=
    ((((contDiff_laneMap (contDiff_centres_time (bookSchedule w)) _).differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_axisPoint hrd)).congr_of_eventuallyEq hev).deriv
  rw [E.windowTurn_eq a hu']
  show (depthCoord (fderiv ℝ E.flat ((bookSpider (C := C) a ∘ leg a.2) u)
      (deriv (bookSpider (C := C) a ∘ leg a.2) u))
    (fderiv ℝ E.flat ((bookSpider (C := C) a ∘ leg a.2) u)
      (fderiv ℝ (bookSpider (C := C) a) (leg a.2 u) (legFraming a.2 u)))).im = 0
  rw [hd, hfr, hev.self_of_nhds, fderiv_flat_lane, fderiv_flat_lane, rayTilt,
    (depthCoord_axis _ _ _ _).1, h₀, mul_zero]

/-- **From the cut on a framing seen along the curve points to the viewer.** -/
theorem re_turnBefore_pos (he : 0 < e a) (ht : t ∈ Icc (legCut (C.depth a.1)) 1)
    (him : (E.turnBefore e a t).im = 0) : 0 < (E.turnBefore e a t).re := by
  set f := (bookFlips w)[a.1.1]
  set δ := C.depth a.1
  set L := faceLevel (bookFlips w) E.margin a
  set θ := branchTime f (C.straighten a.1) (bookFlips w).length a.1.1 a.2 δ L
  have hS := C.straightening a.1
  have hc := contDiff_centres_time (bookSchedule w)
  have hgap := faceLevel_gap (valid_flip (bookSchedule w)) E.margin_le a
  have hθd := ((contDiff_branchTime (f := f) (F := (bookFlips w).length) (k := a.1.1) (j := a.2)
    (δ := δ) (L := L) hS.contDiff).differentiable (by simp) t).hasDerivAt
  have hθ' : deriv θ t ≠ 0 :=
    right_ne_zero_of_mul (deriv_branchTime_neg hS a.1.pos hgap ht).ne
  obtain ⟨h₁, h₂⟩ := branch_eventually_lane (L := L) (e := e a) hc hS a.1.pos (hcut a)
    (hwindow a.1) ht.1
  have hd : deriv (E.legPath a) t =
      fderiv ℝ (bookLane a) (axisPoint (θ t)) (deriv θ t • (0, 0, 1)) :=
    ((((contDiff_laneMap hc _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_axisPoint hθd)).congr_of_eventuallyEq h₁).deriv
  have hcurve : E.legPath a t = bookLane a (axisPoint (θ t)) := h₁.self_of_nhds
  have hν : legNormal (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
      C.depth E.margin e a t = fderiv ℝ (bookLane a) (axisPoint (θ t))
        (branchTilt f (C.straighten a.1) (bookFlips w).length a.1.1 a.2 δ (e a) t) :=
    h₂.self_of_nhds
  have hx : 0 < (1 - levelShare δ t) / 2 + levelShare δ t * e a := by
    obtain ⟨h0, h1⟩ := levelShare_mem (δ := δ) t
    rcases h0.lt_or_eq with h | h
    · linarith [mul_pos h he]
    · rw [← h]; norm_num
  rw [turnBefore, hcurve, hd, hν, fderiv_flat_lane, fderiv_flat_lane, branchTilt,
    (depthCoord_axis _ _ _ _).1, mul_eq_zero] at him
  rw [turnBefore, hcurve, hd, hν, fderiv_flat_lane, fderiv_flat_lane, branchTilt,
    (depthCoord_axis _ _ _ _).2]
  have him₀ := him.resolve_left (mul_ne_zero hθ' hx.ne')
  refine mul_pos (mul_pos (pow_two_pos_of_ne_zero hθ') hx) ?_
  rcases (image_branchTime hS a.1.pos hgap ▸ mem_image_of_mem θ ht :
    θ t ∈ faceSpan f (bookFlips w).length a.1.1 a.2 L ∪ _) with h | ⟨u, hu, hθu⟩
  · exact E.flat_lane_front (laneTimes_eq_faceSpan E.margin a ▸ h) him₀
  · exact absurd him₀ (hθu ▸ E.laneTurn_collar_ne a hu)

/-- **The rule of a continued leg in the box**: in front, or one passage before the cut; none when
the leg starts in front. -/
theorem shown_leg_rule (he : 0 < e a) :
    let γ := shownCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
      C.depth E.margin E.map E.slot (Sum.inl a)
    let ν := shownFrame (κ := Fin n) (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
      C.straighten C.depth E.margin e E.map (Sum.inl a)
    (IsInFront γ ν ∨ HasPassage γ ν) ∧
      (HasFrontStart (windowDepthForm (bookSchedule w) a.1)
          (windowAcrossForm (bookSchedule w) a.1) (s.index a.1) (s.back a.1) a.2 →
        IsInFront γ ν) := by
  intro γ ν
  set cut := legCut (C.depth a.1)
  set z := fun t => windowTurn (bookSchedule w) a.1 (C.move a.1) (C.straighten a.1) E.margin a.2 t
  obtain ⟨hT₀, hT₁⟩ := legCut_mem (C.straightening a.1).pos
  obtain ⟨⟨hend, hturn⟩, hfront⟩ := C.turn a.1 E.margin E.margin_lt_half a.2
  have hlow : ∀ t ∈ Icc (0 : ℝ) cut,
      SignType.sign (E.turnShown e a t).im = SignType.sign (z t).im ∧
        ((z t).im = 0 → SignType.sign (E.turnShown e a t).re = SignType.sign (z t).re) :=
    fun t ht => by simpa only [z, ← E.turnBefore_of_le e a ht] using E.sign_turnShown e a t
  have hhigh : ∀ t ∈ Icc cut 1, (depthCoord (deriv γ t) (ν t)).im = 0 →
      0 < (depthCoord (deriv γ t) (ν t)).re := fun t ht h0 => by
    obtain ⟨h₁, h₂⟩ := E.sign_turnShown e a t
    have h0' : (E.turnBefore e a t).im = 0 := by
      rw [← sign_eq_zero_iff, ← h₁, sign_eq_zero_iff]; exact h0
    exact sign_eq_one_iff.1 ((h₂ h0').trans (sign_pos (E.re_turnBefore_pos e a he ht h0')))
  have hzero : ∀ t ∈ Icc (0 : ℝ) cut, (depthCoord (deriv γ t) (ν t)).im = 0 →
      (z t).im = 0 ∧ (0 < (z t).re → 0 < (depthCoord (deriv γ t) (ν t)).re) ∧
        ((z t).re < 0 → (depthCoord (deriv γ t) (ν t)).re < 0) := fun t ht h0 => by
    obtain ⟨h₁, h₂⟩ := hlow t ht
    have h0' : (z t).im = 0 := by
      rw [← sign_eq_zero_iff, ← h₁, sign_eq_zero_iff]; exact h0
    exact ⟨h0', fun h => sign_eq_one_iff.1 ((h₂ h0').trans (sign_pos h)),
      fun h => sign_eq_neg_one_iff.1 ((h₂ h0').trans (sign_neg h))⟩
  have hall : (∀ t ∈ Icc (0 : ℝ) 1, (z t).im = 0 → 0 < (z t).re) → IsInFront γ ν :=
    fun h t ht h0 => by
      rcases le_total t cut with hle | hle
      · obtain ⟨h₁, h₂, -⟩ := hzero t ⟨ht.1, hle⟩ h0
        exact h₂ (h t ht h₁)
      · exact hhigh t ⟨hle, ht.2⟩ h0
  refine ⟨?_, fun h => hall (hfront h)⟩
  rcases hturn with h | ⟨b, hb, hside, hback, hpos⟩
  · exact Or.inl (hall h)
  have hcb : b ∈ Icc (0 : ℝ) cut := ⟨hb.1.le, hb.2.le⟩
  refine Or.inr ⟨b, cut, hb.1, hT₁, ?_, fun t ht h0 => ?_, fun t ht hnot h0 => ?_⟩
  · rw [← sign_eq_one_iff, sign_mul]
    refine (congrArg₂ (· * ·) (hlow b hcb).1 (hlow cut ⟨by linarith, le_rfl⟩).1).trans ?_
    rw [← sign_mul, sign_eq_one_iff]
    exact hside cut ⟨le_rfl, hT₁.le⟩
  · obtain ⟨h₁, -, h₃⟩ := hzero t ⟨hcb.1.trans ht.1, ht.2⟩ h0
    exact h₃ (hback t ht h₁)
  · rcases lt_or_ge t b with hlt | hge
    · obtain ⟨h₁, h₂, -⟩ := hzero t ⟨ht.1, hlt.le.trans hcb.2⟩ h0
      exact h₂ (hpos t ⟨ht.1, hlt⟩ h₁)
    · exact hhigh t ⟨(lt_of_not_ge fun hle => hnot ⟨hge, hle⟩).le, ht.2⟩ h0

/-- **The slots are framed to the viewer.** -/
theorem shown_slot_front (x : Fin n) :
    IsInFront (shownCurve (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
        C.straighten C.depth E.margin E.map E.slot (Sum.inr x))
      (shownFrame (κ := Fin n) (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w)
        C.straighten C.depth E.margin e E.map (Sum.inr x)) :=
  isInFront_depth fun z hz h => by
    have h' : (deriv (E.slot x) z).2.2 = 0 := congrArg Prod.snd h
    simp [E.isShownBook.deriv_slot x hz] at h'

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [RightRigidCategory D]
  {obj : Fin (bookFlips w).length → Fin 4 → D} {coupon : Fin (bookFlips w).length → Arrow D}
  {up : Bool} {slotCol : Fin n → D} {A B : Boundary D}

/-- **Every ribbon of the diagram of a book is in front or has one passage**, as of two joined
faces one starts in front. -/
theorem front_or_passage
    (h : IsShownBy (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten
      C.depth E.margin e E.map E.slot obj coupon up slotCol A B) (q) :
    IsInFront (h.diagram.strand q) (h.diagram.framing q) ∨
      HasPassage (h.diagram.strand q) (h.diagram.framing q) := by
  refine h.assembly.front_or_passage (fun p => by rcases p with a | x <;> rfl) (fun p => ?_)
    (fun p p' hne hm => ?_) q
  · rcases p with a | x
    · exact (E.shown_leg_rule e a (h.scale_pos a)).1
    · exact Or.inl (E.shown_slot_front e x)
  · obtain ⟨a, a', hp, hz, hz'⟩ := h.exists_of_mate_ne (z := (p, true)) (fun he => hne
      (congrArg Prod.fst (he.symm.trans hm)))
    obtain rfl : p = Sum.inl a := congrArg Prod.fst hz
    obtain rfl : p' = Sum.inl a' := congrArg Prod.fst (hm.symm.trans hz')
    by_cases haway : IsAwayLeg w a
    · exact Or.inr ((E.shown_leg_rule e a' (h.scale_pos a')).2
        (s.front a'.1 a'.2 (not_isAwayLeg_of_partner hp haway)))
    · exact Or.inl ((E.shown_leg_rule e a (h.scale_pos a)).2 (s.front a.1 a.2 haway))

end BookScene

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
