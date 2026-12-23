import Canon.Bridge.Proofs.Diagram.Code
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Diagram.Reidemeister
import Canon.Diagram.SeifertResolution
import Canon.Diagram.Positive
import Canon.Diagram.Adequate
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.TriangleWrithe

/-!
# Oriented planar codes of the other part of the library as codes with labelled darts and an orientation

A planar `Canon.LinkDiagram` fixes the lower strand on the slots `0` and `2`, entering at the slot
`0`, and records the sign of every crossing. It is read as the code `Diagram.PD.ofUnoriented` of
its edges together with the orientation `Diagram.PD.ofLinkOrientation`.

## Main results

* `Diagram.PD.sign_ofLinkOrientation`: the signs agree.
* `Diagram.PD.numCircles_ofUnoriented`,
  `numCircles_seifertResolution_ofLinkOrientation`: circles of states agree.
* `Diagram.PD.isAAdequate_ofUnoriented_iff`, `isBAdequate_ofUnoriented_iff`: adequacy agrees.
* `Canon.LinkDiagram.IsIso.isoCarrying_ofLinkOrientation`: renumberings go to relabellings that
  carry the directions.
* `Canon.LinkDiagram.isIso_toLinkDiagram_ofUnoriented`,
  `Diagram.PD.isoCarrying_ofUnoriented_toLinkDiagram`: the round trips with
  `Diagram.PD.toLinkDiagram`.
-/

namespace Diagram.PD

/-! ### Unoriented counts and properties -/

section Unoriented

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar)

/-- The classes of slots under the edges and an involution are the closed curves of the same
pairings read on darts. -/
theorem numClassesUnder_edge_eq_numCircles {τ : Fin D.numCrossings × Fin 4 → _}
    (hτ : Function.Injective τ) {τ' : (ofUnoriented D h).Dart → (ofUnoriented D h).Dart}
    (he : ∀ x, τ' x = τ x) :
    Canon.numClassesUnder D.edge τ = StateCircles.numCircles (ofUnoriented D h).edge τ' := by
  obtain rfl : τ' = τ := funext he
  refine (Canon.numClassesUnder_eq_card_quotient D.edge.injective hτ).trans ?_
  have hs : Canon.generatedSetoid D.edge τ' =
      StateCircles.circleSetoid (ofUnoriented D h).edge τ' := by
    refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_) <;>
      rintro x y (hxy | hxy)
    · exact .rel _ _ (Or.inl hxy.symm)
    · exact .rel _ _ (Or.inr hxy.symm)
    · exact .rel _ _ (Or.inl hxy.symm)
    · exact .rel _ _ (Or.inr hxy.symm)
  rw [StateCircles.numCircles, ← hs]
  rfl

/-- The crossings that a state smooths in the second way, as a set. -/
def trueSet {n : ℕ} (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun c => s c = true

/-- A set of crossings as the state that smooths just these in the second way. -/
theorem trueSet_decide_mem {n : ℕ} (B : Finset (Fin n)) :
    trueSet (fun c => decide (c ∈ B)) = B := by
  ext c; simp [trueSet]

/-- The smoothing arcs of a state are those of the set of its second smoothings. -/
theorem smooth_ofUnoriented (s : (ofUnoriented D h).State) (x : (ofUnoriented D h).Dart) :
    (ofUnoriented D h).smooth s x = D.smoothPartner (trueSet s) x := by
  obtain ⟨c, i⟩ := x
  have key : ∀ (b : Bool) (i : Fin 4),
      (if (decide (i = 1 ∨ i = 3) == true) = b then i + 1 else i - 1) =
        (if b = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) i else ![1, 0, 3, 2] i) := by decide
  refine ((ofUnoriented D h).smooth_apply s c i).trans ?_
  refine Prod.ext rfl ((key (s c) i).trans ?_)
  have hm : c ∈ trueSet s ↔ s c = true := by simp [trueSet]
  exact (if_congr hm rfl rfl).symm

/-- A state of a code read from an unoriented diagram has as many circles as the set of its
second smoothings. -/
theorem numCircles_ofUnoriented (s : (ofUnoriented D h).State) :
    (ofUnoriented D h).numCircles s = D.stateCircles (trueSet s) := by
  rw [numCircles_eq, Canon.UnorientedDiagram.stateCircles,
    numClassesUnder_edge_eq_numCircles D h (D.smoothPartner_involutive (trueSet s)).injective
      (τ' := (ofUnoriented D h).smooth s) (smooth_ofUnoriented D h s)]
  rfl

/-- Two slots lie on one circle of a state exactly when the two darts do. -/
theorem mem_closureUnder_smoothPartner_iff (s : (ofUnoriented D h).State)
    (x y : Fin D.numCrossings × Fin 4) :
    y ∈ Canon.closureUnder D.edge (D.smoothPartner (trueSet s)) x ↔
      StateCircles.circleSetoid (ofUnoriented D h).edge ((ofUnoriented D h).smooth s) x y := by
  rw [Canon.mem_closureUnder_iff D.edge.injective
    (D.smoothPartner_involutive (trueSet s)).injective]
  constructor
  · intro hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with hab | hab
      · exact .rel _ _ (Or.inl hab.symm)
      · exact .rel _ _ (Or.inr (hab.symm.trans (smooth_ofUnoriented D h s a).symm))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro hxy
    induction hxy with
    | rel a b hab =>
      rcases hab with hab | hab
      · exact .rel _ _ (Or.inl hab.symm)
      · exact .rel _ _ (Or.inr ((smooth_ofUnoriented D h s a).symm.trans hab.symm))
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A-adequacy agrees on a code read from an unoriented diagram. -/
theorem isAAdequate_ofUnoriented_iff : (ofUnoriented D h).IsAAdequate ↔ D.IsAAdequate := by
  rw [IsAAdequate, stateGraph_loopless_iff]
  refine forall_congr' fun c => not_congr ?_
  rw [dartCircle_eq_iff_circleSetoid]
  refine (mem_closureUnder_smoothPartner_iff D h (fun _ => false) (c, 0) (c, 2)).symm.trans ?_
  have he : trueSet (fun _ : Fin D.numCrossings => false) = ∅ := by ext; simp [trueSet]
  exact Iff.of_eq (congrArg (fun B => ((c, 2) : Fin D.numCrossings × Fin 4) ∈
    Canon.closureUnder D.edge (D.smoothPartner B) (c, 0)) he)

/-- B-adequacy agrees on a code read from an unoriented diagram. -/
theorem isBAdequate_ofUnoriented_iff : (ofUnoriented D h).IsBAdequate ↔ D.IsBAdequate := by
  rw [IsBAdequate, stateGraph_loopless_iff]
  refine forall_congr' fun c => not_congr ?_
  rw [dartCircle_eq_iff_circleSetoid]
  refine (mem_closureUnder_smoothPartner_iff D h (fun _ => true) (c, 0) (c, 2)).symm.trans ?_
  have he : trueSet (fun _ : Fin D.numCrossings => true) = Finset.univ := by ext; simp [trueSet]
  exact Iff.of_eq (congrArg (fun B => ((c, 2) : Fin D.numCrossings × Fin 4) ∈
    Canon.closureUnder D.edge (D.smoothPartner B) (c, 0)) he)

end Unoriented

/-! ### Oriented diagrams -/

section Oriented

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- The directions of an oriented diagram on the code read from it; the loops, whose directions the
diagram does not record, are all given the direction `true`. -/
def ofLinkOrientation : (ofUnoriented D.toUnorientedDiagram h).Orientation where
  out := D.isOutgoing
  out_edge := D.isOutgoing_edge
  out_opp := D.isOutgoing_opposite
  loopDir _ := true

/-- The local writhes of an oriented diagram and of the code read from it agree. -/
theorem sign_ofLinkOrientation (c : Fin D.numCrossings) :
    (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = D.sign c := by
  show (if ((false == D.isPositive c) != true) then (1 : ℤ) else -1) =
    if D.isPositive c then 1 else -1
  cases D.isPositive c <;> rfl

/-- A crossing of the code read from an oriented diagram is positive exactly when the crossing of
the diagram is. -/
theorem sign_ofLinkOrientation_eq_one_iff (c : Fin D.numCrossings) :
    (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = 1 ↔
      D.isPositive c = true := by
  rw [sign_ofLinkOrientation, Canon.LinkDiagram.sign]
  cases D.isPositive c <;> simp

/-- A crossing of the code read from an oriented diagram is negative exactly when the crossing of
the diagram is. -/
theorem sign_ofLinkOrientation_eq_neg_one_iff (c : Fin D.numCrossings) :
    (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = -1 ↔
      D.isPositive c = false := by
  rw [sign_ofLinkOrientation, Canon.LinkDiagram.sign]
  cases D.isPositive c <;> simp

/-- The positive crossings are as many. -/
theorem card_sign_eq_one_ofLinkOrientation :
    (Finset.univ.filter fun c =>
      (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = 1).card =
        D.numPositive :=
  (Finset.card_filter _ _).trans ((Finset.sum_congr rfl fun c _ =>
    if_congr (sign_ofLinkOrientation_eq_one_iff D h c) rfl rfl).trans
      (Finset.card_filter _ _).symm)

/-- The negative crossings are as many. -/
theorem card_sign_eq_neg_one_ofLinkOrientation :
    (Finset.univ.filter fun c =>
      (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = -1).card =
        D.numNegative :=
  (Finset.card_filter _ _).trans ((Finset.sum_congr rfl fun c _ =>
    if_congr (sign_ofLinkOrientation_eq_neg_one_iff D h c) rfl rfl).trans
      (Finset.card_filter _ _).symm)

/-- The Seifert circles are as many. -/
theorem numCircles_seifertResolution_ofLinkOrientation :
    (ofUnoriented D.toUnorientedDiagram h).numCircles
        ((ofUnoriented D.toUnorientedDiagram h).seifertResolution (ofLinkOrientation D h)) =
      D.numSeifertCircles := by
  refine (numCircles_ofUnoriented D.toUnorientedDiagram h _).trans
    (congrArg D.stateCircles ?_)
  show trueSet (fun c : Fin D.numCrossings =>
      decide ((ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = -1)) = _
  exact Finset.filter_congr fun c _ =>
    decide_eq_true_iff.trans (sign_ofLinkOrientation_eq_neg_one_iff D h c)

end Oriented

end Diagram.PD

namespace Canon.LinkDiagram

open _root_.Diagram.PD

/-- Renumberings of oriented planar diagrams go to relabellings that carry the directions. -/
theorem IsIso.isoCarrying_ofLinkOrientation {D D' : LinkDiagram} (h : D.IsIso D')
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (ofUnoriented D.toUnorientedDiagram hD).IsoCarrying (ofUnoriented D'.toUnorientedDiagram hD')
      (ofLinkOrientation D hD).out (ofLinkOrientation D' hD').out := by
  obtain ⟨hl, e, hp, he⟩ := h
  refine ⟨hl, e, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [add_zero, add_zero]
    exact (he (c, i)).symm
  · rw [add_zero]; rfl
  · rw [add_zero]
    show (![false, D'.isPositive (e c), true, !D'.isPositive (e c)] : Fin 4 → Bool) i =
      (![false, D.isPositive c, true, !D.isPositive c] : Fin 4 → Bool) i
    rw [hp c]

end Canon.LinkDiagram

namespace Canon.LinkDiagram

open _root_.Diagram.PD

/-- Reading a planar diagram as a code with directions and translating that code back gives the
diagram, up to renumbering. -/
theorem isIso_toLinkDiagram_ofUnoriented (D : LinkDiagram) (h : D.IsPlanar) :
    ((ofUnoriented D.toUnorientedDiagram h).toLinkDiagram (ofLinkOrientation D h)).IsIso D := by
  refine ⟨rfl, Equiv.refl _, fun c => ?_, fun x => ?_⟩
  · show D.isPositive c = ((false == D.isPositive c) != true)
    cases D.isPositive c <;> rfl
  · have hx : ∀ y : Fin D.numCrossings × Fin 4,
        (ofUnoriented D.toUnorientedDiagram h).slotDart (ofLinkOrientation D h) y = y := fun y =>
      Prod.ext rfl (zero_add ((ZMod.finEquiv 4) y.2))
    have he := slotDart_toLinkDiagram_edge (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) x
    exact ((hx _).symm.trans he).trans (congrArg D.edge (hx x))

end Canon.LinkDiagram

namespace Diagram.PD

variable (P : PD) (o : P.Orientation)

/-- The translation of an oriented code is planar. -/
theorem toLinkDiagram_isPlanar : (P.toLinkDiagram o).IsPlanar := by
  refine (P.toLinkDiagram o).isPlanar_iff_isPlanarPairing.2
    ⟨(P.toLinkDiagram o).dartEdge_dartEdge, ?_⟩
  refine planar_of_conj P.edge_edge (P.toLinkDiagram o).dartEdge_dartEdge (P.slotDart o).symm
    (Equiv.refl _) (fun _ => rfl) (fun d => (P.slotDart o).injective ?_) (fun d => ?_)
    ((isPlanarPairing_iff P.edge_edge).1 P.planar.out)
  · refine ((P.slotDart o).apply_symm_apply _).trans ?_
    obtain ⟨⟨c, s⟩, rfl⟩ := (P.slotDart o).surjective d
    refine Eq.trans ?_ (congrArg (fun y : Fin P.numCrossings × Fin 4 =>
      P.slotDart o (y.1, y.2 + 1)) ((P.slotDart o).symm_apply_apply (c, s))).symm
    exact Prod.ext rfl
      ((add_assoc _ _ _).trans
        (congrArg (P.underInPos o c + ·) (map_add (ZMod.finEquiv 4) s 1).symm))
  · exact (P.slotDart o).injective (((P.slotDart_toLinkDiagram_edge o _).trans
      (congrArg P.edge ((P.slotDart o).apply_symm_apply d))).trans
        ((P.slotDart o).apply_symm_apply _).symm)

/-- Translating an oriented code and reading the diagram back gives the code with its
directions, up to relabelling. -/
theorem isoCarrying_ofUnoriented_toLinkDiagram :
    (ofUnoriented (P.toLinkDiagram o).toUnorientedDiagram (P.toLinkDiagram_isPlanar o)).IsoCarrying
      P (ofLinkOrientation (P.toLinkDiagram o) (P.toLinkDiagram_isPlanar o)).out o.out := by
  have hs : ∀ (c : P.Crossing) (s : ZMod 4),
      P.slotDart o (c, s) = (c, s + P.underInPos o c) := fun c s =>
    Prod.ext rfl (add_comm _ _)
  refine ⟨rfl, Equiv.refl _, P.underInPos o, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · exact ((congrArg P.edge (hs c i)).symm.trans
      (P.slotDart_toLinkDiagram_edge o (c, i)).symm).trans (hs _ _)
  · refine (congrArg P.isOver (hs c i)).symm.trans ((P.isOver_slotDart o (c, i)).trans ?_)
    have key : ∀ i : Fin 4, decide (i = 1 ∨ i = 3) = (decide (i = 1 ∨ i = 3) == true) := by decide
    exact key i
  · exact (congrArg o.out (hs c i)).symm.trans (P.out_slotDart o (c, i))

/-- The Seifert circles of a translated code are as many as those of the code. -/
theorem numSeifertCircles_toLinkDiagram :
    (P.toLinkDiagram o).numSeifertCircles = P.numCircles (P.seifertResolution o) := by
  obtain ⟨e, r, h, ho⟩ := (P.isoCarrying_ofUnoriented_toLinkDiagram o).exists_isIsoVia
  rw [← numCircles_seifertResolution_ofLinkOrientation _ (P.toLinkDiagram_isPlanar o),
    ← h.numCircles_eq]
  congr 1
  funext c
  show decide _ = decide _
  rw [← h.sign_mapOrientation, sign_congr ho]

end Diagram.PD
