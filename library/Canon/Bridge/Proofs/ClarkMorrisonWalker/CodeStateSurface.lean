/-
The surfaces between states of oriented codes and of their codes with fixed slots.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeSmoothing
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Surface
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Operations
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSurface

/-!
# Surfaces between states of the two kinds of codes

A surface with given seams and joins between states of oriented codes is, read between the states
of the codes with fixed slots, the surface with the same seams and the same joins.

## Main definitions and results

* `Diagram.PD.codeMate`, `Diagram.PD.codeJoin`: seams and joins read on codes with fixed slots;
* `Diagram.PD.isSeamPairing_codeMate`;
* `Diagram.PD.toOther_stateSurface_isHomeomorphic`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Diagram.PD

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

open ClarkMorrisonWalker Function Sum
open Canon.LinkHomology (MarkedPoint)

local instance {S T : ClarkMorrisonWalker.DisorientedSmoothing}
    (Y : ClarkMorrisonWalker.DisorientedSurface S T) : Fintype Y.Region := Fintype.ofFinite _

local instance {S T : ClarkMorrisonWalker.DisorientedSmoothing}
    (Y : ClarkMorrisonWalker.DisorientedSurface S T) : Fintype Y.Seam := Fintype.ofFinite _

variable (P : PD) (o : P.Orientation) {s : P.State} {B : Finset P.Crossing}

/-- A cell of the code with fixed slots is a piece, or the side of a sink at which one ends. -/
theorem cellLiesOn_cases (hB : ∀ c, c ∈ B ↔ s c = true)
    (p : MarkedPoint (P.toLinkDiagram o).toUnorientedDiagram)
    {w : (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B).Circle ⊕
      Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B × Bool}
    (h : Canon.ClarkMorrisonWalker.LiesOn (P.toLinkDiagram o) B p w) :
    (∃ a, w = P.codeCell o hB a ∧ P.LiesOnPiece o s (P.codeDartPoint o p) a) ∨
      ∃ x, w = inr (P.codeMark o hB ((P.stateInterval o s x).1, true),
          (P.stateInterval o s x).2) ∧
        P.LiesOnPiece o s (P.codeDartPoint o p) (inr x) := by
  rcases w with C | ⟨m, b⟩
  · obtain ⟨C, rfl⟩ := (P.codeCircle o hB).surjective C
    exact .inl ⟨inl C, rfl, (P.cellLiesOn_iff o hB p (inl C)).1 h⟩
  obtain ⟨⟨c, t⟩, rfl⟩ := (P.codeMark o hB).surjective m
  cases t
  · exact .inl ⟨inr (c, b), rfl, (P.cellLiesOn_iff o hB p (inr (c, b))).1 h⟩
  obtain ⟨x, hx⟩ := (P.stateInterval o s).surjective (c, b)
  refine .inr ⟨x, by rw [hx], (P.cellLiesOn_iff o hB p (inr x)).1 ?_⟩
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨y, ?_, rfl⟩
  rw [P.mem_closureUnder_markStop_iff o hB, P.slotDart_markSlot o hB] at hy ⊢
  have e : P.farSide o s ((x.1, false), x.2) = ((c, true), b) :=
    Prod.ext (Prod.ext (Prod.ext_iff.1 hx).1 (P.isSink_farSide o s _)) (Prod.ext_iff.1 hx).2
  refine .trans _ _ _ ?_ hy
  rw [← e, farSide, markDart_markSide]
  exact P.eqvGen_intervalEnd o _

variable {P o} {P' : PD} {o' : P'.Orientation} {s' : P'.State} {B' : Finset P'.Crossing}

/-- A map of the marks of two states, on the codes with fixed slots. -/
def codeMate (hB : ∀ c, c ∈ B ↔ s c = true) (hB' : ∀ c, c ∈ B' ↔ s' c = true)
    (mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s')
    (m : Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B ⊕
      Canon.ClarkMorrisonWalker.StateMark (P'.toLinkDiagram o') B') :
    Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B ⊕
      Canon.ClarkMorrisonWalker.StateMark (P'.toLinkDiagram o') B' :=
  Sum.map (P.codeMark o hB) (P'.codeMark o' hB')
    (mate (Sum.map (P.codeMark o hB).symm (P'.codeMark o' hB').symm m))

/-- Joins of the points of two diagrams, on the codes with fixed slots. -/
def codeJoin (join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
      (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop)
    (p q : Canon.ClarkMorrisonWalker.EndPoint (P.toLinkDiagram o) (P'.toLinkDiagram o')) : Prop :=
  join (Sum.map (P.codeDartPoint o) (P'.codeDartPoint o') p)
    (Sum.map (P.codeDartPoint o) (P'.codeDartPoint o') q)

variable (hB : ∀ c, c ∈ B ↔ s c = true) (hB' : ∀ c, c ∈ B' ↔ s' c = true)

/-- The marks of both ends, on the codes with fixed slots. -/
def codeEndMark : EndMark (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s') ≃
    Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B ⊕
      Canon.ClarkMorrisonWalker.StateMark (P'.toLinkDiagram o') B' :=
  (P.codeRelabelling o hB).mark.sumCongr (P'.codeRelabelling o' hB').mark

theorem isEntry_codeEndMark
    (m : EndMark (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) :
    Canon.ClarkMorrisonWalker.isEntry
      (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
      (Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')
      (codeEndMark hB hB' m) = m.isEntry := by
  rcases m with (m | m) | (m | m) <;> rfl

theorem codeMate_codeEndMark
    (mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s')
    (m : EndMark (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) :
    codeMate hB hB' mate (codeEndMark hB hB' m) = codeEndMark hB hB' (stateMate mate m) := by
  have e : Sum.map (P.codeMark o hB).symm (P'.codeMark o' hB').symm (codeEndMark hB hB' m) =
      Sum.map (P.markEquiv o s).symm (P'.markEquiv o' s').symm m := by
    rcases m with m | m
    · exact congrArg Sum.inl ((P.codeMark o hB).symm_apply_apply _)
    · exact congrArg Sum.inr ((P'.codeMark o' hB').symm_apply_apply _)
  unfold codeMate stateMate
  rw [e]
  generalize mate _ = u
  rcases u with u | u
  · exact congrArg (fun z => inl (P.codeMark o hB z)) ((P.markEquiv o s).symm_apply_apply u).symm
  · exact congrArg (fun z => inr (P'.codeMark o' hB' z))
      ((P'.markEquiv o' s').symm_apply_apply u).symm

variable {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}

/-- Seams of one form are seams of the other. -/
theorem isSeamPairing_codeMate (h : IsSeamPairing (stateMate mate)) :
    Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')
      (codeMate hB hB' mate) := by
  constructor
  · intro m
    obtain ⟨m, rfl⟩ := (codeEndMark hB hB').surjective m
    rw [codeMate_codeEndMark, codeMate_codeEndMark, h.1 m]
  · intro m
    obtain ⟨m, rfl⟩ := (codeEndMark hB hB').surjective m
    rw [codeMate_codeEndMark, isEntry_codeEndMark, isEntry_codeEndMark, h.2]

/-- The seams, on the codes with fixed slots. -/
def codeSeam :
    PairingSeam (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s') ≃
      Canon.ClarkMorrisonWalker.PairingSeam
        (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
        (Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B') :=
  (codeEndMark hB hB').subtypeEquiv fun m => (by rw [isEntry_codeEndMark])

theorem codeSeam_seamOf (h : IsSeamPairing (stateMate mate))
    (m : EndMark (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) :
    codeSeam hB hB' (h.seamOf m) =
      (isSeamPairing_codeMate hB hB' h).seamOf (codeEndMark hB hB' m) := by
  refine ((Canon.ClarkMorrisonWalker.IsSeamPairing.seamOf_eq_iff _ _ _).2 ?_).symm
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e
  · exact .inl (congrArg _ e)
  · exact .inr ((congrArg _ e).trans (codeMate_codeEndMark hB hB' mate _).symm)

/-- The pieces of the boundary of the regions, on the codes with fixed slots. -/
def codeAtom :
    BoundaryPiece (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')
        (PairingSeam (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) ≃
      Canon.ClarkMorrisonWalker.SurfaceAtom
        (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
        (Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')
        (Canon.ClarkMorrisonWalker.PairingSeam
          (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
          (Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')) :=
  (P.codeCircle o hB).sumCongr
    ((P'.codeCircle o' hB').sumCongr ((codeSeam hB hB').prodCongr (Equiv.refl Bool)))

theorem codeAtom_sidePiece (h : IsSeamPairing (stateMate mate))
    (m : EndMark (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) (b : Bool) :
    codeAtom hB hB' (sidePiece h.seamOf m b) =
      Canon.ClarkMorrisonWalker.sideAtom (isSeamPairing_codeMate hB hB' h).seamOf
        (codeEndMark hB hB' m, b) :=
  congrArg (fun z => inr (inr (z, b))) (codeSeam_seamOf hB hB' h m)

theorem intervalStep_codeAtom_iff (h : IsSeamPairing (stateMate mate)) (p q) :
    Canon.ClarkMorrisonWalker.IntervalStep (isSeamPairing_codeMate hB hB' h).seamOf
        (codeAtom hB hB' p) (codeAtom hB hB' q) ↔
      Canon.ClarkMorrisonWalker.IntervalStep (S := (P.disorientedSmoothing o s).toOther)
        (T := (P'.disorientedSmoothing o' s').toOther) h.seamOf p q := by
  have hi : ∀ (m : EndMark (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) (b),
      Canon.ClarkMorrisonWalker.boundaryInterval
          (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
          (Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')
          (codeEndMark hB hB' m, b) =
        Prod.map (codeEndMark hB hB') id (Canon.ClarkMorrisonWalker.boundaryInterval
          (P.disorientedSmoothing o s).toOther (P'.disorientedSmoothing o' s').toOther (m, b)) := by
    rintro (m | m) b
    · exact congrArg (fun x => (inl x.1, x.2)) ((P.codeRelabelling o hB).interval_mark (m, b))
    · exact congrArg (fun x => (inr x.1, x.2)) ((P'.codeRelabelling o' hB').interval_mark (m, b))
  constructor
  · rintro ⟨⟨m, b⟩, hp, hq⟩
    obtain ⟨m, rfl⟩ := (codeEndMark hB hB').surjective m
    rw [hi] at hq
    exact ⟨(m, b), (codeAtom hB hB').injective ((codeAtom_sidePiece hB hB' h _ _).trans hp),
      (codeAtom hB hB').injective ((codeAtom_sidePiece hB hB' h _ _).trans hq)⟩
  · rintro ⟨⟨m, b⟩, rfl, rfl⟩
    exact ⟨(codeEndMark hB hB' m, b), (codeAtom_sidePiece hB hB' h _ _).symm,
      by rw [hi]; exact (codeAtom_sidePiece hB hB' h _ _).symm⟩

/-- Boundary curves correspond. -/
theorem eqvGen_intervalStep_codeAtom_iff (h : IsSeamPairing (stateMate mate)) (p q) :
    Relation.EqvGen (Canon.ClarkMorrisonWalker.IntervalStep
        (isSeamPairing_codeMate hB hB' h).seamOf) (codeAtom hB hB' p) (codeAtom hB hB' q) ↔
      Relation.EqvGen (Canon.ClarkMorrisonWalker.IntervalStep
        (S := (P.disorientedSmoothing o s).toOther)
        (T := (P'.disorientedSmoothing o' s').toOther) h.seamOf) p q := by
  constructor
  · suffices H : ∀ u v, Relation.EqvGen (Canon.ClarkMorrisonWalker.IntervalStep
        (isSeamPairing_codeMate hB hB' h).seamOf) u v →
        Relation.EqvGen (Canon.ClarkMorrisonWalker.IntervalStep
          (S := (P.disorientedSmoothing o s).toOther)
          (T := (P'.disorientedSmoothing o' s').toOther) h.seamOf)
          ((codeAtom hB hB').symm u) ((codeAtom hB hB').symm v) by
      intro hpq
      simpa only [Equiv.symm_apply_apply] using H _ _ hpq
    intro u v huv
    induction huv with
    | rel u v huv =>
      refine .rel _ _ ((intervalStep_codeAtom_iff hB hB' h _ _).1 ?_)
      simpa only [Equiv.apply_symm_apply] using huv
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro hpq
    induction hpq with
    | rel u v huv => exact .rel _ _ ((intervalStep_codeAtom_iff hB hB' h _ _).2 huv)
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

variable (join : (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) →
      (P.Dart ⊕ Fin P.loops) ⊕ (P'.Dart ⊕ Fin P'.loops) → Prop)

/-- The atom of a piece of an end is that of its cell. -/
theorem codeAtom_endPiece (h : IsSeamPairing (stateMate mate))
    (a : Piece (P.disorientedSmoothing o s) ⊕ Piece (P'.disorientedSmoothing o' s')) :
    codeAtom hB hB' (endPiece h.seamOf a) =
      Canon.ClarkMorrisonWalker.endAtom
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' (isSeamPairing_codeMate hB hB' h).seamOf
        (Sum.map (P.codeCell o hB) (P'.codeCell o' hB') a) := by
  rcases a with (a | a) | (a | a)
  · rfl
  · exact codeAtom_sidePiece hB hB' h _ _
  · rfl
  · exact codeAtom_sidePiece hB hB' h _ _

/-- An atom of a cell through a point is that of a piece through it, up to an interval. -/
theorem exists_piece_of_endLiesOn (h : IsSeamPairing (stateMate mate))
    {p : Canon.ClarkMorrisonWalker.EndPoint (P.toLinkDiagram o) (P'.toLinkDiagram o')} {a}
    (ha : Canon.ClarkMorrisonWalker.EndLiesOn
      (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
      B B' p a) :
    ∃ a', LiftRel (P.LiesOnPiece o s) (P'.LiesOnPiece o' s')
        (Sum.map (P.codeDartPoint o) (P'.codeDartPoint o') p) a' ∧
      ∀ R : BoundaryPiece (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')
          (PairingSeam (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) →
          BoundaryPiece (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')
          (PairingSeam (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')) → Prop,
        (∀ u v, IntervalStep h.seamOf u v → R u v) →
        Relation.EqvGen R ((codeAtom hB hB').symm
          (Canon.ClarkMorrisonWalker.endAtom
            (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
            B B' (isSeamPairing_codeMate hB hB' h).seamOf a))
          (endPiece h.seamOf a') := by
  rcases p with p | p <;> rcases a with a | a
  · rcases P.cellLiesOn_cases o hB p ha with ⟨w, rfl, hw⟩ | ⟨x, rfl, hx⟩
    · refine ⟨inl w, .inl hw, fun R _ => ?_⟩
      rw [show Canon.ClarkMorrisonWalker.endAtom
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' (isSeamPairing_codeMate hB hB' h).seamOf
        (inl (P.codeCell o hB w)) = _ from (codeAtom_endPiece hB hB' h (inl w)).symm,
        Equiv.symm_apply_apply]
      exact .refl _
    · refine ⟨inl (inr x), .inl hx, fun R hR =>
        .symm _ _ (.rel _ _ (hR _ _ (.inl ⟨x, rfl, ?_⟩)))⟩
      exact (codeAtom hB hB').symm_apply_eq.2 (codeAtom_sidePiece hB hB' h
        (inl (inr (P.stateInterval o s x).1)) (P.stateInterval o s x).2).symm
  · exact ha.elim
  · exact ha.elim
  · rcases P'.cellLiesOn_cases o' hB' p ha with ⟨w, rfl, hw⟩ | ⟨x, rfl, hx⟩
    · refine ⟨inr w, .inr hw, fun R _ => ?_⟩
      rw [show Canon.ClarkMorrisonWalker.endAtom
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' (isSeamPairing_codeMate hB hB' h).seamOf
        (inr (P'.codeCell o' hB' w)) = _ from (codeAtom_endPiece hB hB' h (inr w)).symm,
        Equiv.symm_apply_apply]
      exact .refl _
    · refine ⟨inr (inr x), .inr hx, fun R hR =>
        .symm _ _ (.rel _ _ (hR _ _ (.inr ⟨x, rfl, ?_⟩)))⟩
      exact (codeAtom hB hB').symm_apply_eq.2 (codeAtom_sidePiece hB hB' h
        (inr (inr (P'.stateInterval o' s' x).1)) (P'.stateInterval o' s' x).2).symm

/-- The steps that generate the regions in the other form. -/
abbrev codeStep (h : IsSeamPairing (stateMate mate)) :=
  fun u v => Canon.ClarkMorrisonWalker.IntervalStep
      (isSeamPairing_codeMate hB hB' h).seamOf u v ∨
    ∃ p q a b, codeJoin (o := o) (o' := o') join p q ∧
      Canon.ClarkMorrisonWalker.EndLiesOn
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' p a ∧
      Canon.ClarkMorrisonWalker.EndLiesOn
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' q b ∧
      Canon.ClarkMorrisonWalker.endAtom
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' (isSeamPairing_codeMate hB hB' h).seamOf a = u ∧
      Canon.ClarkMorrisonWalker.endAtom
        (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        B B' (isSeamPairing_codeMate hB hB' h).seamOf b = v

/-- The regions correspond. -/
theorem eqvGen_codeStep_iff (h : IsSeamPairing (stateMate mate)) (p q) :
    Relation.EqvGen (codeStep hB hB' join h) (codeAtom hB hB' p) (codeAtom hB hB' q) ↔
      (stateSurface h join).regionOf p = (stateSurface h join).regionOf q := by
  refine Iff.trans ?_ Quot.eq.symm
  constructor
  · suffices H : ∀ u v, Relation.EqvGen (codeStep hB hB' join h) u v →
        Relation.EqvGen (JoinStep h.seamOf fun a b => ∃ p q, join p q ∧
          LiftRel (P.LiesOnPiece o s) (P'.LiesOnPiece o' s') p a ∧
          LiftRel (P.LiesOnPiece o s) (P'.LiesOnPiece o' s') q b)
          ((codeAtom hB hB').symm u) ((codeAtom hB hB').symm v) by
      intro hpq
      simpa only [Equiv.symm_apply_apply] using H _ _ hpq
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with huv | ⟨x, y, a, b, hxy, ha, hb, rfl, rfl⟩
      · have := (intervalStep_codeAtom_iff hB hB' h ((codeAtom hB hB').symm u)
          ((codeAtom hB hB').symm v)).1 (by simpa only [Equiv.apply_symm_apply] using huv)
        rcases intervalStep_or_of_other this with e | e
        exacts [.rel _ _ (.inl e), .symm _ _ (.rel _ _ (.inl e))]
      · obtain ⟨a', ha', hla⟩ := exists_piece_of_endLiesOn hB hB' h ha
        obtain ⟨b', hb', hlb⟩ := exists_piece_of_endLiesOn hB hB' h hb
        exact .trans _ _ _ (hla _ fun _ _ => .inl) (.trans _ _ _
          (.rel _ _ (.inr ⟨a', b', ⟨_, _, hxy, ha', hb'⟩, rfl, rfl⟩))
          (.symm _ _ (hlb _ fun _ _ => .inl)))
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro hpq
    induction hpq with
    | rel u v huv =>
      rcases huv with huv | ⟨a, b, ⟨x, y, hxy, ha, hb⟩, rfl, rfl⟩
      · exact .rel _ _ (.inl ((intervalStep_codeAtom_iff hB hB' h _ _).2 huv.toOther))
      · refine .rel _ _ (.inr ⟨Sum.map (P.codeDartPoint o).symm (P'.codeDartPoint o').symm x,
          Sum.map (P.codeDartPoint o).symm (P'.codeDartPoint o').symm y, _, _, ?_, ?_, ?_,
          (codeAtom_endPiece hB hB' h a).symm, (codeAtom_endPiece hB hB' h b).symm⟩)
        · unfold codeJoin
          simpa [Sum.map_map] using hxy
        · cases ha with
          | inl hl => exact (P.cellLiesOn_iff o hB _ _).2 (by simpa using hl)
          | inr hl => exact (P'.cellLiesOn_iff o' hB' _ _).2 (by simpa using hl)
        · cases hb with
          | inl hl => exact (P.cellLiesOn_iff o hB _ _).2 (by simpa using hl)
          | inr hl => exact (P'.cellLiesOn_iff o' hB' _ _).2 (by simpa using hl)
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The boundary curves through some pieces correspond. -/
theorem card_image_boundaryCurve_codeAtom (h : IsSeamPairing (stateMate mate))
    (F : Finset (Canon.ClarkMorrisonWalker.SurfaceAtom (P.disorientedSmoothing o s).toOther
      (P'.disorientedSmoothing o' s').toOther
      (PairingSeam (P.disorientedSmoothing o s) (P'.disorientedSmoothing o' s')))) :
    ((F.image (codeAtom hB hB')).image (Canon.ClarkMorrisonWalker.boundaryCurve
        (isSeamPairing_codeMate hB hB' h).seamOf)).card =
      (F.image (Canon.ClarkMorrisonWalker.boundaryCurve (S := (P.disorientedSmoothing o s).toOther)
        (T := (P'.disorientedSmoothing o' s').toOther) h.seamOf)).card := by
  have hb : ∀ p, Canon.ClarkMorrisonWalker.boundaryCurve
        (isSeamPairing_codeMate hB hB' h).seamOf (codeAtom hB hB' p) =
      (Canon.ClarkMorrisonWalker.boundaryCurve (S := (P.disorientedSmoothing o s).toOther)
        (T := (P'.disorientedSmoothing o' s').toOther) h.seamOf p).image (codeAtom hB hB') := by
    intro p
    ext u
    obtain ⟨q, rfl⟩ := (codeAtom hB hB').surjective u
    refine Finset.mem_filter.trans ?_
    refine Iff.trans ?_ (codeAtom hB hB').injective.mem_finset_image.symm
    refine Iff.trans ?_ Finset.mem_filter.symm
    exact and_congr ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
      (eqvGen_intervalStep_codeAtom_iff hB hB' h p q)
  symm
  refine Finset.card_nbij (fun C => C.image (codeAtom hB hB')) (fun C hC => ?_)
    (fun _ _ _ _ e => Finset.image_injective (codeAtom hB hB').injective e) fun C hC => ?_
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨_, Finset.mem_image_of_mem _ hp, hb p⟩)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp), (hb p).symm⟩

/-- **The surface with given seams and joins is the same in both forms.** -/
theorem toOther_stateSurface_isHomeomorphic (h : IsSeamPairing (stateMate mate)) :
    ((stateSurface h join).toOther.relabel (P.codeRelabelling o hB)
        (P'.codeRelabelling o' hB')).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface (isSeamPairing_codeMate hB hB' h)
        (codeJoin join)) := by
  set Y := stateSurface h join
  set h' := isSeamPairing_codeMate hB hB' h
  refine ⟨codeSeam hB hB', fun m => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := (codeEndMark hB hB').surjective m
    refine Eq.trans (congrArg _ (congrArg h.seamOf ?_)) (codeSeam_seamOf hB hB' h m)
    rcases m with m | m
    · exact congrArg Sum.inl ((P.codeRelabelling o hB).mark.symm_apply_apply m)
    · exact congrArg Sum.inr ((P'.codeRelabelling o' hB').mark.symm_apply_apply m)
  -- the classes of atoms of the regions
  let cls : Y.Region → Finset _ := fun r => (Y.otherRegion r).boundary.image (codeAtom hB hB')
  let link : _ → _ → Prop := fun u v => ∃ p q a b, codeJoin (o := o) (o' := o') join p q ∧
    Canon.ClarkMorrisonWalker.EndLiesOn (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
      B B' p a ∧
    Canon.ClarkMorrisonWalker.EndLiesOn (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
      B B' q b ∧
    Canon.ClarkMorrisonWalker.endAtom (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
      B B' h'.seamOf a = u ∧
    Canon.ClarkMorrisonWalker.endAtom (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
      B B' h'.seamOf b = v
  have hmemcls : ∀ p r, codeAtom hB hB' p ∈ cls r ↔ Y.regionOf p = r := fun p r =>
    (codeAtom hB hB').injective.mem_finset_image.trans Y.mem_otherRegion
  have hcls : ∀ p, Canon.ClarkMorrisonWalker.DisorientedSurface.linkPiece h'.seamOf link
      (codeAtom hB hB' p) = cls (Y.regionOf p) := fun p => by
    ext u
    obtain ⟨q, rfl⟩ := (codeAtom hB hB').surjective u
    refine Finset.mem_filter.trans ?_
    rw [hmemcls]
    exact ⟨fun hq => ((eqvGen_codeStep_iff hB hB' join h p q).1 hq.2).symm,
      fun hq => ⟨Finset.mem_univ _, (eqvGen_codeStep_iff hB hB' join h p q).2 hq.symm⟩⟩
  have hinj : Function.Injective cls := fun r r' e => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep r
    have hp : codeAtom hB hB' p ∈ cls (Y.regionOf p) := (hmemcls p _).2 rfl
    exact (hmemcls p r').1 (e ▸ hp)
  have himg : Finset.univ.image
      (Canon.ClarkMorrisonWalker.DisorientedSurface.linkPiece h'.seamOf link) =
      Finset.univ.image cls := by
    ext Q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨p, rfl⟩ := (codeAtom hB hB').surjective u
      exact ⟨_, (hcls p).symm⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨p, rfl⟩ := Quot.exists_rep r
      exact ⟨_, hcls p⟩
  show ((Finset.univ.val.map Y.otherRegion).map _).map _ =
    (Finset.univ.image _).val.map _
  rw [himg, Finset.image_val_of_injOn hinj.injOn, Multiset.map_map, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ => ?_
  have hmem : ∀ q, Canon.ClarkMorrisonWalker.DisorientedSurface.linkPiece h'.seamOf link
      (codeAtom hB hB' q) = cls r ↔ Y.regionOf q = r := fun q => by
    rw [hcls, hinj.eq_iff]
  have hbd : (Finset.univ.filter fun a =>
      Canon.ClarkMorrisonWalker.DisorientedSurface.linkPiece h'.seamOf link a = cls r) = cls r := by
    ext u
    obtain ⟨q, rfl⟩ := (codeAtom hB hB').surjective u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, hmemcls]
  have hatom : (Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams (codeSeam hB hB') ∘
      Sum.map (P.codeRelabelling o hB).circle
        (Sum.map (P'.codeRelabelling o' hB').circle id)) = codeAtom hB hB' := by
    funext u
    rcases u with u | u | ⟨u, b⟩ <;> rfl
  simp only [Function.comp_apply, Canon.BarNatan.ComponentData.map_map]
  refine Canon.BarNatan.ComponentData.ext ?_ ?_ rfl
  · rw [Canon.BarNatan.ComponentData.map_boundary, hbd]
    exact congrArg (fun f => (Y.otherRegion r).boundary.image f) hatom
  · rw [Canon.BarNatan.ComponentData.map_degree, hbd]
    show 4 * Y.euler r - ((Y.markSides r).card : ℤ) = _
    have hcurves : ((cls r).image (Canon.ClarkMorrisonWalker.boundaryCurve h'.seamOf)).card =
        Nat.card (Y.BoundaryCurve r) :=
      (card_image_boundaryCurve_codeAtom hB hB' h (Y.otherRegion r).boundary).trans (by
        convert Y.card_image_boundaryCurve r using 5 <;> first | rfl | exact Subsingleton.elim _ _)
    have hsides : (Y.markSides r).card = (Finset.univ.filter fun x =>
        Canon.ClarkMorrisonWalker.DisorientedSurface.linkPiece h'.seamOf link
          (Canon.ClarkMorrisonWalker.sideAtom h'.seamOf x) = cls r).card := by
      refine Finset.card_equiv ((codeEndMark hB hB').prodCongr (Equiv.refl Bool)) fun x => ?_
      simp only [DisorientedSurface.markSides, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨m, b⟩ := x
      show Y.regionOf (sidePiece Y.seamOf m b) = r ↔
        Canon.ClarkMorrisonWalker.DisorientedSurface.linkPiece h'.seamOf link
          (Canon.ClarkMorrisonWalker.sideAtom h'.seamOf (codeEndMark hB hB' m, b)) = cls r
      rw [← codeAtom_sidePiece hB hB' h m b, hmem]
      rfl
    show 4 * (2 - (Nat.card (Y.BoundaryCurve r) : ℤ)) - ((Y.markSides r).card : ℤ) = _
    rw [← hcurves, hsides]
    dsimp only
    congr!

end Diagram.PD
