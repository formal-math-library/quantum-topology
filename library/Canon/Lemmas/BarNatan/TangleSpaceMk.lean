/-
Points of the spaces of tangle diagrams and of tangles drawn by the results of placing diagrams
into the holes of a planar arc diagram.
-/
import Canon.BarNatan.TangleSpace
import Canon.Lemmas.BarNatan.ActOriented
import Canon.Lemmas.BarNatan.QuotUpdate
import Canon.Lemmas.BarNatan.TangleActRegions
import Canon.Lemmas.BarNatan.TangleMove
import Canon.Lemmas.BarNatan.TangleRecord

/-!
# Points of the tangle spaces drawn by diagrams placed into holes

A point of a space `BarNatan.TangleSpace moves l` is drawn by diagrams.  This file proves that
the point drawn by a result of placing diagrams into the holes of a planar arc diagram depends
only on the points that the pieces draw.

## Main results

* `BarNatan.TangleSpace.mk_false_eq_mk_iff`, `BarNatan.TangleSpace.mkOriented_false_eq_iff`: two
  records draw the same point of a space of diagrams exactly if they are records of one diagram.
* `BarNatan.TangleSpace.mkOriented_true_eq_iff`: the space of oriented tangles has the points of
  `BarNatan.OrientedTangle`.
* `BarNatan.TangleSpace.mkOriented_eq_of_isActOriented`: the point drawn by a result of placing
  oriented tangle diagrams into the holes of an oriented planar arc diagram depends only on the
  points drawn by the pieces, in the spaces of diagrams and in the spaces of tangles.
* `BarNatan.TangleSpace.mk_eq_of_isPlacement`: the same for diagrams without directions.
* `BarNatan.TangleSpace.numClosed_eq_of_mk_eq`: diagrams of one tangle have the same number of
  closed strands.
-/

namespace BarNatan

namespace TangleSpace

variable {moves : Bool} {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- Two records of one tangle diagram draw the same point. -/
theorem mk_eq_mk_of_iso {T T' : TangleDiagram k} (h : T.Iso T') : mk moves T = mk moves T' :=
  Quot.sound (Or.inl h)

/-- Two records of one oriented tangle diagram draw the same point. -/
theorem mkOriented_eq_of_iso {T T' : OrientedTangleDiagram s} (h : T.Iso T') :
    mkOriented moves T = mkOriented moves T' :=
  Quot.sound (Or.inl h)

/-- Every point of a space of `k` ends is drawn by a tangle diagram. -/
theorem exists_mk_eq (x : TangleSpace moves (Sum.inl k)) : ∃ T, mk moves T = x :=
  Quot.exists_rep x

/-- Every point of a space with directed ends is drawn by an oriented tangle diagram. -/
theorem exists_mkOriented_eq (x : TangleSpace moves (Sum.inr s)) : ∃ T, mkOriented moves T = x :=
  Quot.exists_rep x

/-- Two records draw the same point of the space of tangle diagrams exactly if they are records
of one diagram. -/
theorem mk_false_eq_mk_iff {T T' : TangleDiagram k} : mk false T = mk false T' ↔ T.Iso T' := by
  refine ⟨fun h => ?_, mk_eq_mk_of_iso⟩
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel _ _ hr => exact hr.resolve_right fun hm => Bool.false_ne_true hm.1
  | refl _ => exact TangleDiagram.Iso.refl _
  | symm _ _ _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans _ _ _ _ _ ih ih' =>
    exact (ih (Quot.eqvGen_sound ‹_›)).trans (ih' (Quot.eqvGen_sound ‹_›))

/-- Two records draw the same point of the space of oriented tangle diagrams exactly if they are
records of one diagram. -/
theorem mkOriented_false_eq_iff {T T' : OrientedTangleDiagram s} :
    mkOriented false T = mkOriented false T' ↔ T.Iso T' := by
  refine ⟨fun h => ?_, mkOriented_eq_of_iso⟩
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel _ _ hr => exact hr.resolve_right fun hm => Bool.false_ne_true hm.1
  | refl _ => exact OrientedTangleDiagram.Iso.refl _
  | symm _ _ _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans _ _ _ _ _ ih ih' =>
    exact (ih (Quot.eqvGen_sound ‹_›)).trans (ih' (Quot.eqvGen_sound ‹_›))

/-- Two oriented tangle diagrams draw the same point of the space of oriented tangles exactly if
they draw the same oriented tangle in the sense of `BarNatan.OrientedTangle`. -/
theorem mkOriented_true_eq_iff {T T' : OrientedTangleDiagram s} :
    mkOriented true T = mkOriented true T' ↔ OrientedTangle.mk T = OrientedTangle.mk T' := by
  constructor
  · intro h
    exact Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono fun _ _ hr => hr.imp id fun h => h.2)
  · intro h
    exact Quot.eqvGen_sound ((Quot.eqvGen_exact h).mono fun _ _ hr => hr.imp id fun h => ⟨rfl, h⟩)

/-- **The point drawn by the result of placing oriented tangle diagrams into the holes of an
oriented planar arc diagram depends only on the points drawn by the pieces**, in the spaces of
diagrams and in the spaces of tangles. -/
theorem mkOriented_eq_of_isActOriented {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)} {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U')
    (h : ∀ i, mkOriented moves (T i) = mkOriented moves (T' i)) :
    mkOriented moves U = mkOriented moves U' := by
  cases moves with
  | false =>
    exact mkOriented_eq_of_iso (hU.iso_congr hU' fun i => mkOriented_false_eq_iff.1 (h i))
  | true =>
    exact mkOriented_true_eq_iff.2
      (OrientedTangle.mk_eq_of_isActOriented hU hU' fun i => mkOriented_true_eq_iff.1 (h i))

/-- **The point drawn by the result of placing tangle diagrams into the holes of a planar arc
diagram depends only on the points drawn by the pieces**, in the spaces of diagrams and in the
spaces of tangles. -/
theorem mk_eq_of_isPlacement {D : PlanarArcCode (Fin d) ks k}
    {T T' : ∀ i, TangleDiagram (ks i)} {U U' : TangleDiagram k}
    (hU : D.IsPlacement T U) (hU' : D.IsPlacement T' U')
    (h : ∀ i, mk moves (T i) = mk moves (T' i)) :
    mk moves U = mk moves U' :=
  quot_mk_eq_of_update (A := D.IsPlacement)
    (r := fun i (T T' : TangleDiagram (ks i)) => T.Iso T' ∨ (moves = true ∧ T.RMove T'))
    (q := fun T T' : TangleDiagram k => T.Iso T' ∨ (moves = true ∧ T.RMove T'))
    D.exists_isPlacement (fun _ _ _ h h' => Or.inl (h.iso h'))
    (fun G i V V' U U' hr hU hU' => by
      rcases hr with hiso | ⟨hm, hmove⟩
      · refine Or.inl (hU.iso_congr hU' fun j => ?_)
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, Function.update_self]
          exact hiso
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
          exact TangleDiagram.Iso.refl _
      · refine Or.inr ⟨hm, TangleDiagram.RMove.act D _ _ i U U' hU hU' ?_ fun j hj => ?_⟩
        · rw [Function.update_self, Function.update_self]
          exact hmove
        · rw [Function.update_of_ne hj, Function.update_of_ne hj])
    hU hU' h

/-- A single Reidemeister move changes neither the ends that the strands join nor the number of
closed strands. -/
theorem _root_.BarNatan.TangleDiagram.RMove.strandPair_eq {T T' : TangleDiagram k}
    (h : T.RMove T') : T.strandPair = T'.strandPair ∧ T.numClosed = T'.numClosed := by
  induction h with
  | r1 b =>
    exact ⟨(TangleDiagram.ModelMove.r1 b).strandPair_eq,
      (TangleDiagram.ModelMove.r1 b).numClosed_eq⟩
  | r2 => exact ⟨TangleDiagram.ModelMove.r2.strandPair_eq, TangleDiagram.ModelMove.r2.numClosed_eq⟩
  | r3 h =>
    exact ⟨(TangleDiagram.ModelMove.r3 h).strandPair_eq,
      (TangleDiagram.ModelMove.r3 h).numClosed_eq⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | relabel _ hiso ih =>
    exact ⟨ih.1.trans (funext hiso.codeIso.strandPair_eq), ih.2.trans hiso.codeIso.numClosed_eq⟩
  | act D T T' i U U' hU hU' _ hj ih =>
    have h1 : ∀ j p, (T j).strandPair p = (T' j).strandPair p := fun j p => by
      by_cases hji : j = i
      · subst hji
        rw [ih.1]
      · rw [hj j hji]
    have h2 : ∀ j, (T j).numClosed = (T' j).numClosed := fun j => by
      by_cases hji : j = i
      · subst hji
        exact ih.2
      · rw [hj j hji]
    exact ⟨hU.strandPair_congr hU' h1, hU.numClosed_congr hU' h1 h2⟩

/-- Two diagrams that draw the same tangle, or the same point of the space of diagrams, have the
same number of closed strands. -/
theorem numClosed_eq_of_mk_eq {T T' : TangleDiagram k} (h : mk moves T = mk moves T') :
    T.numClosed = T'.numClosed := by
  have h' := Quot.eqvGen_exact h
  induction h' with
  | rel _ _ hr =>
    rcases hr with hiso | ⟨-, hmove⟩
    · exact hiso.codeIso.numClosed_eq
    · exact hmove.strandPair_eq.2
  | refl _ => rfl
  | symm _ _ _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
  | trans _ _ _ _ _ ih ih' =>
    exact (ih (Quot.eqvGen_sound ‹_›)).trans (ih' (Quot.eqvGen_sound ‹_›))

end TangleSpace

end BarNatan
