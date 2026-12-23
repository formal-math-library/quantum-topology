/-
The seams and the regions of the surfaces of the steps of a movie, between disoriented smoothings.
-/
import Canon.BarNatan.Movie
import Canon.BarNatan.MovieCode
import Canon.ClarkMorrisonWalker.StateSmoothing

/-!
# The surfaces of the steps of a movie

An elementary string interaction takes place in the hole `0` of a planar arc diagram `D` whose
other holes hold the rest of the diagram.  Between a disoriented smoothing of the diagram before
it and one of the diagram after it, its chain map has surfaces that are products outside the hole:
there the seams are vertical, and a strand after the interaction lies on the region of the same
strand before it.  In the hole the seams and any further joins are those of the interaction.

Such a surface is described by a pairing of the marks at its two ends, the seams, and by a
relation between points of the two diagrams, the joins: two joined points lie on one region.  A
point of a diagram is a dart or a closed curve without crossings.

## Main definitions

* `ClarkMorrisonWalker.actMate`, `ClarkMorrisonWalker.ActJoin`: the seams and the joins of an
  interaction inside a diagram.
* `ClarkMorrisonWalker.relabelMate`, `ClarkMorrisonWalker.RelabelJoin`: those of a relabelling.
-/

open BarNatan Sum

namespace ClarkMorrisonWalker

/-- A point of an oriented code: a dart, or a closed curve without crossings. -/
abbrev CodePoint (X : Σ P : Diagram.PD, P.Orientation) : Type := X.1.Dart ⊕ Fin X.1.loops

/-- The marks of the disoriented smoothing of an oriented tangle diagram without ends at a
state. -/
abbrev RecordMark (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) : Type :=
  X.toCode.1.StateMark X.toCode.2 a

/-- The state resolves the crossing of the diagram in the disoriented way. -/
def IsDisoriented (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool)
    (c : Fin X.numCrossings) : Prop :=
  X.toCode.1.IsDisorientedAt X.toCode.2 a c

instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) (c : Fin X.numCrossings) :
    Decidable (IsDisoriented X a c) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- The mark of the given kind at a crossing, `true` for a sink, if the state resolves the crossing
in the disoriented way. -/
def markAt (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool)
    (c : Fin X.numCrossings) (t : Bool) : Option (RecordMark X a) :=
  if h : IsDisoriented X a c then some (⟨c, h⟩, t) else none

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  (L L' : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The **crossings of a composite diagram**: a crossing of the diagram in the hole `0` or one of
a diagram in another hole, the numberings of the diagrams concatenated in the order of the holes.

See more: clark-morrison-walker-functoriality p.16
Convention: the hole `0` of the interaction comes first. -/
def holeCrossing : Fin (∑ j, (withActive L T j).numCrossings) ≃
    Fin L.numCrossings ⊕ Σ j, Fin (T j).numCrossings :=
  finSigmaFinEquiv.symm.trans
    { toFun := fun x => Fin.cases (motive := fun j => Fin (withActive L T j).numCrossings →
          Fin L.numCrossings ⊕ Σ j, Fin (T j).numCrossings)
        inl (fun j c => inr ⟨j, c⟩) x.1 x.2
      invFun := Sum.elim (fun c => ⟨0, c⟩) fun y => ⟨y.1.succ, y.2⟩
      left_inv := by
        rintro ⟨j, c⟩
        cases j using Fin.cases <;> rfl
      right_inv := by rintro (c | ⟨j, c⟩) <;> rfl }

/-- The state of the diagram in the hole `0` in a state of the composite diagram. -/
def holeState (a : Fin (∑ j, (withActive L T j).numCrossings) → Bool)
    (c : Fin L.numCrossings) : Bool :=
  a ((holeCrossing L T).symm (inl c))

/-- Two states of the composite diagrams agree outside the hole `0`. -/
def AgreesOutside (a : Fin (∑ j, (withActive L T j).numCrossings) → Bool)
    (a' : Fin (∑ j, (withActive L' T j).numCrossings) → Bool) : Prop :=
  ∀ y, a ((holeCrossing L T).symm (inr y)) = a' ((holeCrossing L' T).symm (inr y))

/-- A mark that may lie at a crossing in the hole `0`, before or after an interaction: a crossing
of either diagram there and `true` for a sink, `false` for a source. -/
abbrev HoleMark : Type := (Fin L.numCrossings × Bool) ⊕ (Fin L'.numCrossings × Bool)

/-- A point in the hole `0`, before or after an interaction: a dart or a closed curve without
crossings of either diagram there. -/
abbrev HolePoint : Type :=
  (Fin L.numCrossings × ZMod 4 ⊕ Fin L.arcs.loops) ⊕
    (Fin L'.numCrossings × ZMod 4 ⊕ Fin L'.arcs.loops)

section Act

variable {L L'}
variable {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A point of a composite diagram lies on the strand through a marked point of `D`: a strand here
ends at the crossings, and a closed one is a closed curve without crossings. -/
def IsAtMarkedPoint : CodePoint (D.composite (withActive L T) J ν hJ).toCode →
    ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0 → Prop
  | inl y, z => D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L T) false (inl z)
      (ArcDiagram.dartPoint (pieces L T) y)
  | inr n, z => ∃ δ, D.loopKind (withActive L T) ν n = inr δ ∧ Quotient.mk _ (inl z) = δ.1

/-- The point of a composite diagram that is a given dart of a diagram outside the hole `0`, a
given closed arc of `D`, or a given closed curve of a diagram outside the hole `0`. -/
def outsidePoint :
    (Σ j, Fin (T j).numCrossings × ZMod 4) ⊕
      (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ j, Fin (T j).arcs.loops) →
    CodePoint (D.composite (withActive L T) J ν hJ).toCode :=
  Sum.elim (fun y => inl ((holeCrossing L T).symm (inr ⟨y.1, y.2.1⟩), y.2.2))
    (Sum.elim (fun l => inr ((D.loopKind (withActive L T) ν).symm (inl (inl l))))
      fun y => inr ((D.loopKind (withActive L T) ν).symm (inl (inr ⟨y.1.succ, y.2⟩))))

/-- The point of a composite diagram that is a given point of the diagram in the hole `0`. -/
def holePoint : Fin L.numCrossings × ZMod 4 ⊕ Fin L.arcs.loops →
    CodePoint (D.composite (withActive L T) J ν hJ).toCode :=
  Sum.elim (fun y => inl ((holeCrossing L T).symm (inl y.1), y.2))
    fun l => inr ((D.loopKind (withActive L T) ν).symm (inl (inr ⟨0, l⟩)))

/-- The **joins** of an interaction inside a diagram, for the joins `join` inside its hole: an
auxiliary relation on the points of the diagrams before and after it, which generates the regions
of the surface whose seams are `actMate`.  Two points are joined when they lie before and after it
on the strands through one marked point of `D`, when they are one dart or one closed curve outside
the hole before and after it, or when `join` joins them.

See more: none, an auxiliary relation of the library on which no page has a definition.
Convention: an auxiliary relation on points: a point is a dart or a closed curve without crossings; outside the hole, and on the strands through the marked points of `D`, nothing changes. -/
def ActJoin (join : HolePoint L L' → HolePoint L L' → Prop)
    (p q : CodePoint (D.composite (withActive L T) J ν hJ).toCode ⊕
      CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode) : Prop :=
  (∃ u v z, p = inl u ∧ q = inr v ∧ IsAtMarkedPoint D T J ν hJ u z ∧
      IsAtMarkedPoint D T J' ν' hJ' v z) ∨
    (∃ x, p = inl (outsidePoint D T J ν hJ x) ∧ q = inr (outsidePoint D T J' ν' hJ' x)) ∨
    ∃ x y, join x y ∧ p = Sum.map (holePoint D T J ν hJ) (holePoint D T J' ν' hJ') x ∧
      q = Sum.map (holePoint D T J ν hJ) (holePoint D T J' ν' hJ') y

variable {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- The mark at a crossing in the hole `0`, or the mark `x` if the state resolves that crossing in
the oriented way, so that there is none. -/
def holeMarkOr
    (x : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a') :
    HoleMark L L' → RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a'
  | inl (c, t) =>
    ((markAt (D.composite (withActive L T) J ν hJ) a ((holeCrossing L T).symm (inl c)) t).map
      inl).getD x
  | inr (c, t) =>
    ((markAt (D.composite (withActive L' T) J' ν' hJ') a' ((holeCrossing L' T).symm (inl c)) t).map
      inr).getD x

/-- The **seams** of an interaction inside a diagram, for the seams `mate` inside its hole, as the
map that sends a mark to the mark at the other end of its seam: outside the hole a mark goes to
the mark of the same kind at the same crossing at the other end of the surface.  A mark for which
no such mark exists is fixed, so that there is then no surface with these seams.

See more: none, an auxiliary map of the library on which no page has a definition.
Convention: an auxiliary map on marks: outside the hole seams are vertical; where the two states disagree so that the required mark is missing, the mark is fixed, and such a map is no seam pairing. -/
def actMate (mate : HoleMark L L' → HoleMark L L') :
    RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
        RecordMark (D.composite (withActive L' T) J' ν' hJ') a' →
      RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
        RecordMark (D.composite (withActive L' T) J' ν' hJ') a'
  | inl x => Sum.elim
      (fun c => holeMarkOr D T J ν hJ J' ν' hJ' (inl x) (mate (inl (c, x.2))))
      (fun y => ((markAt (D.composite (withActive L' T) J' ν' hJ') a'
          ((holeCrossing L' T).symm (inr y)) x.2).map inr).getD (inl x))
      (holeCrossing L T x.1.1)
  | inr x => Sum.elim
      (fun c => holeMarkOr D T J ν hJ J' ν' hJ' (inr x) (mate (inr (c, x.2))))
      (fun y => ((markAt (D.composite (withActive L T) J ν hJ) a
          ((holeCrossing L T).symm (inr y)) x.2).map inl).getD (inr x))
      (holeCrossing L' T x.1.1)

end Act

section Relabel

variable {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)

/-- The seams of a relabelling: every mark goes to the mark of the same kind at the renumbered
crossing, and is fixed if there is none. -/
def relabelMate {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool} :
    RecordMark X a ⊕ RecordMark Y a' → RecordMark X a ⊕ RecordMark Y a'
  | inl x => ((markAt Y a' (e x.1.1) x.2).map inr).getD (inl x)
  | inr x => ((markAt X a (e.symm x.1.1) x.2).map inl).getD (inr x)

/-- The joins of a relabelling: every dart and every closed curve without crossings with itself
under its new name. -/
def RelabelJoin (p q : CodePoint X.toCode ⊕ CodePoint Y.toCode) : Prop :=
  ∃ u : CodePoint X.toCode, p = inl u ∧
    q = inr (Sum.map (fun y => OrientedTangleDiagram.dartOf
      (TangleDiagram.relabel e r (inr ⟨y.1, y.2⟩))) π u)

end Relabel

end ClarkMorrisonWalker
