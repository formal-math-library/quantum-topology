/-
Surfaces of genus zero between the disoriented smoothings of oriented diagrams.
-/
import Canon.ClarkMorrisonWalker.StateSmoothing
import Canon.ClarkMorrisonWalker.Surface
import Mathlib.Logic.Relation

/-!
# Surfaces between disoriented smoothings at states

The chain maps and differentials of the disoriented theory are combinations of surfaces whose
regions have genus zero.  Such a surface is given by a pairing of the marks at its two ends by
seams and by joins between points of the two diagrams: the regions are the classes that the
intervals and the joins generate.  A point of a diagram is a dart or a component without
crossings.

## Main definitions

* `ClarkMorrisonWalker.IsSeamPairing`: a pairing of the marks at the ends by seams.
* `ClarkMorrisonWalker.DisorientedSurface.ofJoins`: the surface of a pairing and joins.
* `Diagram.PD.LiesOnPiece`: a point of a diagram lies on a circle or interval of a smoothing.
* `Diagram.PD.stateSurface`: the surface between two states of a pairing and joins of points.
* `Diagram.PD.saddleSurface`: the saddle between two states of one diagram.
-/

namespace ClarkMorrisonWalker

open Function Sum

variable {S T : DisorientedSmoothing}

/-- A pairing of the marks at both ends by seams: an involution that pairs the marks at which
seams enter with those at which they leave. -/
def IsSeamPairing (mate : EndMark S T → EndMark S T) : Prop :=
  Involutive mate ∧ ∀ m, (mate m).isEntry = !m.isEntry

/-- The seams of a pairing, named by the marks at which they enter. -/
abbrev PairingSeam (S T : DisorientedSmoothing) : Type := {m : EndMark S T // m.isEntry = true}

variable {mate : EndMark S T → EndMark S T}

/-- The seam that ends at a mark. -/
def IsSeamPairing.seamOf (h : IsSeamPairing mate) (m : EndMark S T) : PairingSeam S T :=
  if hm : m.isEntry = true then ⟨m, hm⟩ else ⟨mate m, by rw [h.2]; simpa using hm⟩

/-- The ends of a seam are its entry and the mate of that. -/
theorem IsSeamPairing.seamOf_eq_iff (h : IsSeamPairing mate) (m : EndMark S T)
    (z : PairingSeam S T) : h.seamOf m = z ↔ m = z.1 ∨ m = mate z.1 := by
  obtain ⟨z, hz⟩ := z
  by_cases hm : m.isEntry = true
  · rw [seamOf, dif_pos hm, Subtype.ext_iff]
    refine ⟨Or.inl, fun h' => h'.resolve_right fun he => ?_⟩
    rw [he, h.2, hz] at hm
    exact Bool.false_ne_true hm
  · rw [seamOf, dif_neg hm, Subtype.ext_iff]
    refine ⟨fun e => .inr ((h.1 m).symm.trans (congrArg mate e)), fun h' => ?_⟩
    rcases h' with e | e
    · exact absurd (e ▸ hz) hm
    · exact (congrArg mate e).trans (h.1 z)

variable (S) in
/-- The pieces of a smoothing: its circles without marks, and its intervals, each named by the
side of a source at which it starts. -/
abbrev Piece : Type := S.Circle ⊕ S.Source × Bool

/-- The piece of the boundary of the regions that runs along a piece of an end. -/
def endPiece {Z : Type} (seamOf : EndMark S T → Z) : Piece S ⊕ Piece T → BoundaryPiece S T Z
  | inl (inl c) => inl c
  | inl (inr x) => sidePiece seamOf (inl (inl x.1)) x.2
  | inr (inl c) => inr (inl c)
  | inr (inr x) => sidePiece seamOf (inr (inl x.1)) x.2

/-- Two pieces of the boundary of the regions lie next to each other along an interval, or run
along joined pieces of the ends. -/
def JoinStep {Z : Type} (seamOf : EndMark S T → Z)
    (join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop)
    (p q : BoundaryPiece S T Z) : Prop :=
  IntervalStep seamOf p q ∨ ∃ a b, join a b ∧ endPiece seamOf a = p ∧ endPiece seamOf b = q

/-- The surface without dots that has the seams of a pairing and one region of genus zero for each
class that the intervals and the joins generate. -/
noncomputable def DisorientedSurface.ofJoins (h : IsSeamPairing mate)
    (join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop) : DisorientedSurface S T where
  Seam := PairingSeam S T
  Region := Quot (JoinStep h.seamOf join)
  seamOf := h.seamOf
  regionOf := Quot.mk _
  regionOf_step _ _ hpq := Quot.sound (.inl hpq)
  euler r := 2 - Nat.card (Quot fun p q : {p // Quot.mk (JoinStep h.seamOf join) p = r} =>
    IntervalStep h.seamOf p.1 q.1)
  dots _ := 0
  seam_ends z := .inr ⟨z.1, mate z.1, z.2, by rw [h.2, z.2]; rfl, fun m => h.seamOf_eq_iff m z⟩
  exists_genus _ := ⟨0, by simp [BoundaryCurveOf]⟩

end ClarkMorrisonWalker

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum

variable (D : PD) (o : D.Orientation) (s : D.State)

/-- A sink, `true`, or a source, `false`, as a mark of the disoriented smoothing. -/
def markEquiv : D.StateMark o s ≃ (D.disorientedSmoothing o s).Mark :=
  (Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)

/-- One step along a strand that stops at the marks. -/
def StrandStep (u v : D.Dart) : Prop := D.edge u = v ∨ D.markStop o s u = v

/-- A point of the diagram, a dart or a component without crossings, lies on a circle without
marks, or on the interval that starts at a side of a source. -/
def LiesOnPiece : D.Dart ⊕ Fin D.loops → Piece (D.disorientedSmoothing o s) → Prop
  | p, inl C => Sum.elim (D.dartCircle s) (D.loopCircle s) p = C.1
  | inl d, inr x => Relation.EqvGen (D.StrandStep o s) (D.markDart o s ((x.1, false), x.2)).1 d
  | inr _, inr _ => False

variable {D o s} {D' : PD} {o' : D'.Orientation} {s' : D'.State}

/-- The map of the marks of two smoothings that comes from a map of sinks and sources. -/
def stateMate (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s')
    (m : EndMark (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s')) :
    EndMark (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') :=
  Sum.map (D.markEquiv o s) (D'.markEquiv o' s')
    (mate (Sum.map (D.markEquiv o s).symm (D'.markEquiv o' s').symm m))

/-- The disoriented surface between the smoothings of two diagrams at two states that is given
by a pairing of the marks by seams and by joins between points of the diagrams: its regions have
genus zero and no dots, one for each class of boundary pieces that the intervals of the ends and
the joins generate.  It is an auxiliary construction, a means to write down the saddles of the
differentials and the surfaces drawn in the chain maps of the moves by their seams and joins; it is
not the surface of discs and bands that spans a link at a Kauffman state.  The count of that
surface is recovered at the oriented state: with a seam across a band at each crossing and no
join, from the smoothing against the orientation to the empty one, there is a disc for each
Seifert circle and the Euler characteristic is the number of circles less that of the crossings.

See more: clark-morrison-walker-functoriality p.18
Convention: auxiliary, unnamed in the paper, to write down its drawn surfaces: seams from the pairing, an undotted genus-zero region for each class generated by intervals and joins, which are any relation; where they join the sides of a seam, outside the drawn ones, the same rule gives a default. -/
noncomputable def stateSurface
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate))
    (join : (D.Dart ⊕ Fin D.loops) ⊕ (D'.Dart ⊕ Fin D'.loops) →
      (D.Dart ⊕ Fin D.loops) ⊕ (D'.Dart ⊕ Fin D'.loops) → Prop) :
    DisorientedSurface (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') :=
  DisorientedSurface.ofJoins h fun a b => ∃ p q, join p q ∧
    LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') p a ∧
      LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') q b

variable (D o) (s t : D.State)

/-- The seams between two states of one diagram: vertical over a crossing that both resolve in the
disoriented way, and from one mark of a crossing to the other over one that only one of them
does. -/
def saddleMate : D.StateMark o s ⊕ D.StateMark o t → D.StateMark o s ⊕ D.StateMark o t
  | inl m => if h : D.IsDisorientedAt o t m.1.1 then inr (⟨m.1.1, h⟩, m.2) else inl (m.1, !m.2)
  | inr m => if h : D.IsDisorientedAt o s m.1.1 then inl (⟨m.1.1, h⟩, m.2) else inr (m.1, !m.2)

theorem saddleMate_involutive : Involutive (D.saddleMate o s t) := by
  rintro (⟨⟨c, hc⟩, b⟩ | ⟨⟨c, hc⟩, b⟩)
  · by_cases h : D.IsDisorientedAt o t c <;> simp [saddleMate, h, hc]
  · by_cases h : D.IsDisorientedAt o s c <;> simp [saddleMate, h, hc]

theorem isSeamPairing_saddleMate : IsSeamPairing (stateMate (D.saddleMate o s t)) := by
  refine ⟨fun m => ?_, ?_⟩
  · unfold stateMate
    simp only [Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id_eq,
      D.saddleMate_involutive o s t _]
    simp only [Equiv.self_comp_symm, Sum.map_id_id, id_eq]
  · rintro ((⟨c, hc⟩ | ⟨c, hc⟩) | (⟨c, hc⟩ | ⟨c, hc⟩)) <;>
      simp [stateMate, saddleMate, markEquiv, EndMark.isEntry] <;>
      split <;> rfl

/-- The **saddle** between two states of one diagram that differ at a crossing: every point lies on
one region with itself, the seams are vertical over the crossings that keep their disoriented
resolution and one arc joins the two marks of the changed crossing; the regions have genus zero.
For two equal states it is the product.

See more: clark-morrison-walker-functoriality p.18
Convention: the same rule is applied to every pair of states, so the value is a saddle only at an edge of the cube, outside which it is a default: the surface of genus zero with these seams and joins. -/
noncomputable def saddleSurface :
    DisorientedSurface (D.disorientedSmoothing o s) (D.disorientedSmoothing o t) :=
  stateSurface (D.isSeamPairing_saddleMate o s t) fun p q => ∃ x, p = inl x ∧ q = inr x

end Diagram.PD
