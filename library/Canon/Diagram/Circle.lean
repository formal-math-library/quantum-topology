/-
Arcs of a combinatorial link diagram and the circles of its states, as finite types.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Perm.InvolutionPair
import Canon.Lemmas.StateCircles.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Bounds.Defs

/-!
# Arcs and state circles of a diagram

For a diagram code `D : Diagram.PD` this file provides the arcs of `D` and, for every state `s`,
the circles into which the smoothing of `s` turns the diagram, as finite types with decidable
equality, together with the maps sending a dart to its arc and an arc to its circle.

* `Diagram.PD.Edge`, `Diagram.PD.edgeOf`: the arcs, and the arc through a dart.
* `Diagram.PD.Circle`, `Diagram.PD.circleOf`, `Diagram.PD.dartCircle`, `Diagram.PD.loopCircle`:
  the circles of a state, the circle through an arc, the circle through a dart, and the circle
  that is a given component without crossings.

The darts on one circle of a state form a class of `StateCircles.circleSetoid D.edge (D.smooth s)`.
A circle through a crossing is recorded by the first of its darts in the list of all darts, so
that equal circles are equal as data and a labelling of the circles can be evaluated at the circle
through any dart.  The classes are recovered by `Diagram.PD.dartCircle_eq_iff_circleSetoid`, or by
`Diagram.PD.dartCircle_eq_iff` in the language of `InvolutionPair.CircleRel`.
-/

namespace Diagram

namespace PD

/-- Being equal or the two ends of one arc is an equivalence relation on the darts. -/
theorem edgeRel_equivalence (D : PD) :
    Equivalence fun d d' : D.Dart => d' = d ∨ d' = D.edge d := by
  refine ⟨fun d => Or.inl rfl, ?_, ?_⟩
  · rintro d d' (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (D.edge_edge d).symm
  · rintro d d' d'' (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (D.edge_edge d)

/-- Two darts are the ends of one arc. -/
def edgeSetoid (D : PD) : Setoid D.Dart :=
  ⟨fun d d' => d' = d ∨ d' = D.edge d, D.edgeRel_equivalence⟩

/-- Two darts are the ends of one arc when they are equal or exchanged by `edge`. -/
theorem edgeSetoid_iff (D : PD) (d d' : D.Dart) :
    D.edgeSetoid d d' ↔ d' = d ∨ d' = D.edge d :=
  Iff.rfl

instance instDecidableRelEdgeSetoid (D : PD) : DecidableRel D.edgeSetoid.r := fun d d' =>
  decidable_of_iff _ (D.edgeSetoid_iff d d').symm

/-- The arcs of a diagram: the arcs between crossings, each given by its two ends, together
with the components that meet no crossing.

See more: hass-lagarias-pippenger-complexity p.8
Convention: an arc between crossings is recorded as the pair of darts at its two ends, which may lie at one crossing; each component without crossings is one arc, a loop without vertices. -/
def Edge (D : PD) : Type :=
  Quotient D.edgeSetoid ⊕ Fin D.loops

instance instDecidableEqEdge (D : PD) : DecidableEq D.Edge := fun x y =>
  match x, y with
  | Sum.inl a, Sum.inl b => decidable_of_iff (a = b) Sum.inl_injective.eq_iff.symm
  | Sum.inr i, Sum.inr j => decidable_of_iff (i = j) Sum.inr_injective.eq_iff.symm
  | Sum.inl _, Sum.inr _ => isFalse Sum.inl_ne_inr
  | Sum.inr _, Sum.inl _ => isFalse Sum.inr_ne_inl

instance instFintypeEdge (D : PD) : Fintype D.Edge := by
  unfold Edge
  infer_instance

/-- The arc that ends at a dart. -/
def edgeOf (D : PD) (d : D.Dart) : D.Edge :=
  Sum.inl (Quotient.mk D.edgeSetoid d)

/-- Two darts lie on one circle of the smoothing of a state, in the language of
`InvolutionPair.CircleRel`: one of them, or the other end of its arc, is reached from the other by
passing along an arc and then along a smoothing arc, any number of times.  It is the relation
`StateCircles.circleSetoid D.edge (D.smooth s)`, by `Diagram.PD.circleRel_iff_circleSetoid`. -/
def circleSetoid (D : PD) (s : D.State) : Setoid D.Dart where
  r := InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s)
  iseqv := InvolutionPair.circleRel_equivalence D.edge_edge (D.smooth_involutive s)

instance instDecidableRelCircleSetoid (D : PD) (s : D.State) :
    DecidableRel (D.circleSetoid s).r := fun d d' =>
  inferInstanceAs (Decidable ((D.smoothPerm s * D.edgePerm).SameCycle d d' ∨
    (D.smoothPerm s * D.edgePerm).SameCycle d (D.edgePerm d')))

/-- Lying on one circle in the language of `InvolutionPair.CircleRel` is the relation generated
by the arcs and the smoothing arcs. -/
theorem circleRel_iff_circleSetoid (D : PD) (s : D.State) (d d' : D.Dart) :
    InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) d d' ↔
      StateCircles.circleSetoid D.edge (D.smooth s) d d' :=
  InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
    (D.smooth_involutive s) d d'

/-- The position of a dart in the list of all darts: the darts of the first crossing come first,
in their counterclockwise order. -/
def dartRank (D : PD) (d : D.Dart) : ℕ := 4 * d.1.val + d.2.val

/-- Different darts have different positions in the list of all darts. -/
theorem dartRank_injective (D : PD) : Function.Injective D.dartRank := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  have hi : i.val < 4 := ZMod.val_lt i
  have hi' : i'.val < 4 := ZMod.val_lt i'
  simp only [dartRank] at h
  have hc : c = c' := Fin.ext (by omega)
  have hii : i = i' := ZMod.val_injective 4 (by omega)
  rw [hc, hii]

/-- A diagram with `n` crossings has `4 n` darts. -/
theorem fintype_card_dart (D : PD) : Fintype.card D.Dart = 4 * D.numCrossings := by
  simp [Dart, Crossing, Fintype.card_prod, ZMod.card, Nat.mul_comm]

/-- The dart `d` is the first dart on its circle of the smoothing of `s`: among the darts reached
from `d` by passing along arcs and along the smoothing arcs at the crossings, it has the least
position in the list of all darts. -/
def IsFirstOnCircle (D : PD) (s : D.State) (d : D.Dart) : Prop :=
  IsLeast (D.dartRank '' {d' | StateCircles.circleSetoid D.edge (D.smooth s) d d'})
    (D.dartRank d)

/-- The first dart, in the list of all darts, on the circle of the smoothing of `s` through the
dart `d`, found by following that circle once around. -/
def circleRoot (D : PD) (s : D.State) (d : D.Dart) : D.Dart :=
  InvolutionPair.circleFirst D.edge (D.smooth s) D.dartRank (4 * D.numCrossings) d

/-- A dart and the first dart on its circle lie on one circle. -/
theorem circleSetoid_circleRoot (D : PD) (s : D.State) (d : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth s) d (D.circleRoot s d) :=
  InvolutionPair.eqvGen_circleFirst _ _ _ _ d

/-- Two darts have the same first dart exactly when they lie on one circle. -/
theorem circleRoot_eq_iff (D : PD) (s : D.State) (d d' : D.Dart) :
    D.circleRoot s d = D.circleRoot s d' ↔
      StateCircles.circleSetoid D.edge (D.smooth s) d d' :=
  InvolutionPair.circleFirst_eq_iff D.edge_edge (D.smooth_involutive _) D.dartRank_injective
    (le_of_eq D.fintype_card_dart) d d'

/-- A dart is the first dart found on its circle exactly when it is the first dart on its
circle. -/
theorem circleRoot_eq_self_iff (D : PD) (s : D.State) (d : D.Dart) :
    D.circleRoot s d = d ↔ D.IsFirstOnCircle s d := by
  rw [circleRoot, InvolutionPair.circleFirst_eq_self_iff D.edge_edge (D.smooth_involutive _)
    D.dartRank_injective (le_of_eq D.fintype_card_dart) d]
  constructor
  · intro h
    refine ⟨⟨d, Setoid.refl' (StateCircles.circleSetoid _ _) d, rfl⟩, ?_⟩
    rintro _ ⟨d', hd', rfl⟩
    exact h d' hd'
  · intro h d' hd'
    exact h.2 ⟨d', hd', rfl⟩

instance instDecidableIsFirstOnCircle (D : PD) (s : D.State) (d : D.Dart) :
    Decidable (D.IsFirstOnCircle s d) :=
  decidable_of_iff _ (D.circleRoot_eq_self_iff s d)

/-- The first dart found on a circle is the first dart on that circle. -/
theorem isFirstOnCircle_circleRoot (D : PD) (s : D.State) (d : D.Dart) :
    D.IsFirstOnCircle s (D.circleRoot s d) :=
  (D.circleRoot_eq_self_iff s _).1
    ((D.circleRoot_eq_iff s _ _).2 (Setoid.symm' _ (D.circleSetoid_circleRoot s d)))

/-- A dart and the first dart on its circle lie on one circle, in the language of
`InvolutionPair.CircleRel`. -/
theorem circleRel_circleRoot (D : PD) (s : D.State) (d : D.Dart) :
    InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) d (D.circleRoot s d) :=
  (D.circleRel_iff_circleSetoid _ _ _).2 (D.circleSetoid_circleRoot s d)

/-- Two darts on one circle, in the language of `InvolutionPair.CircleRel`, have the same first
dart. -/
theorem circleRoot_eq_of_circleRel (D : PD) {s : D.State} {d d' : D.Dart}
    (h : InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) d d') :
    D.circleRoot s d = D.circleRoot s d' :=
  (D.circleRoot_eq_iff s d d').2 ((D.circleRel_iff_circleSetoid _ d d').1 h)

/-- The circles into which the smoothing of a state turns the diagram: the closed curves
through the smoothed crossings, each given by the first dart on it, together with the components
that meet no crossing.

See more: futer-kalfagianni-purcell-slopes p.2
See more: bar-natan-khovanov-2002 p.3
Convention: a circle through a crossing is named by the first of its darts in the list of all darts (crossings in their order, the four darts of a crossing counterclockwise); the components without crossings are circles of every state. -/
def Circle (D : PD) (s : D.State) : Type :=
  {d : D.Dart // D.IsFirstOnCircle s d} ⊕ Fin D.loops

instance instDecidableEqCircle (D : PD) (s : D.State) : DecidableEq (D.Circle s) := by
  unfold Circle
  infer_instance

instance instFintypeCircle (D : PD) (s : D.State) : Fintype (D.Circle s) := by
  unfold Circle
  infer_instance

/-- The circle of a state that passes through a dart. -/
def dartCircle (D : PD) (s : D.State) (d : D.Dart) : D.Circle s :=
  Sum.inl ⟨D.circleRoot s d, D.isFirstOnCircle_circleRoot s d⟩

/-- The circle of a state that is the `l`-th component of the diagram meeting no crossing. -/
def loopCircle (D : PD) (s : D.State) (l : Fin D.loops) : D.Circle s :=
  Sum.inr l

/-- Two darts give the same circle exactly when one is reached from the other by passing along
arcs and along the smoothing arcs at the crossings. -/
theorem dartCircle_eq_iff_circleSetoid (D : PD) (s : D.State) (d d' : D.Dart) :
    D.dartCircle s d = D.dartCircle s d' ↔
      StateCircles.circleSetoid D.edge (D.smooth s) d d' := by
  rw [← D.circleRoot_eq_iff s]
  constructor
  · intro h
    exact congrArg Subtype.val (Sum.inl.inj h)
  · intro h
    exact congrArg Sum.inl (Subtype.ext h)

/-- Two darts give the same circle exactly when they lie on one circle, in the language of
`InvolutionPair.CircleRel`. -/
theorem dartCircle_eq_iff (D : PD) (s : D.State) (d d' : D.Dart) :
    D.dartCircle s d = D.dartCircle s d' ↔
      InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) d d' := by
  rw [dartCircle_eq_iff_circleSetoid, circleRel_iff_circleSetoid]

/-- The two ends of an arc lie on the same circle of every state. -/
theorem dartCircle_edge (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.edge d) = D.dartCircle s d :=
  (D.dartCircle_eq_iff_circleSetoid s _ _).2
    (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))

/-- Two ends joined by the smoothing of a crossing lie on the same circle. -/
theorem dartCircle_smooth (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.smooth s d) = D.dartCircle s d :=
  (D.dartCircle_eq_iff_circleSetoid s _ _).2
    (Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))

/-- A circle through a crossing is not a component that meets no crossing. -/
theorem dartCircle_ne_loopCircle (D : PD) (s : D.State) (d : D.Dart) (l : Fin D.loops) :
    D.dartCircle s d ≠ D.loopCircle s l :=
  fun h => Sum.inl_ne_inr h

/-- Different components that meet no crossing are different circles. -/
theorem loopCircle_injective (D : PD) (s : D.State) : Function.Injective (D.loopCircle s) :=
  fun _ _ h => Sum.inr.inj h

/-- Every circle passes through a dart or is a component that meets no crossing. -/
theorem exists_eq_dartCircle_or_eq_loopCircle (D : PD) (s : D.State) (C : D.Circle s) :
    (∃ d, C = D.dartCircle s d) ∨ ∃ l, C = D.loopCircle s l := by
  rcases C with ⟨d, hd⟩ | l
  · exact Or.inl ⟨d, congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s d).2 hd).symm)⟩
  · exact Or.inr ⟨l, rfl⟩

/-- Two darts at the ends of one arc lie on the same circle of every state. -/
theorem dartCircle_eq_of_edgeSetoid (D : PD) (s : D.State) (d d' : D.Dart)
    (h : D.edgeSetoid d d') : D.dartCircle s d = D.dartCircle s d' := by
  rcases (D.edgeSetoid_iff d d').1 h with rfl | rfl
  · rfl
  · exact (D.dartCircle_edge s d).symm

/-- The circle of a state on which an arc lies. -/
def circleOf (D : PD) (s : D.State) : D.Edge → D.Circle s :=
  Sum.elim (Quotient.lift (D.dartCircle s) (D.dartCircle_eq_of_edgeSetoid s)) (D.loopCircle s)

/-- The circle of the arc through a dart is the circle through the dart. -/
theorem circleOf_edgeOf (D : PD) (s : D.State) (d : D.Dart) :
    D.circleOf s (D.edgeOf d) = D.dartCircle s d :=
  rfl

/-- Every circle of a state contains an arc. -/
theorem circleOf_surjective (D : PD) (s : D.State) : Function.Surjective (D.circleOf s) := by
  intro C
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨D.edgeOf d, rfl⟩
  · exact ⟨Sum.inr l, rfl⟩

end PD

end Diagram
