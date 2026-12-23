/-
Tests for the arcs of combinatorial link diagrams and the circles of their states.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.LinkPoly.UnnormalizedJones

namespace Diagram

namespace PD

namespace CircleSanity

open Diagram.Example

/-! ### Arcs -/

/-- The two ends of an arc give the same arc. -/
theorem edgeOf_edge (D : PD) (d : D.Dart) : D.edgeOf (D.edge d) = D.edgeOf d :=
  congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff _ _).2 (Or.inr (D.edge_edge d).symm)))

/-- Two darts give the same arc only if they are equal or are the two ends joined by `edge`. -/
theorem edgeOf_eq_iff (D : PD) (d d' : D.Dart) :
    D.edgeOf d = D.edgeOf d' ↔ d' = d ∨ d' = D.edge d := by
  constructor
  · intro h
    exact (D.edgeSetoid_iff d d').1 (Quotient.exact (Sum.inl_injective h))
  · intro h
    exact congrArg Sum.inl (Quotient.sound ((D.edgeSetoid_iff d d').2 h))

/-- An arc between crossings has exactly two ends. -/
theorem card_ends_edgeOf (D : PD) (d : D.Dart) :
    (Finset.univ.filter fun d' => D.edgeOf d' = D.edgeOf d).card = 2 := by
  have h : (Finset.univ.filter fun d' => D.edgeOf d' = D.edgeOf d) = {d, D.edge d} := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [eq_comm, edgeOf_eq_iff]
  rw [h, Finset.card_pair (D.edge_ne d).symm]

/-- Every arc ends at a dart or is a component without crossings. -/
theorem edge_eq_edgeOf_or_eq_inr (D : PD) (e : D.Edge) :
    (∃ d, e = D.edgeOf d) ∨ ∃ l : Fin D.loops, e = Sum.inr l := by
  rcases e with q | l
  · induction q using Quotient.inductionOn with
    | h d => exact Or.inl ⟨d, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

/-- A diagram with `n` crossings has `2 n` arcs between crossings, and one more arc for each
component without crossings. -/
theorem card_edge (D : PD) : Fintype.card D.Edge = 2 * D.numCrossings + D.loops := by
  have h1 : Fintype.card D.Edge = Fintype.card (Quotient D.edgeSetoid) + D.loops := by
    unfold Edge
    rw [Fintype.card_sum, Fintype.card_fin]
  have h2 : Fintype.card D.Dart = 2 * Fintype.card (Quotient D.edgeSetoid) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun d : D.Dart => Quotient.mk D.edgeSetoid d) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_const_nat (m := 2), Finset.card_univ, mul_comm]
    intro q _
    induction q using Quotient.inductionOn with
    | h d =>
      rw [← card_ends_edgeOf D d]
      congr 1
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => congrArg Sum.inl h, fun h => Sum.inl_injective h⟩
  have h3 := D.fintype_card_dart
  omega

/-- Euler's formula for a planar diagram without free loops, with the arcs as edges: crossings
minus arcs plus faces is twice the number of connected pieces. -/
theorem euler_of_isPlanar (D : PD) (h : D.IsPlanar) (h0 : D.loops = 0) :
    D.numCrossings + D.numFaces = Fintype.card D.Edge + 2 * D.numPieces := by
  unfold IsPlanar at h
  rw [card_edge, h0, h]
  omega

/-- The round circle has one arc. -/
theorem card_edge_unknot : Fintype.card unknot.Edge = 1 := by decide

/-- The crossingless diagram of the unlink with three components has three arcs. -/
theorem card_edge_unlink : Fintype.card (unlink 3).Edge = 3 := by decide

/-- The empty diagram has no arc. -/
theorem card_edge_empty : Fintype.card Example.empty.Edge = 0 := by decide

/-- The diagram of the unknot with one crossing has two arcs. -/
theorem card_edge_kink : Fintype.card kink.Edge = 2 := by decide

/-- The Hopf diagram has four arcs. -/
theorem card_edge_hopf : Fintype.card hopf.Edge = 4 := by decide

/-- The trefoil diagram has six arcs. -/
theorem card_edge_trefoilLeft : Fintype.card trefoilLeft.Edge = 6 := by decide

/-- The figure-eight diagram has eight arcs. -/
theorem card_edge_figureEight : Fintype.card figureEight.Edge = 8 := by decide

/-- In the diagram of the unknot with one crossing, both ends of an arc lie at the one crossing:
the darts `0` and `1` are different ends of one arc. -/
theorem edgeOf_kink_eq :
    kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)) = kink.edgeOf ((0 : Fin 1), (1 : ZMod 4)) := by
  decide

/-- In the diagram of the unknot with one crossing, the darts `0` and `2` lie on different
arcs. -/
theorem edgeOf_kink_ne :
    kink.edgeOf ((0 : Fin 1), (0 : ZMod 4)) ≠ kink.edgeOf ((0 : Fin 1), (2 : ZMod 4)) := by
  decide

/-- The arcs of the trefoil are the six numbered edges of its planar diagram code
`X[1,4,2,5] X[3,6,4,1] X[5,2,6,3]`: the two darts that carry the label `1` are the ends of one
arc, and likewise for the labels `2`, `3`, `4`, `5`, `6`. -/
theorem edgeOf_trefoilLeft_eq :
    trefoilLeft.edgeOf ((0 : Fin 3), (0 : ZMod 4)) =
        trefoilLeft.edgeOf ((1 : Fin 3), (3 : ZMod 4)) ∧
      trefoilLeft.edgeOf ((0 : Fin 3), (2 : ZMod 4)) =
        trefoilLeft.edgeOf ((2 : Fin 3), (1 : ZMod 4)) ∧
      trefoilLeft.edgeOf ((1 : Fin 3), (0 : ZMod 4)) =
        trefoilLeft.edgeOf ((2 : Fin 3), (3 : ZMod 4)) ∧
      trefoilLeft.edgeOf ((0 : Fin 3), (1 : ZMod 4)) =
        trefoilLeft.edgeOf ((1 : Fin 3), (2 : ZMod 4)) ∧
      trefoilLeft.edgeOf ((0 : Fin 3), (3 : ZMod 4)) =
        trefoilLeft.edgeOf ((2 : Fin 3), (0 : ZMod 4)) ∧
      trefoilLeft.edgeOf ((1 : Fin 3), (1 : ZMod 4)) =
        trefoilLeft.edgeOf ((2 : Fin 3), (2 : ZMod 4)) := by
  decide

/-- Two consecutive darts at a crossing of the trefoil lie on different arcs. -/
theorem edgeOf_trefoilLeft_ne :
    trefoilLeft.edgeOf ((0 : Fin 3), (0 : ZMod 4)) ≠
      trefoilLeft.edgeOf ((0 : Fin 3), (1 : ZMod 4)) := by
  decide

/-- Each crossing has exactly four incident ends of arcs: summed over the arcs, the numbers of
their ends at the crossing add up to four. -/
theorem sum_card_ends_at_crossing (D : PD) (c : D.Crossing) :
    ∑ e : D.Edge, (Finset.univ.filter fun d : D.Dart => d.1 = c ∧ D.edgeOf d = e).card = 4 := by
  have h1 : (Finset.univ.filter fun d : D.Dart => d.1 = c).card = 4 := by
    have h : (Finset.univ.filter fun d : D.Dart => d.1 = c) =
        ({c} : Finset D.Crossing) ×ˢ (Finset.univ : Finset (ZMod 4)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, and_true]
    rw [h, Finset.card_product, Finset.card_singleton, Finset.card_univ, ZMod.card]
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun d : D.Dart => D.edgeOf d)
    (s := Finset.univ.filter fun d : D.Dart => d.1 = c) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h2.symm.trans h1)
  rw [Finset.filter_filter]

/-- Of the four ends of arcs at a crossing, two lie on the upper strand: summed over the arcs,
the numbers of their ends at the crossing that are labelled as overcrossing add up to two. -/
theorem sum_card_over_ends_at_crossing (D : PD) (c : D.Crossing) :
    ∑ e : D.Edge, (Finset.univ.filter fun d : D.Dart =>
      d.1 = c ∧ D.isOver d = true ∧ D.edgeOf d = e).card = 2 := by
  have key : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 1) = !f i) →
      (Finset.univ.filter fun i => f i = true).card = 2 := by
    decide
  have h1 : (Finset.univ.filter fun d : D.Dart => d.1 = c ∧ D.isOver d = true).card = 2 := by
    have h : (Finset.univ.filter fun d : D.Dart => d.1 = c ∧ D.isOver d = true) =
        ({c} : Finset D.Crossing) ×ˢ
          (Finset.univ.filter fun i : ZMod 4 => D.isOver (c, i) = true) := by
      ext ⟨c', i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, h⟩
    rw [h, Finset.card_product, Finset.card_singleton, one_mul]
    exact key (fun i => D.isOver (c, i)) (D.isOver_rot c)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := fun d : D.Dart => D.edgeOf d)
    (s := Finset.univ.filter fun d : D.Dart => d.1 = c ∧ D.isOver d = true) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h2.symm.trans h1)
  rw [Finset.filter_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- Connecting the arcs across the crossings gives the components of the link: every arc lies on
one component, the one through its ends, an arc without crossings is a component, and every
component contains an arc. -/
theorem exists_component_of_edge (D : PD) :
    ∃ f : D.Edge → D.Component, (∀ d, f (D.edgeOf d) = D.componentOf d) ∧
      (∀ l, f (Sum.inr l) = D.loopComponent l) ∧ Function.Surjective f := by
  have hf : ∀ a b : D.Dart, D.edgeSetoid a b → D.componentOf a = D.componentOf b := by
    intro a b h
    rcases (D.edgeSetoid_iff a b).1 h with rfl | rfl
    · rfl
    · exact (D.componentOf_edge a).symm
  refine ⟨fun e => match e with
    | Sum.inl q => Quotient.liftOn q D.componentOf hf
    | Sum.inr l => D.loopComponent l, fun d => rfl, fun l => rfl, ?_⟩
  intro a
  rcases D.exists_eq_componentOf_or_loopComponent a with ⟨d, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨D.edgeOf d, rfl⟩
  · exact ⟨Sum.inr k, rfl⟩

instance : Fact (Diagram.IsPlanarPairing fun d : Fin 3 × ZMod 4 => match d with
    | (0, 0) => (2, 1)
    | (0, 1) => (1, 0)
    | (0, 2) => (1, 3)
    | (0, 3) => (2, 2)
    | (1, 0) => (0, 1)
    | (1, 1) => (2, 0)
    | (1, 2) => (2, 3)
    | (1, 3) => (0, 2)
    | (2, 0) => (1, 1)
    | (2, 1) => (0, 0)
    | (2, 2) => (0, 3)
    | (2, 3) => (1, 2)) :=
  ⟨by decide⟩

/-- The diagram of the right-handed trefoil with the planar diagram code
`X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`: the dart `i` of the `c`-th crossing carries the `i`-th label
of the `c`-th symbol, an arc joins the two darts that carry the same label, and the first dart of
every crossing lies on the lower strand. -/
def bnTrefoil : PD :=
  ⟨3, fun d => match d with
    | (0, 0) => (2, 1)
    | (0, 1) => (1, 0)
    | (0, 2) => (1, 3)
    | (0, 3) => (2, 2)
    | (1, 0) => (0, 1)
    | (1, 1) => (2, 0)
    | (1, 2) => (2, 3)
    | (1, 3) => (0, 2)
    | (2, 0) => (1, 1)
    | (2, 1) => (0, 0)
    | (2, 2) => (0, 3)
    | (2, 3) => (1, 2),
    by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The labels of the darts of `bnTrefoil` in the code `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`. -/
def bnLabel : bnTrefoil.Dart → ℕ := fun d : Fin 3 × ZMod 4 =>
  match d with
  | (0, 0) => 1
  | (0, 1) => 5
  | (0, 2) => 2
  | (0, 3) => 4
  | (1, 0) => 5
  | (1, 1) => 3
  | (1, 2) => 6
  | (1, 3) => 2
  | (2, 0) => 3
  | (2, 1) => 1
  | (2, 2) => 4
  | (2, 3) => 6

/-- The arcs of a planar diagram code are its numbered edges: two darts of `bnTrefoil` are ends
of one arc exactly when they carry the same label. -/
theorem edgeOf_bnTrefoil_eq_iff : ∀ d d' : bnTrefoil.Dart,
    bnTrefoil.edgeOf d = bnTrefoil.edgeOf d' ↔ bnLabel d = bnLabel d' := by
  decide

/-- The code `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]` has six edges. -/
theorem card_edge_bnTrefoil : Fintype.card bnTrefoil.Edge = 6 := by decide

instance : Fact (Diagram.IsPlanarPairing fun d : Fin 6 × ZMod 4 => match d with
    | (0, 0) => (2, 1)
    | (0, 1) => (1, 2)
    | (0, 2) => (1, 1)
    | (0, 3) => (3, 0)
    | (1, 0) => (4, 1)
    | (1, 1) => (0, 2)
    | (1, 2) => (0, 1)
    | (1, 3) => (2, 0)
    | (2, 0) => (1, 3)
    | (2, 1) => (0, 0)
    | (2, 2) => (3, 3)
    | (2, 3) => (4, 2)
    | (3, 0) => (0, 3)
    | (3, 1) => (5, 0)
    | (3, 2) => (5, 3)
    | (3, 3) => (2, 2)
    | (4, 0) => (5, 1)
    | (4, 1) => (1, 0)
    | (4, 2) => (2, 3)
    | (4, 3) => (5, 2)
    | (5, 0) => (3, 1)
    | (5, 1) => (4, 0)
    | (5, 2) => (4, 3)
    | (5, 3) => (3, 2)) :=
  ⟨by decide +kernel⟩

/-- The diagram with the planar diagram code
`X[3,10,4,11] X[9,4,10,5] X[5,3,6,2] X[11,7,12,6] X[1,9,2,8] X[7,1,8,12]` of a knot with six
crossings, the mirror image of the knot `6_2`: the dart `i` of the `c`-th crossing carries the
`i`-th label of the `c`-th symbol, an arc joins the two darts that carry the same label, and the
first dart of every crossing lies on the lower strand. -/
def millerKnot : PD :=
  ⟨6, fun d => match d with
    | (0, 0) => (2, 1)
    | (0, 1) => (1, 2)
    | (0, 2) => (1, 1)
    | (0, 3) => (3, 0)
    | (1, 0) => (4, 1)
    | (1, 1) => (0, 2)
    | (1, 2) => (0, 1)
    | (1, 3) => (2, 0)
    | (2, 0) => (1, 3)
    | (2, 1) => (0, 0)
    | (2, 2) => (3, 3)
    | (2, 3) => (4, 2)
    | (3, 0) => (0, 3)
    | (3, 1) => (5, 0)
    | (3, 2) => (5, 3)
    | (3, 3) => (2, 2)
    | (4, 0) => (5, 1)
    | (4, 1) => (1, 0)
    | (4, 2) => (2, 3)
    | (4, 3) => (5, 2)
    | (5, 0) => (3, 1)
    | (5, 1) => (4, 0)
    | (5, 2) => (4, 3)
    | (5, 3) => (3, 2),
    by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The labels of the darts of `millerKnot` in its planar diagram code. -/
def millerLabel : millerKnot.Dart → ℕ := fun d : Fin 6 × ZMod 4 =>
  match d with
  | (0, 0) => 3
  | (0, 1) => 10
  | (0, 2) => 4
  | (0, 3) => 11
  | (1, 0) => 9
  | (1, 1) => 4
  | (1, 2) => 10
  | (1, 3) => 5
  | (2, 0) => 5
  | (2, 1) => 3
  | (2, 2) => 6
  | (2, 3) => 2
  | (3, 0) => 11
  | (3, 1) => 7
  | (3, 2) => 12
  | (3, 3) => 6
  | (4, 0) => 1
  | (4, 1) => 9
  | (4, 2) => 2
  | (4, 3) => 8
  | (5, 0) => 7
  | (5, 1) => 1
  | (5, 2) => 8
  | (5, 3) => 12

/-- The arcs of the code with six crossings are its twelve numbered edges: two darts are ends of
one arc exactly when they carry the same label. -/
theorem edgeOf_millerKnot_eq_iff : ∀ d d' : millerKnot.Dart,
    millerKnot.edgeOf d = millerKnot.edgeOf d' ↔
      millerLabel d = millerLabel d' := by
  decide

/-- The code with six crossings has twelve edges. -/
theorem card_edge_millerKnot : Fintype.card millerKnot.Edge = 12 := by decide

/-! ### Circles of a state -/

/-- The state of a diagram with the given bits at the crossings `0`, `1` and at the later ones. -/
def bits (D : PD) (a b c : Bool) : D.State :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

/-- Two darts give the same circle exactly when one is reached from the other by passing
alternately along arcs and along the smoothing arcs at the crossings. -/
theorem dartCircle_eq_iff_eqvGen (D : PD) (s : D.State) (d d' : D.Dart) :
    D.dartCircle s d = D.dartCircle s d' ↔
      Relation.EqvGen (fun x y => y = D.edge x ∨ y = D.smooth s x) d d' :=
  D.dartCircle_eq_iff_circleSetoid s d d'

/-- The two ends of an arc lie on the same circle of every state. -/
theorem dartCircle_edge_eq (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.edge d) = D.dartCircle s d :=
  D.dartCircle_edge s d

/-- The two darts joined by the smoothing at a crossing lie on the same circle. -/
theorem dartCircle_smooth_eq (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.smooth s d) = D.dartCircle s d :=
  D.dartCircle_smooth s d

/-- The two arcs of the smoothing at a crossing: when the first dart of the crossing lies on the
upper strand exactly if the crossing gets the `B`-smoothing, the darts `0`, `1` lie on one circle
and the darts `2`, `3` on one circle; otherwise the darts `0`, `3` and the darts `1`, `2` do. -/
theorem dartCircle_pairs (D : PD) (s : D.State) (c : D.Crossing) :
    (D.isOver (c, 0) = s c →
        D.dartCircle s (c, 1) = D.dartCircle s (c, 0) ∧
          D.dartCircle s (c, 3) = D.dartCircle s (c, 2)) ∧
      (D.isOver (c, 0) ≠ s c →
        D.dartCircle s (c, 3) = D.dartCircle s (c, 0) ∧
          D.dartCircle s (c, 1) = D.dartCircle s (c, 2)) := by
  have h02 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h1 := D.isOver_rot c 0
    have h2 := D.isOver_rot c (0 + 1)
    have e : ((0 : ZMod 4) + 1 + 1) = 2 := by decide
    rw [e, h1, Bool.not_not] at h2
    exact h2
  have e1 : ((0 : ZMod 4) + 1) = 1 := by decide
  have e2 : ((2 : ZMod 4) + 1) = 3 := by decide
  have e3 : ((0 : ZMod 4) - 1) = 3 := by decide
  have e4 : ((2 : ZMod 4) - 1) = 1 := by decide
  constructor
  · intro h
    have s0 : D.smooth s (c, 0) = (c, 1) := (if_pos h).trans (by rw [e1])
    have s2 : D.smooth s (c, 2) = (c, 3) := (if_pos (h02.trans h)).trans (by rw [e2])
    exact ⟨by rw [← s0, D.dartCircle_smooth], by rw [← s2, D.dartCircle_smooth]⟩
  · intro h
    have s0 : D.smooth s (c, 0) = (c, 3) := (if_neg h).trans (by rw [e3])
    have s2 : D.smooth s (c, 2) = (c, 1) :=
      (if_neg fun h' => h (h02.symm.trans h')).trans (by rw [e4])
    exact ⟨by rw [← s0, D.dartCircle_smooth], by rw [← s2, D.dartCircle_smooth]⟩

/-- The circles are the finest partition of the darts respected by the arcs and by the
smoothing: a quantity that does not change along arcs and along smoothing arcs is the same at
any two darts on one circle. -/
theorem eq_of_dartCircle_eq (D : PD) (s : D.State) {X : Type*} (f : D.Dart → X)
    (h1 : ∀ d, f (D.edge d) = f d) (h2 : ∀ d, f (D.smooth s d) = f d) {d d' : D.Dart}
    (h : D.dartCircle s d = D.dartCircle s d') : f d = f d' := by
  have h' := (dartCircle_eq_iff_eqvGen D s d d').1 h
  clear h
  induction h' with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact (h1 x).symm
    · exact (h2 x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- Every circle passes through a dart or is a component without crossings, and not both. -/
theorem circle_eq_dartCircle_xor_eq_loopCircle (D : PD) (s : D.State) (C : D.Circle s) :
    Xor (∃ d, C = D.dartCircle s d) (∃ l, C = D.loopCircle s l) := by
  rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact Or.inl ⟨⟨d, rfl⟩, fun ⟨l, hl⟩ => D.dartCircle_ne_loopCircle s d l hl⟩
  · exact Or.inr ⟨⟨l, rfl⟩, fun ⟨d, hd⟩ => D.dartCircle_ne_loopCircle s d l hd.symm⟩

/-- Different components without crossings are different circles. -/
theorem loopCircle_eq_iff (D : PD) (s : D.State) (l l' : Fin D.loops) :
    D.loopCircle s l = D.loopCircle s l' ↔ l = l' :=
  (D.loopCircle_injective s).eq_iff

/-- The naming of a circle by its first dart loses nothing: the circles of a state correspond to
the classes of darts under the relation generated by the arcs and the smoothing arcs, together
with the components without crossings, the circle through a dart going to the class of the dart
and the circle that is a component without crossings to that component. -/
theorem exists_equiv_quotient (D : PD) (s : D.State) :
    ∃ e : D.Circle s ≃ Quotient (StateCircles.circleSetoid D.edge (D.smooth s)) ⊕ Fin D.loops,
      (∀ d, e (D.dartCircle s d) = Sum.inl (Quotient.mk _ d)) ∧
        ∀ l, e (D.loopCircle s l) = Sum.inr l := by
  refine ⟨Equiv.sumCongr
    { toFun := fun d => Quotient.mk _ d.1
      invFun := Quotient.lift (fun d => ⟨D.circleRoot s d, D.isFirstOnCircle_circleRoot s d⟩)
        (fun _ _ h => Subtype.ext ((D.circleRoot_eq_iff s _ _).2 h))
      left_inv := fun d => Subtype.ext ((D.circleRoot_eq_self_iff s d.1).2 d.2)
      right_inv := fun q => Quotient.inductionOn q fun d =>
        Quotient.sound (Setoid.symm' _ (D.circleSetoid_circleRoot s d)) }
    (Equiv.refl _), fun d => ?_, fun l => rfl⟩
  exact congrArg Sum.inl (Quotient.sound (Setoid.symm' _ (D.circleSetoid_circleRoot s d)))

/-- The type of circles of a state has as many elements as the circle count of the state. -/
theorem card_circle (D : PD) (s : D.State) : Fintype.card (D.Circle s) = D.numCircles s := by
  obtain ⟨e, -, -⟩ := exists_equiv_quotient D s
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_sum, Nat.card_fin, D.numCircles_eq s]
  rfl

/-- The circle on which an arc lies is the circle through either of its ends. -/
theorem circleOf_edgeOf_eq (D : PD) (s : D.State) (d : D.Dart) :
    D.circleOf s (D.edgeOf d) = D.dartCircle s d :=
  rfl

/-- An arc that is a component without crossings lies on the circle that is this component. -/
theorem circleOf_inr (D : PD) (s : D.State) (l : Fin D.loops) :
    D.circleOf s (Sum.inr l) = D.loopCircle s l :=
  rfl

/-- Every circle of a state contains an arc. -/
theorem circleOf_surjective_of_state (D : PD) (s : D.State) :
    Function.Surjective (D.circleOf s) :=
  D.circleOf_surjective s

/-- For an alternating planar diagram with `n` crossings, the circles of the all-`A` state and of
the all-`B` state are together `n + 2 k` in number, where `k` counts the connected pieces of the
diagram and its components without crossings: they are the boundaries of the faces. -/
theorem card_circle_add_card_circle_of_isAlternating (D : PD) (halt : D.IsAlternating)
    (hP : D.IsPlanar) :
    Fintype.card (D.Circle fun _ => false) + Fintype.card (D.Circle fun _ => true) =
      D.numCrossings + 2 * (D.numPieces + D.loops) := by
  rw [card_circle, card_circle]
  exact halt.numCircles_add_numCircles hP

/-- A kink next to two round circles: the all-`A` state has the two circles of the kink and the
two round ones. -/
theorem card_circle_kink_two_loops :
    Fintype.card ((⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 2⟩ : PD).Circle fun _ => false) = 4 := by decide

/-- With two round circles added to a kink, those are circles apart from each other. -/
theorem card_edge_kink_two_loops :
    Fintype.card (⟨1, kinkEdge, kinkEdge_edge, kinkEdge_ne, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 2⟩ : PD).Edge = 4 := by decide

/-- The round circle is the one circle of its only state. -/
theorem card_circle_unknot : Fintype.card (unknot.Circle fun _ => false) = 1 := by decide

/-- The crossingless diagram of the unlink with three components has three circles. -/
theorem card_circle_unlink : Fintype.card ((unlink 3).Circle fun _ => true) = 3 := by decide

/-- The empty diagram has no circle. -/
theorem card_circle_empty : Fintype.card (Example.empty.Circle fun _ => true) = 0 := by decide

/-- The `A`-smoothing of the positive curl has two circles. -/
theorem card_circle_kink_A : Fintype.card (kink.Circle fun _ => false) = 2 := by decide

/-- The `B`-smoothing of the positive curl has one circle. -/
theorem card_circle_kink_B : Fintype.card (kink.Circle fun _ => true) = 1 := by decide

/-- The `A`-smoothing of the negative curl has one circle. -/
theorem card_circle_kinkNeg_A : Fintype.card (kinkNeg.Circle fun _ => false) = 1 := by decide

/-- The `B`-smoothing of the negative curl has two circles. -/
theorem card_circle_kinkNeg_B : Fintype.card (kinkNeg.Circle fun _ => true) = 2 := by decide

/-- In the `A`-smoothing of the positive curl the two strands at the crossing lie on different
circles. -/
theorem dartCircle_kink_A_ne :
    kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4)) ≠
      kink.dartCircle (fun _ => false) ((0 : Fin 1), (2 : ZMod 4)) := by
  decide

/-- In the `B`-smoothing of the positive curl all four darts lie on one circle. -/
theorem dartCircle_kink_B_eq : ∀ d d' : kink.Dart,
    kink.dartCircle (fun _ => true) d = kink.dartCircle (fun _ => true) d' := by
  decide

/-- The naming of the circles on an example: the two circles of the `A`-smoothing of the positive
curl are named by the darts `0` and `2` of the crossing, the first darts on them. -/
theorem isFirstOnCircle_kink_A : ∀ d : kink.Dart,
    kink.IsFirstOnCircle (fun _ => false) d ↔ d.2 = 0 ∨ d.2 = 2 := by
  decide

/-- The one circle of the `B`-smoothing of the positive curl is named by the dart `0`. -/
theorem isFirstOnCircle_kink_B : ∀ d : kink.Dart,
    kink.IsFirstOnCircle (fun _ => true) d ↔ d.2 = 0 := by
  decide

/-- The circles of the four states of the Hopf diagram number `2`, `1`, `1`, `2`. -/
theorem card_circle_hopf :
    Fintype.card (hopf.Circle (bits _ false false false)) = 2 ∧
      Fintype.card (hopf.Circle (bits _ true false false)) = 1 ∧
      Fintype.card (hopf.Circle (bits _ false true true)) = 1 ∧
      Fintype.card (hopf.Circle (bits _ true true true)) = 2 := by
  decide

/-- The cube of smoothings of the right-handed trefoil: the smoothing at the vertex of height `0`
consists of two cycles, those at the vertices of height `1` of one, those at the vertices of
height `2` of two, and the smoothing at the vertex of height `3` of three. -/
theorem card_circle_trefoilRight :
    Fintype.card (trefoilRight.Circle (bits _ false false false)) = 2 ∧
      Fintype.card (trefoilRight.Circle (bits _ true false false)) = 1 ∧
      Fintype.card (trefoilRight.Circle (bits _ false true false)) = 1 ∧
      Fintype.card (trefoilRight.Circle (bits _ false false true)) = 1 ∧
      Fintype.card (trefoilRight.Circle (bits _ true true false)) = 2 ∧
      Fintype.card (trefoilRight.Circle (bits _ true false true)) = 2 ∧
      Fintype.card (trefoilRight.Circle (bits _ false true true)) = 2 ∧
      Fintype.card (trefoilRight.Circle (bits _ true true true)) = 3 := by
  decide

/-- The left-handed trefoil has three circles in its all-`A` state and two in its all-`B`
state. -/
theorem card_circle_trefoilLeft :
    Fintype.card (trefoilLeft.Circle (bits _ false false false)) = 3 ∧
      Fintype.card (trefoilLeft.Circle (bits _ true false false)) = 2 ∧
      Fintype.card (trefoilLeft.Circle (bits _ true true false)) = 1 ∧
      Fintype.card (trefoilLeft.Circle (bits _ true true true)) = 2 := by
  decide

/-- The figure-eight diagram has three circles in its all-`A` state and three in its all-`B`
state. -/
theorem card_circle_figureEight :
    Fintype.card (figureEight.Circle fun _ => false) = 3 ∧
      Fintype.card (figureEight.Circle fun _ => true) = 3 := by
  decide

/-- In the all-`A` state of the left-handed trefoil the two arcs of the smoothing at a crossing
lie on different circles, so changing that crossing to the `B`-smoothing merges two circles. -/
theorem dartCircle_trefoilLeft_ne :
    trefoilLeft.dartCircle (bits _ false false false) ((0 : Fin 3), (0 : ZMod 4)) ≠
      trefoilLeft.dartCircle (bits _ false false false) ((0 : Fin 3), (2 : ZMod 4)) := by
  decide

/-- In a state of the left-handed trefoil with two `B`-smoothings the two arcs of the smoothing
at the remaining crossing lie on one circle, so changing that crossing splits a circle. -/
theorem dartCircle_trefoilLeft_eq :
    trefoilLeft.dartCircle (bits _ true true false) ((2 : Fin 3), (0 : ZMod 4)) =
      trefoilLeft.dartCircle (bits _ true true false) ((2 : Fin 3), (2 : ZMod 4)) := by
  decide

/-- A circle is named by a dart of the earliest crossing that it passes through, so the first
crossing names the circles of the Hopf diagram, each of which passes through both. -/
theorem crossing_le_of_isFirstOnCircle : ∀ (D : PD) (s : D.State) (d d' : D.Dart),
    D.IsFirstOnCircle s d → D.dartCircle s d = D.dartCircle s d' → d.1.val ≤ d'.1.val := by
  intro D s d d' h hd
  have h1 : D.dartRank d ≤ D.dartRank d' :=
    h.2 ⟨d', (D.dartCircle_eq_iff_circleSetoid s d d').1 hd, rfl⟩
  have h2 := ZMod.val_lt d.2
  have h3 := ZMod.val_lt d'.2
  simp only [dartRank] at h1
  omega

/-- A labelling of the circles of a state can be evaluated at the circle through any dart: on the
Hopf diagram, a labelling of the two circles of the all-`A` state takes at every dart the value at
the circle through the dart `0` or the value at the circle through the dart `2` of the first
crossing. -/
theorem label_dartCircle_hopf : ∀ (f : hopf.Circle (fun _ => false) → Bool) (d : hopf.Dart),
    f (hopf.dartCircle _ d) = f (hopf.dartCircle _ ((0 : Fin 2), (0 : ZMod 4))) ∨
      f (hopf.dartCircle _ d) = f (hopf.dartCircle _ ((0 : Fin 2), (2 : ZMod 4))) := by
  decide

/-- The cube of smoothings of the trefoil with the code `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`: the
numbers of cycles at the vertices `000`; `100`, `010`, `001`; `110`, `101`, `011`; `111` are
`2`; `1`, `1`, `1`; `2`, `2`, `2`; `3`. -/
theorem card_circle_bnTrefoil :
    Fintype.card (bnTrefoil.Circle (bits _ false false false)) = 2 ∧
      Fintype.card (bnTrefoil.Circle (bits _ true false false)) = 1 ∧
      Fintype.card (bnTrefoil.Circle (bits _ false true false)) = 1 ∧
      Fintype.card (bnTrefoil.Circle (bits _ false false true)) = 1 ∧
      Fintype.card (bnTrefoil.Circle (bits _ true true false)) = 2 ∧
      Fintype.card (bnTrefoil.Circle (bits _ true false true)) = 2 ∧
      Fintype.card (bnTrefoil.Circle (bits _ false true true)) = 2 ∧
      Fintype.card (bnTrefoil.Circle (bits _ true true true)) = 3 := by
  decide

/-- The two cycles of the smoothing `011` of the trefoil with the code
`X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`, which a naming of the cycles by their least edges calls `1`
and `3`: the darts labelled `3` and `6` lie on the cycle through the edge `3`, and the darts
labelled `1`, `2`, `4` and `5` on the cycle through the edge `1`. -/
theorem dartCircle_bnTrefoil_011 :
    (∀ d : bnTrefoil.Dart,
      bnTrefoil.dartCircle (bits _ false true true) d =
          bnTrefoil.dartCircle (bits _ false true true) ((0 : Fin 3), (0 : ZMod 4)) ↔
        bnLabel d ≠ 3 ∧ bnLabel d ≠ 6) ∧
      ∀ d : bnTrefoil.Dart,
        bnTrefoil.dartCircle (bits _ false true true) d =
            bnTrefoil.dartCircle (bits _ false true true) ((1 : Fin 3), (1 : ZMod 4)) ↔
          bnLabel d = 3 ∨ bnLabel d = 6 := by
  decide

open LaurentPolynomial in
/-- The Kauffman bracket as the sum over the states: a state with `k` circles contributes
`(-A² - A⁻²) ^ k`, times `A` to the number of `A`-smoothings minus the number of
`B`-smoothings. -/
theorem kauffmanBracket_eq_sum_card_circle (D : PD) :
    LinkPoly.kauffmanBracket D = ∑ s : D.State,
      T ((Finset.univ.filter fun c => s c = false).card : ℤ) *
        T (-((Finset.univ.filter fun c => s c = true).card : ℤ)) *
        (-T 2 - T (-2)) ^ Fintype.card (D.Circle s) := by
  rw [LinkPoly.kauffmanBracket, LinkPoly.bracketAt]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [card_circle, LinkPoly.inv_unit_T, IsUnit.unit_spec, T_pow, T_pow, T_pow, T_pow]
  congr 2 <;> simp

open LaurentPolynomial in
/-- The Kauffman bracket in the variable `q` as the sum over the vertices of the cube of
smoothings: a smoothing with `k` cycles at a vertex of height `r` contributes
`(-1) ^ r * q ^ r * (q + q⁻¹) ^ k`. -/
theorem qBracket_eq_sum_card_circle (D : PD) :
    LinkPoly.qBracket D = ∑ s : D.State,
      (-T 1) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ Fintype.card (D.Circle s) := by
  rw [LinkPoly.qBracket, LinkPoly.qBracketAt]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [card_circle, LinkPoly.inv_unit_T, IsUnit.unit_spec]

/-! ### Changing the smoothing at one crossing -/

/-- **Two cycles merge into one.** Let two states differ at exactly one crossing `c`.  Their
numbers of circles differ by at most one; and when the two arcs of the smoothing of the first state
at `c`, the arc through the dart `0` and the arc through the dart `2`, lie on different circles of
that state, the second state has one circle less: changing the smoothing at `c` merges these two
circles into one.  When the two arcs lie on one circle, the second state has one circle more
(`dartCircle_update_ne_of_eq`). -/
theorem card_circle_update (D : PD) (s : D.State) (c : D.Crossing) :
    Fintype.card (D.Circle (Function.update s c (!s c))) ≤ Fintype.card (D.Circle s) + 1 ∧
      Fintype.card (D.Circle s) ≤ Fintype.card (D.Circle (Function.update s c (!s c))) + 1 ∧
      (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) →
        Fintype.card (D.Circle (Function.update s c (!s c))) + 1 = Fintype.card (D.Circle s)) := by
  -- the smoothing of a state `t` uses the smoothing `!s c` where `t` has that value
  have key : ∀ t : D.State, D.smooth t =
      StateCircles.statePairing (D.smooth fun _ => !s c) (D.smooth fun _ => s c)
        (Prod.fst : D.Dart → D.Crossing) (Finset.univ.filter fun c' => t c' = !s c) := by
    intro t
    funext d
    obtain ⟨c', i⟩ := d
    unfold StateCircles.statePairing
    by_cases h : t c' = !s c
    · have hm : (c', i).1 ∈ Finset.univ.filter fun c' => t c' = !s c := by simpa using h
      rw [if_pos hm, smooth_apply, smooth_apply, h]
    · have hm : (c', i).1 ∉ Finset.univ.filter fun c' => t c' = !s c := by simpa using h
      have h' : t c' = s c := by
        cases ht : t c' <;> cases hs : s c <;> simp_all
      rw [if_neg hm, smooth_apply, smooth_apply, h']
  have hP : StateCircles.IsSmoothingPair D.edge (D.smooth fun _ => !s c) (D.smooth fun _ => s c)
      (Prod.fst : D.Dart → D.Crossing) := by
    cases s c
    · exact D.isSmoothingPair.symm
    · exact D.isSmoothingPair
  have hc : c ∉ Finset.univ.filter fun c' => s c' = !s c := by simp
  have hT : (Finset.univ.filter fun c' => Function.update s c (!s c) c' = !s c) =
      insert c (Finset.univ.filter fun c' => s c' = !s c) := by
    ext c'
    by_cases h : c' = c
    · subst h
      simp
    · simp [h]
  have e1 := key s
  have e2 := key (Function.update s c (!s c))
  rw [hT] at e2
  obtain ⟨h1, h2, h3⟩ := hP.switch hc (d := ((c, 0) : D.Dart)) rfl
  rw [← e1, ← e2] at h1 h2 h3
  rw [card_circle, card_circle, D.numCircles_eq, D.numCircles_eq]
  refine ⟨by omega, by omega, fun hne => ?_⟩
  have h4 := h3 ?_
  · omega
  · -- the dart that the other smoothing joins to the dart `0` lies on the arc through the dart `2`
    intro hrel
    refine hne ((D.dartCircle_eq_iff_circleSetoid s _ _).2 (Setoid.trans' _ hrel ?_))
    have h5 := StateCircles.circleSetoid_apply_right D.edge (D.smooth s)
      (D.smooth (fun _ => !s c) (c, 0))
    have h6 : D.smooth s (D.smooth (fun _ => !s c) (c, 0)) = (c, 2) := by
      have h7 : D.smooth s (D.smooth (fun _ => !s c) (c, 0)) =
          D.smooth (fun _ => s c) (D.smooth (fun _ => !s c) (c, 0)) := by
        rw [smooth_apply D (fun _ => !s c) c 0, smooth_apply, smooth_apply]
      rw [h7]
      cases hs : s c
      · exact (D.smooth_false_smooth_true (c, 0)).trans (Prod.ext rfl (zero_add 2))
      · exact (D.smooth_true_smooth_false (c, 0)).trans (Prod.ext rfl (zero_add 2))
    rw [h6] at h5
    exact h5

/-- **One cycle splits in two.** Let two states differ at exactly one crossing `c`.  When the two
arcs of the smoothing of the second state at `c` lie on different circles of that state, the second
state has one circle more than the first: changing the smoothing at `c` splits one circle in
two. -/
theorem card_circle_update_of_ne (D : PD) (s : D.State) (c : D.Crossing)
    (h : D.dartCircle (Function.update s c (!s c)) (c, 0) ≠
      D.dartCircle (Function.update s c (!s c)) (c, 2)) :
    Fintype.card (D.Circle (Function.update s c (!s c))) = Fintype.card (D.Circle s) + 1 := by
  have h1 := (card_circle_update D (Function.update s c (!s c)) c).2.2 h
  have e : Function.update (Function.update s c (!s c)) c
      (!Function.update s c (!s c) c) = s := by
    funext c'
    by_cases hc : c' = c
    · subst hc
      simp
    · simp [Function.update_of_ne hc]
  rw [e] at h1
  exact h1.symm

/-- **Merge or split, never one cycle into one.** Let two states differ at exactly one crossing
`c`.  When the two arcs of the smoothing of the first state at `c` lie on one circle of that state,
the two arcs of the smoothing of the second state at `c` lie on different circles of the second
state, which has one circle more than the first: changing the smoothing at `c` splits the circle
in two.  With `card_circle_update`, the numbers of circles of the two states differ by exactly
one.  This uses that a diagram is drawn in the plane: on a torus a change of one smoothing can
turn one circle into one circle. -/
theorem dartCircle_update_ne_of_eq (D : PD) (s : D.State) (c : D.Crossing)
    (h : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) :
    D.dartCircle (Function.update s c (!s c)) (c, 0) ≠
        D.dartCircle (Function.update s c (!s c)) (c, 2) ∧
      Fintype.card (D.Circle (Function.update s c (!s c))) = Fintype.card (D.Circle s) + 1 := by
  have hne : D.dartCircle (Function.update s c (!s c)) (c, 0) ≠
      D.dartCircle (Function.update s c (!s c)) (c, 2) := by
    cases hs : s c with
    | false =>
      rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨h1, -, -⟩ | ⟨-, h2, -⟩
      · exact absurd h h1
      · exact h2
    | true =>
      have hs' : Function.update s c false c = false := Function.update_self c false s
      have e : Function.update (Function.update s c false) c true = s := by
        rw [Function.update_idem, ← hs, Function.update_eq_self]
      rcases D.isPlanar.circleOf_merge_or_split (Function.update s c false) c hs' with
        ⟨h1, -, -⟩ | ⟨-, h2, -⟩
      · exact h1
      · rw [e] at h2
        exact absurd h h2
  exact ⟨hne, card_circle_update_of_ne D s c hne⟩

/-- Three edges of the cube of smoothings of the trefoil with the code
`X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`, along which the smoothing at the second crossing changes.
The edge `0⋆1` begins with a single cycle and ends with two cycles: at the vertex `001` the two
arcs of the smoothing at that crossing lie on one cycle, and at the vertex `011` on the two
different cycles, so that one cycle splits in two.  Along the edge `0⋆0` two cycles merge into
one: at the vertex `000` the two arcs lie on different cycles, and at the vertex `010` on one.
Along the edge `1⋆1` one cycle splits in two: at the vertex `101` the two arcs lie on one cycle,
and at the vertex `111` on different ones. -/
theorem dartCircle_bnTrefoil_edges :
    (bnTrefoil.dartCircle (bits _ false false true) ((1 : Fin 3), (0 : ZMod 4)) =
          bnTrefoil.dartCircle (bits _ false false true) ((1 : Fin 3), (2 : ZMod 4)) ∧
        bnTrefoil.dartCircle (bits _ false true true) ((1 : Fin 3), (0 : ZMod 4)) ≠
          bnTrefoil.dartCircle (bits _ false true true) ((1 : Fin 3), (2 : ZMod 4))) ∧
      (bnTrefoil.dartCircle (bits _ false false false) ((1 : Fin 3), (0 : ZMod 4)) ≠
          bnTrefoil.dartCircle (bits _ false false false) ((1 : Fin 3), (2 : ZMod 4)) ∧
        bnTrefoil.dartCircle (bits _ false true false) ((1 : Fin 3), (0 : ZMod 4)) =
          bnTrefoil.dartCircle (bits _ false true false) ((1 : Fin 3), (2 : ZMod 4))) ∧
      (bnTrefoil.dartCircle (bits _ true false true) ((1 : Fin 3), (0 : ZMod 4)) =
          bnTrefoil.dartCircle (bits _ true false true) ((1 : Fin 3), (2 : ZMod 4)) ∧
        bnTrefoil.dartCircle (bits _ true true true) ((1 : Fin 3), (0 : ZMod 4)) ≠
          bnTrefoil.dartCircle (bits _ true true true) ((1 : Fin 3), (2 : ZMod 4))) := by
  decide

end CircleSanity

end PD

end Diagram
