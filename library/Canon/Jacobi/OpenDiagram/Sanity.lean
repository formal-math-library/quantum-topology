import Canon.Jacobi.OpenDiagram
import Canon.Jacobi.Operations.Sanity

/-!
# Tests of `Jacobi.OpenDiagram`

The valences of the vertices, the handshake count, the condition on components in terms of
half-edges, the smallest open diagrams (the empty one, the strut, the tripod, a diagram with a
loop and one with a double edge), disjoint unions, graphs that are not open diagrams (the theta
graph, and the theta graph next to a tripod), and the comparison with the diagrams on a skeleton
made of one interval.
-/

namespace Jacobi

namespace OpenDiagram

open Diagram

variable {V L W M : Type*}

/-- Every vertex of an open diagram, an internal vertex or a leg, lies in the component of a
leg. -/
theorem exists_linked_leg (D : OpenDiagram V L) (a : V ⊕ L) :
    ∃ l : L, D.toDiagram.Linked a (Sum.inr l) := by
  rcases a with v | l
  · exact D.linked_leg v
  · exact ⟨l, Linked.refl _ _⟩

/-- An open diagram without legs has no internal vertex: it is empty. -/
theorem isEmpty_of_isEmpty_legs [IsEmpty L] (D : OpenDiagram V L) : IsEmpty V :=
  ⟨fun v => isEmptyElim (D.linked_leg v).choose⟩

/-- The vertices of an open diagram, internal vertices and legs together, are finite and even
in number; half their number is the degree of the diagram. -/
theorem even_natCard_vertices (D : OpenDiagram V L) : Even (Nat.card V + Nat.card L) :=
  DiagramSanity.even_natCard_vertices D.toDiagram

/-- An internal vertex has valence three: exactly three half-edges sit at it. -/
theorem natCard_halfEdge_internal (v : V) :
    Nat.card {x : HalfEdge V L // vertexOf x = Sum.inl v} = 3 := by
  have e : {x : HalfEdge V L // vertexOf x = Sum.inl v} ≃ Fin 3 :=
    { toFun := fun x =>
        match x with
        | ⟨Sum.inl (_, i), _⟩ => i
        | ⟨Sum.inr _, h⟩ => absurd h (by simp [vertexOf])
      invFun := fun i => ⟨Sum.inl (v, i), rfl⟩
      left_inv := by
        rintro ⟨⟨w, i⟩ | l, h⟩
        · have hw : w = v := Sum.inl_injective h
          subst hw
          rfl
        · exact absurd h (by simp [vertexOf])
      right_inv := fun i => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A leg has valence one: exactly one half-edge sits at it. -/
theorem natCard_halfEdge_leg (l : L) :
    Nat.card {x : HalfEdge V L // vertexOf x = Sum.inr l} = 1 := by
  have e : {x : HalfEdge V L // vertexOf x = Sum.inr l} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨Sum.inr l, rfl⟩
      left_inv := by
        rintro ⟨⟨w, i⟩ | m, h⟩
        · exact absurd h (by simp [vertexOf])
        · have hm : m = l := Sum.inr_injective h
          subst hm
          rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

section HalfEdges

/-- Two half-edges at one vertex are joined through that vertex. -/
theorem adjacent_of_vertexOf_eq (D : Diagram V L) {x y : HalfEdge V L}
    (h : vertexOf x = vertexOf y) : Relation.ReflTransGen (DiagramSanity.Adjacent D) x y := by
  rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m
  · have hw : v = w := Sum.inl_injective h
    subst hw
    exact Relation.ReflTransGen.single (Or.inr ⟨v, i, j, rfl, rfl⟩)
  · exact absurd h (by simp [vertexOf])
  · exact absurd h (by simp [vertexOf])
  · have hm : l = m := Sum.inr_injective h
    subst hm
    exact Relation.ReflTransGen.refl

/-- A chain of edges between two vertices gives a chain of half-edges, through edges and through
trivalent vertices, between any half-edges at these vertices. -/
theorem adjacent_of_linked (D : Diagram V L) {a b : V ⊕ L} (h : D.Linked a b) :
    ∀ x y : HalfEdge V L, vertexOf x = a → vertexOf y = b →
      Relation.ReflTransGen (DiagramSanity.Adjacent D) x y := by
  induction h with
  | refl => exact fun x y hx hy => adjacent_of_vertexOf_eq D (hx.trans hy.symm)
  | tail _ hbc ih =>
    obtain ⟨z, hz, hz'⟩ := hbc
    intro x y hx hy
    exact ((ih x z hx hz).tail (Or.inl rfl)).trans (adjacent_of_vertexOf_eq D (hz'.trans hy.symm))

/-- A chain of half-edges, through edges and through trivalent vertices, gives a chain of edges
between the vertices at its ends. -/
theorem linked_of_adjacent (D : Diagram V L) {x y : HalfEdge V L}
    (h : Relation.ReflTransGen (DiagramSanity.Adjacent D) x y) :
    D.Linked (vertexOf x) (vertexOf y) := by
  induction h with
  | refl => exact Linked.refl _ _
  | tail _ hbc ih =>
    rcases hbc with hbc | ⟨v, i, j, rfl, rfl⟩
    · subst hbc
      exact ih.trans (D.linked_pair _)
    · exact ih

/-- The open diagrams are the uni-trivalent graphs in which a leg is reached from every
half-edge, along edges and through trivalent vertices. -/
theorem exists_toDiagram_eq_iff (D : Diagram V L) :
    (∃ D' : OpenDiagram V L, D'.toDiagram = D) ↔ DiagramSanity.HasLegInEveryComponent D := by
  constructor
  · rintro ⟨D', rfl⟩ x
    obtain ⟨l, hl⟩ := D'.exists_linked_leg (vertexOf x)
    exact ⟨l, adjacent_of_linked _ hl x (Sum.inr l) rfl rfl⟩
  · intro h
    refine ⟨⟨D, fun v => ?_⟩, rfl⟩
    obtain ⟨l, hl⟩ := h (Sum.inl (v, 0))
    exact ⟨l, linked_of_adjacent D hl⟩

end HalfEdges

section Examples

/-- The empty diagram is an open diagram. -/
def empty : OpenDiagram Empty Empty where
  pair := Equiv.refl _
  pair_pair _ := rfl
  pair_ne x := by
    rcases x with ⟨v, -⟩ | l
    · exact v.elim
    · exact l.elim
  linked_leg v := v.elim

/-- The strut, one edge joining two legs, is an open diagram without internal vertices. -/
def strut : OpenDiagram Empty (Fin 2) :=
  ⟨DiagramSanity.strut, fun v => v.elim⟩

/-- There is an open diagram with two legs and no internal vertex. -/
theorem nonempty_two_legs : Nonempty (OpenDiagram Empty (Fin 2)) :=
  ⟨strut⟩

/-- The tripod, one internal vertex joined to three legs, is an open diagram. -/
def tripod : OpenDiagram (Fin 1) (Fin 3) :=
  ⟨Diagram.tripod, fun v => ⟨0, by
    have h := Diagram.tripod.linked_pair (Sum.inl (v, 0))
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    exact h⟩⟩

/-- The lollipop, an internal vertex with a loop and an edge to a leg, is an open diagram: an
edge may have both ends at one vertex. -/
def lollipop : OpenDiagram (Fin 1) (Fin 1) :=
  ⟨DiagramSanity.lollipop, fun v => ⟨0, Relation.ReflTransGen.single
    ⟨Sum.inl (0, 0), by rw [Subsingleton.elim v 0]; rfl, by decide⟩⟩⟩

/-- In the lollipop two half-edges of the internal vertex form an edge. -/
theorem lollipop_loop : lollipop.pair (Sum.inl (0, 1)) = Sum.inl (0, 2) :=
  DiagramSanity.lollipop_loop

/-- The graph with two trivalent vertices joined by two edges, each carrying one leg. -/
def doubleEdgeGraph : Diagram (Fin 2) (Fin 2) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) *
    Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 1)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 0) *
    Equiv.swap (Sum.inl (1, 2)) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- Two internal vertices joined by two edges, each carrying one leg, form an open diagram:
several edges may join the same two vertices. -/
def doubleEdge : OpenDiagram (Fin 2) (Fin 2) :=
  ⟨doubleEdgeGraph, fun v => ⟨v, Relation.ReflTransGen.single
    ⟨Sum.inl (v, 2), rfl, by revert v; decide⟩⟩⟩

/-- In this diagram two different edges join the two internal vertices. -/
theorem doubleEdge_pair :
    doubleEdge.pair (Sum.inl (0, 0)) = Sum.inl (1, 0) ∧
      doubleEdge.pair (Sum.inl (0, 1)) = Sum.inl (1, 1) := by
  decide

/-- The disjoint union of two open diagrams is an open diagram. -/
def sum (D : OpenDiagram V L) (E : OpenDiagram W M) : OpenDiagram (V ⊕ W) (L ⊕ M) :=
  ⟨D.toDiagram.sum E.toDiagram, by
    rintro (v | w)
    · obtain ⟨l, hl⟩ := D.linked_leg v
      exact ⟨Sum.inl l, Linked.sum_inl E.toDiagram hl⟩
    · obtain ⟨m, hm⟩ := E.linked_leg w
      exact ⟨Sum.inr m, Linked.sum_inr D.toDiagram hm⟩⟩

/-- An open diagram need not be connected: two tripods side by side form an open diagram whose
graph is not connected. -/
theorem not_connected_tripod_sum_tripod : ¬ (tripod.sum tripod).toDiagram.Connected :=
  OperationsSanity.not_connected_sum _ _

end Examples

section NonExamples

/-- The theta graph, two trivalent vertices joined by three edges, is not an open diagram: it
has no leg. -/
theorem not_exists_toDiagram_eq_theta :
    ¬ ∃ D : OpenDiagram (Fin 2) Empty, D.toDiagram = Diagram.theta := by
  rintro ⟨D, -⟩
  exact (isEmpty_of_isEmpty_legs D).false 0

/-- A tripod next to a theta graph is not an open diagram, although it has legs: the component
of the theta graph has none. -/
theorem not_exists_toDiagram_eq_tripod_sum_theta :
    ¬ ∃ D : OpenDiagram (Fin 1 ⊕ Fin 2) (Fin 3 ⊕ Empty),
      D.toDiagram = Diagram.tripod.sum Diagram.theta := by
  rintro ⟨D, hD⟩
  obtain ⟨l, hl⟩ := D.linked_leg (Sum.inr 0)
  rw [hD] at hl
  have h := OperationsSanity.linked_sum_isLeft _ _ hl
  rcases l with l | l
  · simp at h
  · exact l.elim

end NonExamples

section Skeleton

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- The graph of a Jacobi diagram on a skeleton, with the places of its legs on the skeleton
forgotten, is an open diagram. -/
def ofTangleDiagram {S : Type} (D : TangleDiagram S) : OpenDiagram D.V D.L :=
  ⟨D.graph, D.linked_leg⟩

/-- An open diagram whose legs are listed in some order is a Jacobi diagram on a skeleton made
of one interval, on which the legs are placed in that order. -/
def toTangleDiagram (D : OpenDiagram V L) (legs : List L) (hnd : legs.Nodup)
    (hall : ∀ l, l ∈ legs) : TangleDiagram Unit where
  V := V
  L := L
  graph := D.toDiagram
  legs _ := legs
  legs_nodup _ := hnd
  legs_disjoint s t h := absurd (Subsingleton.elim s t) h
  legs_cover l := ⟨(), hall l⟩
  linked_leg := D.linked_leg

/-- Placing the legs of an open diagram on an interval and forgetting their places gives the
diagram back. -/
theorem ofTangleDiagram_toTangleDiagram (D : OpenDiagram V L) (legs : List L) (hnd : legs.Nodup)
    (hall : ∀ l, l ∈ legs) : ofTangleDiagram (D.toTangleDiagram legs hnd hall) = D :=
  rfl

/-- The number of vertices of an open diagram is twice the degree of the diagram on an interval
that it gives. -/
theorem two_mul_degree_toTangleDiagram (D : OpenDiagram V L) (legs : List L) (hnd : legs.Nodup)
    (hall : ∀ l, l ∈ legs) :
    2 * (D.toTangleDiagram legs hnd hall).degree = Fintype.card V + Fintype.card L :=
  Nat.two_mul_div_two_of_even (DiagramSanity.even_card_vertices D.toDiagram)

/-- The tripod has degree two and the strut has degree one. -/
theorem degree_tripod_strut :
    (tripod.toTangleDiagram [0, 1, 2] (by decide) (by decide)).degree = 2 ∧
      (strut.toTangleDiagram [0, 1] (by decide) (by decide)).degree = 1 :=
  ⟨rfl, rfl⟩

end Skeleton

end OpenDiagram

end Jacobi
