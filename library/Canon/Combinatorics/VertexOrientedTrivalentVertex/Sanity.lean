import Canon.Combinatorics.VertexOrientedTrivalentVertex
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for vertex-oriented trivalent vertices

* Graphs by edge-ends: an edge has two ends, so that a finite graph has an even number of
  edge-ends and no graph has a single one; the theta graph, the lollipop graph (a loop with a
  stem), and the graph of a simple graph of Mathlib, whose edge-ends are its darts.
* The successor map of a vertex-oriented trivalent vertex has order three and runs through the
  three edge-ends at the vertex: they are `h`, `next h`, `next (next h)`.
* A listing of the three edge-ends at a vertex gives a vertex-orientation, which does not change
  when the listing is started from another edge-end, and is reversed when the listing is.
* A vertex of degree three has exactly two vertex-orientations, each the reverse of the other;
  a vertex of another degree has none.
* The two orientations of a vertex of the theta graph; the trivalent vertex of the lollipop
  graph, where a loop contributes two of the three edge-ends; the vertices of the complete graph
  on four vertices.
-/

namespace EdgeEndGraph

universe u v

section general

variable {V : Type u} {H : Type v} (G : EdgeEndGraph V H)

/-- Passing to the other end of an edge is an involution of the edge-ends. -/
theorem flip_involutive : Function.Involutive G.flip :=
  G.flip_flip

/-- An edge has exactly two ends. -/
theorem ncard_pair_flip (h : H) : ({h, G.flip h} : Set H).ncard = 2 :=
  Set.ncard_pair (G.flip_ne h).symm

/-- A single edge-end does not make a graph: every edge has two different ends. -/
theorem isEmpty_of_subsingleton [Nonempty H] [Subsingleton H] : IsEmpty (EdgeEndGraph V H) :=
  ⟨fun G => (G.flip_ne (Classical.arbitrary H)) (Subsingleton.elim _ _)⟩

include G in
/-- The edge-ends of a finite graph come in pairs: their number is even. -/
theorem even_card [Finite H] : Even (Nat.card H) := by
  classical
  have := Fintype.ofFinite H
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : Function.End H := G.flip
  have hf : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    exact funext G.flip_flip
  have hfix : IsEmpty (Function.fixedPoints f) := ⟨fun h => G.flip_ne h.1 h.2⟩
  have h := Equiv.Perm.card_fixedPoints_modEq hf
  rw [Fintype.card_eq_zero (α := Function.fixedPoints f)] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.even_iff.2 h

/-- A fixed-point-free permutation of a set of three elements is a cyclic permutation: it has
order three and runs through all three elements. -/
theorem perm_of_card_three {α : Type*} (hα : Nat.card α = 3) (σ : Equiv.Perm α)
    (hσ : ∀ a, σ a ≠ a) (a b : α) :
    σ (σ (σ a)) = a ∧ σ (σ a) ≠ a ∧ (b = a ∨ b = σ a ∨ b = σ (σ a)) := by
  let e : α ≃ Fin 3 := (Nat.equivFinOfCardPos (by omega)).trans (finCongr hα)
  have key : ∀ τ : Equiv.Perm (Fin 3), (∀ i, τ i ≠ i) → ∀ i j,
      τ (τ (τ i)) = i ∧ τ (τ i) ≠ i ∧ (j = i ∨ j = τ i ∨ j = τ (τ i)) := by decide
  have h := key (e.symm.trans (σ.trans e))
    (fun i hi => hσ (e.symm i) (e.injective (by simpa using hi))) (e a) (e b)
  simpa using h

variable {G}

/-- The successor map has order three. -/
theorem VertexOrientedTrivalentVertex.next_next_next (o : G.VertexOrientedTrivalentVertex)
    (h : G.EndsAt o.vertex) : o.next (o.next (o.next h)) = h :=
  (perm_of_card_three o.card_endsAt o.next o.next_ne h h).1

/-- The successor of the successor of an edge-end is not that edge-end. -/
theorem VertexOrientedTrivalentVertex.next_next_ne (o : G.VertexOrientedTrivalentVertex)
    (h : G.EndsAt o.vertex) : o.next (o.next h) ≠ h :=
  (perm_of_card_three o.card_endsAt o.next o.next_ne h h).2.1

/-- The three edge-ends at the vertex are `h`, its successor, and the successor of its
successor: the successor map runs once around the vertex. -/
theorem VertexOrientedTrivalentVertex.eq_or_eq_next (o : G.VertexOrientedTrivalentVertex)
    (h k : G.EndsAt o.vertex) : k = h ∨ k = o.next h ∨ k = o.next (o.next h) :=
  (perm_of_card_three o.card_endsAt o.next o.next_ne h k).2.2

/-- The reverse vertex-orientation: the same vertex with the opposite cyclic ordering. -/
def VertexOrientedTrivalentVertex.reverse (o : G.VertexOrientedTrivalentVertex) :
    G.VertexOrientedTrivalentVertex where
  vertex := o.vertex
  card_endsAt := o.card_endsAt
  next := o.next.symm
  next_ne h e := o.next_ne h (by rw [Equiv.symm_apply_eq] at e; exact e.symm)

/-- In the reverse orientation the successor of an edge-end is its former predecessor, which is
the successor of its successor. -/
theorem VertexOrientedTrivalentVertex.reverse_next (o : G.VertexOrientedTrivalentVertex)
    (h : G.EndsAt o.vertex) : o.reverse.next h = o.next (o.next h) :=
  (Equiv.symm_apply_eq _).2 (o.next_next_next h).symm

/-- The reverse orientation is a different orientation. -/
theorem VertexOrientedTrivalentVertex.reverse_ne (o : G.VertexOrientedTrivalentVertex) :
    o.reverse ≠ o := by
  intro e
  have : Nonempty (G.EndsAt o.vertex) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := o.card_endsAt
    rw [Nat.card_of_isEmpty] at this
    omega
  obtain ⟨h⟩ := this
  have h₀ : HEq o.reverse.next o.next := by rw [e]
  have h₁ : o.reverse.next h = o.next h := congrFun (congrArg DFunLike.coe (eq_of_heq h₀)) h
  rw [o.reverse_next] at h₁
  exact o.next_ne _ h₁

/-- Reversing twice gives the orientation back. -/
theorem VertexOrientedTrivalentVertex.reverse_reverse (o : G.VertexOrientedTrivalentVertex) :
    o.reverse.reverse = o :=
  rfl

/-- The successor map is a permutation of order three. -/
theorem VertexOrientedTrivalentVertex.orderOf_next (o : G.VertexOrientedTrivalentVertex) :
    orderOf o.next = 3 := by
  have : Nonempty (G.EndsAt o.vertex) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := o.card_endsAt
    rw [Nat.card_of_isEmpty] at this
    omega
  obtain ⟨h⟩ := this
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (Equiv.ext fun k => ?_) fun e => o.next_ne h (by rw [e]; rfl)
  exact o.next_next_next k

/-- The identity is not the successor map of a vertex-orientation: the three edge-ends are
cyclically ordered, not merely listed. -/
theorem VertexOrientedTrivalentVertex.next_ne_one (o : G.VertexOrientedTrivalentVertex) :
    o.next ≠ 1 := by
  intro e
  have h := o.orderOf_next
  rw [e, orderOf_one] at h
  omega

variable (G) in
/-- The vertex-orientation of the vertex `v` in which the three edge-ends at `v` follow each
other in the cyclic order `e 0`, `e 1`, `e 2`. -/
def ofEnumeration (v : V) (e : Fin 3 ≃ G.EndsAt v) : G.VertexOrientedTrivalentVertex where
  vertex := v
  card_endsAt := by rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  next := e.symm.trans ((finRotate 3).trans e)
  next_ne h he := by
    have key : ∀ i : Fin 3, finRotate 3 i ≠ i := by decide
    exact key (e.symm h) (e.injective (by simpa using he))

/-- In the vertex-orientation of a listing, the edge-end `e i` is followed by `e (i + 1)`. -/
theorem ofEnumeration_next (v : V) (e : Fin 3 ≃ G.EndsAt v) (i : Fin 3) :
    (ofEnumeration G v e).next (e i) = e (i + 1) := by
  show e (finRotate 3 (e.symm (e i))) = _
  rw [Equiv.symm_apply_apply, finRotate_apply]

/-- A cyclic ordering has no first element: listing the three edge-ends from the next one on
gives the same vertex-orientation. -/
theorem ofEnumeration_rotate (v : V) (e : Fin 3 ≃ G.EndsAt v) :
    ofEnumeration G v ((finRotate 3).trans e) = ofEnumeration G v e := by
  have h : ((finRotate 3).trans e).symm.trans ((finRotate 3).trans ((finRotate 3).trans e)) =
      e.symm.trans ((finRotate 3).trans e) := by
    ext k
    simp
  unfold ofEnumeration
  congr 1

/-- Listing the three edge-ends in the opposite order gives the reverse vertex-orientation. -/
theorem ofEnumeration_rev (v : V) (e : Fin 3 ≃ G.EndsAt v) :
    ofEnumeration G v (Fin.revPerm.trans e) = (ofEnumeration G v e).reverse := by
  have key : ∀ i : Fin 3, (i.rev + 1).rev = i - 1 := by decide
  have h : (Fin.revPerm.trans e).symm.trans ((finRotate 3).trans (Fin.revPerm.trans e)) =
      (e.symm.trans ((finRotate 3).trans e)).symm := by
    ext k
    simp [key]
  unfold ofEnumeration VertexOrientedTrivalentVertex.reverse
  congr 1

variable (G) in
/-- At a vertex of degree three, the vertex-orientations are the permutations without fixed
point of the three edge-ends at the vertex. -/
def orientationsEquiv (v : V) (hv : Nat.card (G.EndsAt v) = 3) :
    {o : G.VertexOrientedTrivalentVertex // o.vertex = v} ≃ derangements (G.EndsAt v) where
  toFun := fun ⟨o, ho⟩ => ⟨ho ▸ o.next, by subst ho; exact o.next_ne⟩
  invFun σ := ⟨⟨v, hv, σ.1, σ.2⟩, rfl⟩
  left_inv := by rintro ⟨o, rfl⟩; rfl
  right_inv _ := rfl

variable (G) in
/-- A vertex of degree three has exactly two vertex-orientations. -/
theorem card_orientations (v : V) (hv : Nat.card (G.EndsAt v) = 3) :
    Nat.card {o : G.VertexOrientedTrivalentVertex // o.vertex = v} = 2 := by
  classical
  have : Finite (G.EndsAt v) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (G.EndsAt v)
  rw [Nat.card_congr (orientationsEquiv G v hv), Nat.card_eq_fintype_card,
    card_derangements_eq_numDerangements, ← Nat.card_eq_fintype_card, hv]
  rfl

variable (G) in
/-- A vertex whose degree is not three has no vertex-orientation. -/
theorem isEmpty_orientations (v : V) (hv : Nat.card (G.EndsAt v) ≠ 3) :
    IsEmpty {o : G.VertexOrientedTrivalentVertex // o.vertex = v} :=
  ⟨fun ⟨o, ho⟩ => hv (ho ▸ o.card_endsAt)⟩

end general

section theta

/-- The theta graph: two vertices, `false` and `true`, joined by three edges. The edge-end
`(e, b)` is the end of the edge `e` at the vertex `b`. -/
def theta : EdgeEndGraph Bool (Fin 3 × Bool) where
  vert h := h.2
  flip h := (h.1, !h.2)
  flip_flip h := by simp
  flip_ne h := by simp [Prod.ext_iff]

/-- The three edge-ends of the theta graph at the vertex `b`, numbered by the edges. -/
def thetaEnds (b : Bool) : Fin 3 ≃ theta.EndsAt b where
  toFun e := ⟨(e, b), rfl⟩
  invFun h := h.1.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨e, b'⟩, rfl⟩; rfl

/-- Both vertices of the theta graph have degree three. -/
theorem card_endsAt_theta (b : Bool) : Nat.card (theta.EndsAt b) = 3 := by
  rw [← Nat.card_congr (thetaEnds b), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The vertex `false` of the theta graph, with its three edge-ends in the cyclic order of the
edges `0`, `1`, `2`. -/
def thetaOrientation : theta.VertexOrientedTrivalentVertex :=
  ofEnumeration theta false (thetaEnds false)

/-- In this orientation the end of the edge `e` is followed by the end of the edge `e + 1`. -/
theorem thetaOrientation_next (e : Fin 3) :
    thetaOrientation.next (thetaEnds false e) = thetaEnds false (e + 1) :=
  ofEnumeration_next false (thetaEnds false) e

/-- In the reverse orientation the end of the edge `e` is followed by the end of the edge
`e + 2`: the cyclic order `0`, `2`, `1`. -/
theorem thetaOrientation_reverse_next (e : Fin 3) :
    thetaOrientation.reverse.next (thetaEnds false e) = thetaEnds false (e + 2) := by
  refine (thetaOrientation.reverse_next (thetaEnds false e)).trans ?_
  rw [thetaOrientation_next, thetaOrientation_next, add_assoc]
  rfl

/-- Each vertex of the theta graph has exactly two vertex-orientations. -/
theorem card_orientations_theta (b : Bool) :
    Nat.card {o : theta.VertexOrientedTrivalentVertex // o.vertex = b} = 2 :=
  card_orientations theta b (card_endsAt_theta b)

end theta

section lollipop

/-- The lollipop graph: a loop at the vertex `false` and a stem from `false` to `true`. The
edge-ends `0` and `1` are the two ends of the loop, `2` is the end of the stem at `false` and `3`
its end at `true`. -/
def lollipop : EdgeEndGraph Bool (Fin 4) where
  vert h := decide (h = 3)
  flip := ![1, 0, 3, 2]
  flip_flip := by decide
  flip_ne := by decide

/-- In the lollipop graph three edge-ends meet at the vertex `false`, of which two are the ends
of the loop, and one edge-end meets at the vertex `true`. -/
theorem card_endsAt_lollipop :
    Nat.card (lollipop.EndsAt false) = 3 ∧ Nat.card (lollipop.EndsAt true) = 1 := by
  constructor
  · show Nat.card {h : Fin 4 // decide (h = 3) = false} = 3
    rw [Nat.card_eq_fintype_card]
    decide
  · show Nat.card {h : Fin 4 // decide (h = 3) = true} = 1
    rw [Nat.card_eq_fintype_card]
    decide

/-- The vertex `false` of the lollipop graph, at which only two edges arrive, is trivalent and
has two vertex-orientations; the end vertex `true` of the stem has none. -/
theorem card_orientations_lollipop :
    Nat.card {o : lollipop.VertexOrientedTrivalentVertex // o.vertex = false} = 2 ∧
      IsEmpty {o : lollipop.VertexOrientedTrivalentVertex // o.vertex = true} :=
  ⟨card_orientations lollipop false card_endsAt_lollipop.1,
    isEmpty_orientations lollipop true (by rw [card_endsAt_lollipop.2]; omega)⟩

end lollipop

section simple

variable {V : Type u} (G : SimpleGraph V)

/-- The graph by edge-ends of a simple graph of Mathlib: the edge-ends are the darts, a dart
lies at its first vertex, and the other end of an edge is the reversed dart. -/
def ofSimpleGraph : EdgeEndGraph V G.Dart where
  vert d := d.fst
  flip d := d.symm
  flip_flip := SimpleGraph.Dart.symm_symm
  flip_ne := SimpleGraph.Dart.symm_ne

/-- The edge-ends of a simple graph at a vertex correspond to the neighbours of the vertex. -/
def endsAtOfSimpleGraph (v : V) : (ofSimpleGraph G).EndsAt v ≃ G.neighborSet v where
  toFun d := ⟨d.1.snd, by
    have h := d.1.adj
    rw [show d.1.fst = v from d.2] at h
    exact h⟩
  invFun w := ⟨⟨(v, w.1), w.2⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨a, b⟩, h⟩, rfl⟩; rfl
  right_inv _ := rfl

/-- For a simple graph the number of edge-ends at a vertex is the degree of Mathlib. -/
theorem card_endsAt_ofSimpleGraph (v : V) [Fintype (G.neighborSet v)] :
    Nat.card ((ofSimpleGraph G).EndsAt v) = G.degree v := by
  rw [Nat.card_congr (endsAtOfSimpleGraph G v), Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]

/-- Every vertex of the complete graph on four vertices has exactly two vertex-orientations. -/
theorem card_orientations_complete_four (v : Fin 4) :
    Nat.card {o : (ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).VertexOrientedTrivalentVertex //
      o.vertex = v} = 2 :=
  card_orientations _ v (by rw [card_endsAt_ofSimpleGraph, SimpleGraph.complete_graph_degree]; rfl)

/-- A vertex of a triangle has degree two and no vertex-orientation. -/
theorem isEmpty_orientations_complete_three (v : Fin 3) :
    IsEmpty {o : (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).VertexOrientedTrivalentVertex //
      o.vertex = v} :=
  isEmpty_orientations _ v (by
    rw [card_endsAt_ofSimpleGraph, SimpleGraph.complete_graph_degree]; decide)

end simple

end EdgeEndGraph
