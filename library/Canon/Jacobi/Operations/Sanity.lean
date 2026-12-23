import Canon.Jacobi.Operations
import Canon.Jacobi.Diagram.Sanity
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.Jacobi.InsertAssoc
import Canon.Lemmas.Jacobi.VogelRing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tests of connectedness, insertion at a vertex and connected sum of uni-trivalent graphs

Connected and disconnected graphs, the comparison with connectedness of simple graphs and with the
connectedness of the graph on the half-edges used in the tests of diagrams, the insertion of the
tripod and into the tripod, the insertion of the tripod with two legs exchanged (it exchanges two
half-edges at the vertex, so modulo AS the class changes its sign), the tetrahedron as the theta
graph with a triangle inserted, the edges of a graph with another one inserted (those away from the
removed vertex, those through the legs of the inserted graph, and a loop at the removed vertex),
and the edges of a connected sum: the two new edges, the edges that are kept, the exchange of the
two summands, the theta graph as a bubble on an edge, and the connected sum of two dumbbells along
their bridges, which is not connected. Modulo the relations AS and IHX: the connected sum of
connected graphs without legs does not depend on the half-edges chosen, and the insertion of an
antisymmetric graph in a connected graph does not depend on the vertex; the insertion of diagrams
gives back, linearly, the action of Vogel's `Λ`; associativity of both operations.
-/

namespace Jacobi

namespace OperationsSanity

open Diagram

/-! ### Connectedness -/

section Connected

variable {V W L M : Type*}

/-- The theta graph is connected. -/
theorem connected_theta : Diagram.theta.Connected := by
  have h : Diagram.theta.Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have key : ∀ a : Fin 2 ⊕ Empty, Diagram.theta.Linked (Sum.inl 0) a := by
    rintro (v | e)
    · fin_cases v
      · exact Linked.refl _ _
      · exact h
    · exact e.elim
  exact fun a b => (key a).symm.trans (key b)

/-- The tripod is connected. -/
theorem connected_tripod : Diagram.tripod.Connected := by
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have key : ∀ a : Fin 1 ⊕ Fin 3, Diagram.tripod.Linked (Sum.inl 0) a := by
    rintro (v | l)
    · rw [Subsingleton.elim v 0]
      exact Linked.refl _ _
    · exact Relation.ReflTransGen.single ⟨Sum.inl (0, l), rfl, rfl⟩
  exact fun a b => (key a).symm.trans (key b)

/-- A single edge joining two legs is a connected graph. -/
theorem connected_strut : Diagram.Connected DiagramSanity.strut := by
  refine ⟨⟨Sum.inr 0⟩, ?_⟩
  have h : Diagram.Linked DiagramSanity.strut (Sum.inr 0) (Sum.inr 1) :=
    Relation.ReflTransGen.single ⟨Sum.inr 0, rfl, by decide⟩
  have key : ∀ a : Empty ⊕ Fin 2, Diagram.Linked DiagramSanity.strut (Sum.inr 0) a := by
    rintro (v | l)
    · exact v.elim
    · fin_cases l
      · exact Linked.refl _ _
      · exact h
  exact fun a b => (key a).symm.trans (key b)

/-- The graph without vertices and legs is not connected. -/
theorem not_connected_of_isEmpty [IsEmpty V] [IsEmpty L] (D : Diagram V L) : ¬ D.Connected := by
  rintro ⟨⟨a⟩, -⟩
  rcases a with v | l
  · exact isEmptyElim v
  · exact isEmptyElim l

/-- In a disjoint union no chain of edges leaves a summand. -/
theorem linked_sum_isLeft (D : Diagram V L) (E : Diagram W M) {a b : (V ⊕ W) ⊕ (L ⊕ M)}
    (h : (D.sum E).Linked a b) :
    (Sum.elim Sum.isLeft Sum.isLeft a) = (Sum.elim Sum.isLeft Sum.isLeft b) := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    obtain ⟨x, rfl, rfl⟩ := hbc
    obtain ⟨y, rfl⟩ := (sumEquiv V W L M).surjective x
    rcases y with y | y
    · rw [sum_pair_inl, vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl]
      rcases vertexOf y with v | l <;> rcases vertexOf (D.pair y) with v' | l' <;> rfl
    · rw [sum_pair_inr, vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr]
      rcases vertexOf y with v | l <;> rcases vertexOf (E.pair y) with v' | l' <;> rfl

/-- The disjoint union of two graphs that are not empty is not connected. -/
theorem not_connected_sum [Nonempty (V ⊕ L)] [Nonempty (W ⊕ M)] (D : Diagram V L)
    (E : Diagram W M) : ¬ (D.sum E).Connected := by
  rintro ⟨-, h⟩
  obtain ⟨a⟩ := ‹Nonempty (V ⊕ L)›
  obtain ⟨b⟩ := ‹Nonempty (W ⊕ M)›
  have := linked_sum_isLeft D E (h (Sum.map Sum.inl Sum.inl a) (Sum.map Sum.inr Sum.inr b))
  rcases a with v | l <;> rcases b with w | m <;> simp at this

/-- Two theta graphs side by side are not connected. -/
theorem not_connected_theta_sum_theta : ¬ (Diagram.theta.sum Diagram.theta).Connected :=
  not_connected_sum _ _

/-- Connectedness is connectedness, in the sense of simple graphs, of the graph on the vertices
and legs in which two different ones are adjacent when an edge joins them. -/
theorem connected_iff_simpleGraph (D : Diagram V L) :
    D.Connected ↔ (SimpleGraph.fromRel D.Adj).Connected := by
  have key : ∀ a b : V ⊕ L, D.Linked a b ↔ (SimpleGraph.fromRel D.Adj).Reachable a b := by
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        by_cases hne : b = c
        · rw [← hne]
          exact ih
        · exact ih.tail ((SimpleGraph.fromRel_adj D.Adj b c).mpr ⟨hne, Or.inl hbc⟩)
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases ((SimpleGraph.fromRel_adj D.Adj _ _).mp hbc).2 with h' | h'
        · exact ih.tail h'
        · exact ih.tail h'.symm
  constructor
  · rintro ⟨hne, h⟩
    exact { preconnected := fun a b => (key a b).mp (h a b), nonempty := hne }
  · intro h
    exact ⟨h.nonempty, fun a b => (key a b).mpr (h.preconnected a b)⟩

/-- Two half-edges at one vertex are joined in the graph on the half-edges. -/
theorem reflTransGen_adjacent_of_vertexOf_eq (D : Diagram V L) {x y : HalfEdge V L}
    (h : vertexOf x = vertexOf y) : Relation.ReflTransGen (DiagramSanity.Adjacent D) x y := by
  rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m
  · obtain rfl : v = w := Sum.inl.inj h
    exact Relation.ReflTransGen.single (Or.inr ⟨v, i, j, rfl, rfl⟩)
  · exact absurd h (by simp [vertexOf])
  · exact absurd h (by simp [vertexOf])
  · obtain rfl : l = m := Sum.inr.inj h
    exact Relation.ReflTransGen.refl

/-- Connectedness of the graph on the vertices and legs is connectedness of the graph on the
half-edges, in which the two halves of an edge and the half-edges at one vertex are joined: the
property `Jacobi.DiagramSanity.IsConnected` used in the tests of `Jacobi.Diagram` is
`Jacobi.Diagram.Connected`. -/
theorem connected_iff_isConnected (D : Diagram V L) :
    D.Connected ↔ DiagramSanity.IsConnected D := by
  rw [DiagramSanity.isConnected_iff]
  have hat : ∀ a : V ⊕ L, ∃ x : HalfEdge V L, vertexOf x = a := by
    rintro (v | l)
    · exact ⟨Sum.inl (v, 0), rfl⟩
    · exact ⟨Sum.inr l, rfl⟩
  constructor
  · rintro ⟨⟨a⟩, h⟩
    refine ⟨⟨(hat a).choose⟩, fun x y => ?_⟩
    have key : ∀ a b : V ⊕ L, D.Linked a b → ∀ x y : HalfEdge V L, vertexOf x = a →
        vertexOf y = b → Relation.ReflTransGen (DiagramSanity.Adjacent D) x y := by
      intro a b hab
      induction hab with
      | refl => exact fun x y hx hy => reflTransGen_adjacent_of_vertexOf_eq D (hx.trans hy.symm)
      | tail _ hbc ih =>
        obtain ⟨z, hz, hz'⟩ := hbc
        intro x y hx hy
        exact ((ih x z hx hz).tail (Or.inl rfl)).trans
          (reflTransGen_adjacent_of_vertexOf_eq D (hz'.trans hy.symm))
    exact key _ _ (h (vertexOf x) (vertexOf y)) x y rfl rfl
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨⟨vertexOf x⟩, fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := hat a
    obtain ⟨y, rfl⟩ := hat b
    have key : ∀ x y : HalfEdge V L, Relation.ReflTransGen (DiagramSanity.Adjacent D) x y →
        D.Linked (vertexOf x) (vertexOf y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rcases hbc with hbc | ⟨v, i, j, rfl, rfl⟩
        · exact ih.tail ⟨b, rfl, by rw [hbc]⟩
        · exact ih
    exact key x y (h x y)

end Connected

/-! ### Insertion at a vertex -/

section Insert

variable {V W L : Type*} [DecidableEq V]

/-- The vertices of a graph with the tripod inserted at `v`, identified with the vertices of the
graph: the vertex of the tripod takes the place of `v`. -/
def tripodVertexEquiv (v : V) : Fin 1 ⊕ {u : V // u ≠ v} ≃ V where
  toFun
    | Sum.inl _ => v
    | Sum.inr u => u.1
  invFun w := if h : w = v then Sum.inl 0 else Sum.inr ⟨w, h⟩
  left_inv x := by
    rcases x with i | u
    · simp [Subsingleton.elim i 0]
    · simp [u.2]
  right_inv w := by
    by_cases h : w = v <;> simp [h]

/-- Every leg of the tripod is joined to its vertex. -/
theorem legsOnVertices_tripod : Diagram.tripod.LegsOnVertices :=
  fun l => ⟨(0, l), rfl⟩

/-- The edge joining the two legs of the strut does not end at a trivalent vertex. -/
theorem not_legsOnVertices_strut : ¬ Diagram.LegsOnVertices DiagramSanity.strut := by
  intro h
  obtain ⟨⟨v, -⟩, -⟩ := h 0
  exact v.elim

/-- Inserting the tripod at a vertex gives the graph back. -/
theorem replaceVertex_tripod (D : Diagram V L) (v : V) :
    (D.replaceVertex v Diagram.tripod legsOnVertices_tripod).relabel (tripodVertexEquiv v) = D := by
  have hend : ∀ (x : HalfEdge (Fin 1 ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L),
      vertexEquiv L (tripodVertexEquiv v) (replaceVertexEnd v Diagram.tripod x y) = y := by
    intro x y
    rcases y with ⟨u, k⟩ | m
    · by_cases h : u = v
      · subst h
        rw [replaceVertexEnd_self u Diagram.tripod x (w := 0) (i := k) rfl]
        rfl
      · rw [replaceVertexEnd_of_ne _ _ _ h]
        rfl
    · rfl
  ext x
  obtain ⟨z, rfl⟩ := (vertexEquiv L (tripodVertexEquiv v)).surjective x
  rw [Diagram.relabel, Diagram.map_pair_apply, replaceVertex_pair]
  rcases z with ⟨i | u, k⟩ | m
  · rw [Subsingleton.elim i 0,
      replaceVertexFun_of_leg D v Diagram.tripod (w := 0) (i := k) (l := k) rfl, hend]
    rfl
  · exact hend (Sum.inl (Sum.inr u, k)) _
  · exact hend (Sum.inr m) _

/-- The vertices of the tripod with a graph inserted at its vertex are the vertices of that
graph. -/
def insertedVertexEquiv (W : Type*) : W ⊕ {u : Fin 1 // u ≠ 0} ≃ W :=
  @Equiv.sumEmpty W {u : Fin 1 // u ≠ 0} ⟨fun u => u.2 (Subsingleton.elim _ _)⟩

/-- Inserting a graph with three legs into the vertex of the tripod gives that graph back. -/
theorem tripod_replaceVertex (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) :
    (Diagram.tripod.replaceVertex 0 E hE).relabel (insertedVertexEquiv W) = E := by
  ext x
  obtain ⟨z, rfl⟩ := (vertexEquiv (Fin 3) (insertedVertexEquiv W)).surjective x
  rw [Diagram.relabel, Diagram.map_pair_apply, replaceVertex_pair]
  rcases z with ⟨w | u, i⟩ | m
  · rcases h : E.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    · rw [replaceVertexFun_of_vertex _ _ _ h]
      exact h.symm
    · rw [replaceVertexFun_of_leg _ _ _ h]
      exact h.symm
  · exact absurd (Subsingleton.elim u.1 0) u.2
  · obtain ⟨⟨w, i⟩, h⟩ := hE m
    have h2 : replaceVertexFun Diagram.tripod 0 E (Sum.inr m) =
        replaceVertexEnd 0 E (Sum.inr m) (Sum.inl (0, m)) := rfl
    rw [h2, replaceVertexEnd_self _ _ _ h]
    exact h.symm

end Insert

/-- The pairing of the triangle. -/
def triangleFun : HalfEdge (Fin 3) (Fin 3) → HalfEdge (Fin 3) (Fin 3)
  | Sum.inl (w, 0) => Sum.inr w
  | Sum.inl (w, 1) => Sum.inl (w + 1, 2)
  | Sum.inl (w, 2) => Sum.inl (w - 1, 1)
  | Sum.inr l => Sum.inl (l, 0)

theorem triangleFun_involutive : Function.Involutive triangleFun := by
  intro x
  revert x
  decide

/-- The triangle: three trivalent vertices joined in a cycle, the vertex `w` carrying the leg
`w`. -/
def triangle : Diagram (Fin 3) (Fin 3) where
  pair := triangleFun_involutive.toPerm
  pair_pair := triangleFun_involutive
  pair_ne := by decide

theorem legsOnVertices_triangle : Diagram.LegsOnVertices triangle :=
  fun l => ⟨(l, 0), rfl⟩

/-- The theta graph with the triangle inserted at a vertex is the tetrahedron: its four vertices
are joined to each other, every two of them by an edge. -/
theorem replaceVertex_triangle_complete :
    ∀ a b : Fin 3 ⊕ {u : Fin 2 // u ≠ 0}, a ≠ b → ∃ i j : Fin 3,
      (Diagram.replaceVertex Diagram.theta 0 triangle legsOnVertices_triangle).pair (Sum.inl (a, i)) =
        Sum.inl (b, j) := by
  decide

/-- The legs of the inserted graph take the places of the half-edges of the removed vertex with
the same numbers: with the tripod whose legs `0` and `1` are exchanged inserted at the first
vertex of the theta graph, the half-edge `0` of the new vertex is joined to the former partner of
the half-edge `1`. -/
theorem replaceVertex_tripod_swapped_pair :
    (Diagram.replaceVertex Diagram.theta 0 (Diagram.tripod.relabelLegs (Equiv.swap 0 1))
        (fun l => ⟨(0, Equiv.swap 0 1 l), by revert l; decide⟩)).pair (Sum.inl (Sum.inl 0, 0)) =
      Sum.inl (Sum.inr ⟨1, by decide⟩, 2) := by
  decide

section InsertSwap

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- Every leg of the tripod with its legs renamed is joined to its vertex. -/
theorem legsOnVertices_tripod_relabelLegs (σ : Equiv.Perm (Fin 3)) :
    (Diagram.tripod.relabelLegs σ).LegsOnVertices :=
  fun l => ⟨(0, σ.symm l), rfl⟩

/-- The legs of the inserted graph are attached in compliance with the order of the half-edges at
the removed vertex: inserting the tripod with its legs `i` and `j` exchanged at the vertex `v`
gives the graph with the half-edges `i` and `j` of `v` exchanged. -/
theorem replaceVertex_tripod_swap (D : Diagram V L) (v : V) (i j : Fin 3) :
    (D.replaceVertex v (Diagram.tripod.relabelLegs (Equiv.swap i j))
        (legsOnVertices_tripod_relabelLegs _)).relabel (tripodVertexEquiv v) =
      D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))) := by
  have hswap : ∀ (u : V) (k : Fin 3), u ≠ v →
      Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) (Sum.inl (u, k)) =
        Sum.inl (u, k) := by
    intro u k h
    exact Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])
  have hswap' : ∀ k : Fin 3,
      Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) (Sum.inl (v, k)) =
        Sum.inl (v, Equiv.swap i j k) := by
    intro k
    rcases eq_or_ne k i with rfl | hi
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · rcases eq_or_ne k j with rfl | hj
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj,
          Equiv.swap_apply_of_ne_of_ne (by simp [hi]) (by simp [hj])]
  have hleg : ∀ m : L,
      Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (v, j)) (Sum.inr m) = Sum.inr m :=
    fun m => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hend : ∀ (x : HalfEdge (Fin 1 ⊕ {u : V // u ≠ v}) L) (y : HalfEdge V L),
      vertexEquiv L (tripodVertexEquiv v)
          (replaceVertexEnd v (Diagram.tripod.relabelLegs (Equiv.swap i j)) x y) =
        Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) y := by
    intro x y
    rcases y with ⟨u, k⟩ | m
    · by_cases h : u = v
      · subst h
        rw [replaceVertexEnd_self u (Diagram.tripod.relabelLegs (Equiv.swap i j)) x (w := 0)
          (i := Equiv.swap i j k) rfl, hswap']
        rfl
      · rw [replaceVertexEnd_of_ne _ _ _ h, hswap u k h]
        rfl
    · rw [hleg]
      rfl
  ext x
  obtain ⟨z, rfl⟩ := (vertexEquiv L (tripodVertexEquiv v)).surjective x
  rw [Diagram.relabel, Diagram.map_pair_apply, replaceVertex_pair, Diagram.conj, Diagram.map_pair,
    Equiv.symm_swap]
  rcases z with ⟨a | u, k⟩ | m
  · rw [Subsingleton.elim a 0,
      replaceVertexFun_of_leg D v (Diagram.tripod.relabelLegs (Equiv.swap i j)) (w := 0) (i := k)
        (l := Equiv.swap i j k) rfl, hend]
    change _ = Equiv.swap _ _ (D.pair (Equiv.swap _ _ (Sum.inl (v, k))))
    rw [hswap']
  · have h2 : vertexEquiv L (tripodVertexEquiv v) (Sum.inl (Sum.inr u, k)) =
        Sum.inl (u.1, k) := rfl
    rw [h2, hswap u.1 k u.2]
    exact hend (Sum.inl (Sum.inr u, k)) _
  · have h2 : vertexEquiv L (tripodVertexEquiv v)
        (Sum.inr m : HalfEdge (Fin 1 ⊕ {u : V // u ≠ v}) L) = Sum.inr m := rfl
    rw [h2, hleg]
    exact hend (Sum.inr m) _

/-- Modulo AS, inserting the tripod with two of its legs exchanged changes the sign of the
class. -/
theorem cls_replaceVertex_tripod_swap [Fintype V] (D : Diagram V L) (v : V) {i j : Fin 3}
    (hij : i ≠ j) :
    (D.replaceVertex v (Diagram.tripod.relabelLegs (Equiv.swap i j))
        (legsOnVertices_tripod_relabelLegs _)).cls ℚ = - D.cls ℚ := by
  rw [← Diagram.cls_relabel _ (tripodVertexEquiv v), replaceVertex_tripod_swap,
    Diagram.cls_swap_slots _ _ hij]

end InsertSwap

section InsertEdges

variable {V W L : Type*} [DecidableEq V]

/-- An edge of the graph that does not end at the vertex `v` is an edge of the graph with `E`
inserted at `v`. -/
theorem replaceVertex_pair_of_ne (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) {u u' : V} {k k' : Fin 3} (hu : u ≠ v) (hu' : u' ≠ v)
    (h : D.pair (Sum.inl (u, k)) = Sum.inl (u', k')) :
    (D.replaceVertex v E hE).pair (Sum.inl (Sum.inr ⟨u, hu⟩, k)) = Sum.inl (Sum.inr ⟨u', hu'⟩, k') := by
  rw [replaceVertex_pair]
  change replaceVertexEnd v E _ (D.pair (Sum.inl (u, k))) = _
  rw [h, replaceVertexEnd_of_ne _ _ _ hu']

/-- The leg `l` of the inserted graph takes the place of the half-edge `l` of the removed vertex:
if `l` is joined in `E` to the half-edge `(w, i)`, and `(v, l)` is joined in `D` to a half-edge
`(u, k)` at another vertex, then `(w, i)` is joined to `(u, k)` after the insertion. -/
theorem replaceVertex_pair_of_leg (D : Diagram V L) (v : V) (E : Diagram W (Fin 3))
    (hE : E.LegsOnVertices) {w : W} {i l : Fin 3} (hl : E.pair (Sum.inr l) = Sum.inl (w, i))
    {u : V} {k : Fin 3} (hu : u ≠ v) (h : D.pair (Sum.inl (v, l)) = Sum.inl (u, k)) :
    (D.replaceVertex v E hE).pair (Sum.inl (Sum.inl w, i)) = Sum.inl (Sum.inr ⟨u, hu⟩, k) := by
  rw [replaceVertex_pair, replaceVertexFun_of_leg D v E ((E.pair_eq_iff).mp hl).symm, h,
    replaceVertexEnd_of_ne _ _ _ hu]

end InsertEdges

/-! ### Connected sum -/

section ConnSum

variable {V W L M : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]

/-- In the connected sum along `x` and `y` the half-edge `x` is joined to the former partner of
`y`. -/
theorem connSum_pair_left (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (D.connSum E x y).pair (sumEquiv V W L M (Sum.inl x)) =
      sumEquiv V W L M (Sum.inr (E.pair y)) := by
  have h1 : sumEquiv V W L M (Sum.inr (E.pair y)) ≠ sumEquiv V W L M (Sum.inl x) := by
    simp
  have h2 : sumEquiv V W L M (Sum.inr (E.pair y)) ≠ sumEquiv V W L M (Sum.inr y) := by
    simpa using E.pair_ne y
  simp [Diagram.connSum, Diagram.conj, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- In the connected sum along `x` and `y` the half-edge `y` is joined to the former partner of
`x`. -/
theorem connSum_pair_right (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (D.connSum E x y).pair (sumEquiv V W L M (Sum.inr y)) =
      sumEquiv V W L M (Sum.inl (D.pair x)) := by
  have h1 : sumEquiv V W L M (Sum.inl (D.pair x)) ≠ sumEquiv V W L M (Sum.inl x) := by
    simpa using D.pair_ne x
  have h2 : sumEquiv V W L M (Sum.inl (D.pair x)) ≠ sumEquiv V W L M (Sum.inr y) := by
    simp
  simp [Diagram.connSum, Diagram.conj, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The connected sum is not the disjoint union. -/
theorem connSum_ne_sum (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) : D.connSum E x y ≠ D.sum E := by
  intro h
  have h2 := connSum_pair_left D E x y
  rw [h, sum_pair_inl] at h2
  simp at h2

/-- In a connected sum the half-edges of the first graph other than `x` and its partner keep
their partners. -/
theorem connSum_pair_inl_of_ne (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) {z : HalfEdge V L} (hz : z ≠ x) (hz' : z ≠ D.pair x) :
    (D.connSum E x y).pair (sumEquiv V W L M (Sum.inl z)) =
      sumEquiv V W L M (Sum.inl (D.pair z)) := by
  have hz'' : D.pair z ≠ x := fun h => hz' (by rw [← h, D.pair_pair])
  have h1 : Equiv.swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inl z)) = sumEquiv V W L M (Sum.inl z) :=
    Equiv.swap_apply_of_ne_of_ne (by simpa using hz) (by simp)
  have h2 : Equiv.swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inl (D.pair z))) = sumEquiv V W L M (Sum.inl (D.pair z)) :=
    Equiv.swap_apply_of_ne_of_ne (by simpa using hz'') (by simp)
  rw [Diagram.connSum, map_pair, Equiv.symm_swap, h1, sum_pair_inl, h2]

/-- In a connected sum the half-edges of the second graph other than `y` and its partner keep
their partners. -/
theorem connSum_pair_inr_of_ne (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) {z : HalfEdge W M} (hz : z ≠ y) (hz' : z ≠ E.pair y) :
    (D.connSum E x y).pair (sumEquiv V W L M (Sum.inr z)) =
      sumEquiv V W L M (Sum.inr (E.pair z)) := by
  have hz'' : E.pair z ≠ y := fun h => hz' (by rw [← h, E.pair_pair])
  have h1 : Equiv.swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inr z)) = sumEquiv V W L M (Sum.inr z) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hz)
  have h2 : Equiv.swap (sumEquiv V W L M (Sum.inl x)) (sumEquiv V W L M (Sum.inr y))
      (sumEquiv V W L M (Sum.inr (E.pair z))) = sumEquiv V W L M (Sum.inr (E.pair z)) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hz'')
  rw [Diagram.connSum, map_pair, Equiv.symm_swap, h1, sum_pair_inr, h2]

/-- The other way of joining the two cut edges is the connected sum along `x` and the partner of
`y`: it joins `x` to `y`. -/
theorem connSum_pair_left_partner (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L)
    (y : HalfEdge W M) :
    (D.connSum E x (E.pair y)).pair (sumEquiv V W L M (Sum.inl x)) =
      sumEquiv V W L M (Sum.inr y) := by
  rw [connSum_pair_left, E.pair_pair]

/-- The connected sum of the two graphs in the other order is the same graph with the two
summands exchanged. -/
theorem connSum_comm (D : Diagram V L) (E : Diagram W M) (x : HalfEdge V L) (y : HalfEdge W M) :
    E.connSum D y x = (D.connSum E x y).map (Equiv.sumCongr
      (Equiv.prodCongr (Equiv.sumComm V W) (Equiv.refl (Fin 3))) (Equiv.sumComm L M)) := by
  change E.connSum D y x = (D.connSum E x y).map (sumCommEquiv V W L M)
  rw [Diagram.connSum, Diagram.connSum, sum_comm D E, map_conj_swap, sumCommEquiv_inl,
    sumCommEquiv_inr, Equiv.swap_comm]

/-- Inserting a bubble into an edge: in the connected sum of a graph with the theta graph along
a half-edge `x`, the two vertices of the theta graph are joined to each other by two edges, the
second of them is joined to `x` and the first to the former partner of `x`. -/
theorem connSum_theta_bubble (D : Diagram V L) (x : HalfEdge V L) :
    (D.connSum Diagram.theta x (Sum.inl (0, 0))).pair (sumEquiv V (Fin 2) L Empty (Sum.inl x)) =
        Sum.inl (Sum.inr 1, 0) ∧
      (D.connSum Diagram.theta x (Sum.inl (0, 0))).pair (Sum.inl (Sum.inr 0, 0)) =
        sumEquiv V (Fin 2) L Empty (Sum.inl (D.pair x)) ∧
      (D.connSum Diagram.theta x (Sum.inl (0, 0))).pair (Sum.inl (Sum.inr 0, 1)) =
        Sum.inl (Sum.inr 1, 2) ∧
      (D.connSum Diagram.theta x (Sum.inl (0, 0))).pair (Sum.inl (Sum.inr 0, 2)) =
        Sum.inl (Sum.inr 1, 1) :=
  ⟨connSum_pair_left D Diagram.theta x _, connSum_pair_right D Diagram.theta x _,
    connSum_pair_inr_of_ne D Diagram.theta x _ (z := Sum.inl (0, 1)) (by decide) (by decide),
    connSum_pair_inr_of_ne D Diagram.theta x _ (z := Sum.inl (0, 2)) (by decide) (by decide)⟩

end ConnSum

/-- In the connected sum of two theta graphs along their half-edges `(0, 0)` the half-edge
`(0, 0)` of the first is joined to the half-edge `(1, 0)` of the second. -/
theorem connSum_theta_theta_pair :
    (Diagram.connSum Diagram.theta Diagram.theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).pair
      (Sum.inl (Sum.inl 0, 0)) = Sum.inl (Sum.inr 1, 0) := by
  decide

/-- No diagram without vertices and legs is connected. -/
theorem not_connected_empty : ∀ D : Diagram Empty Empty, ¬ D.Connected :=
  fun D => not_connected_of_isEmpty D

/-- Two disjoint struts are not connected. -/
theorem not_connected_sum_struts : ∀ D E : Diagram Empty (Fin 2), ¬ (D.sum E).Connected :=
  fun D E => not_connected_sum D E

/-- The connected sum of two theta graphs is connected. -/
theorem connected_connSum_theta_theta :
    (Diagram.connSum Diagram.theta Diagram.theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).Connected := by
  refine ⟨⟨Sum.inl (Sum.inl 0)⟩, ?_⟩
  have h1 : (Diagram.connSum Diagram.theta Diagram.theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).Linked
      (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)) :=
    Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl 0, 1), rfl, by decide⟩
  have h2 : (Diagram.connSum Diagram.theta Diagram.theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).Linked
      (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 1)) :=
    Relation.ReflTransGen.single ⟨Sum.inl (Sum.inl 0, 0), rfl, by decide⟩
  have h3 : (Diagram.connSum Diagram.theta Diagram.theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).Linked
      (Sum.inl (Sum.inr 1)) (Sum.inl (Sum.inr 0)) :=
    Relation.ReflTransGen.single ⟨Sum.inl (Sum.inr 1, 1), rfl, by decide⟩
  have key : ∀ a : (Fin 2 ⊕ Fin 2) ⊕ (Empty ⊕ Empty),
      (Diagram.connSum Diagram.theta Diagram.theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).Linked
        (Sum.inl (Sum.inl 0)) a := by
    rintro ((v | v) | (e | e))
    · fin_cases v
      · exact Linked.refl _ _
      · exact h1
    · fin_cases v
      · exact h2.trans h3
      · exact h2
    · exact e.elim
    · exact e.elim
  exact fun a b => (key a).symm.trans (key b)

/-- The pairing of the dumbbell. -/
def dumbbellFun : HalfEdge (Fin 2) Empty → HalfEdge (Fin 2) Empty
  | Sum.inl (v, i) => if i = 0 then Sum.inl (v + 1, 0) else Sum.inl (v, -i)
  | Sum.inr e => Sum.inr e

theorem dumbbellFun_involutive : Function.Involutive dumbbellFun := by
  intro x; revert x; decide

/-- The dumbbell: two trivalent vertices joined by one edge, the bridge, on their half-edges `0`,
each of them carrying a loop on its half-edges `1` and `2`. -/
def dumbbell : Diagram (Fin 2) Empty where
  pair := dumbbellFun_involutive.toPerm
  pair_pair := dumbbellFun_involutive
  pair_ne := by decide

/-- The dumbbell is connected. -/
theorem connected_dumbbell : dumbbell.Connected := by
  have h01 : dumbbell.Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have all : ∀ a : Fin 2 ⊕ Empty, dumbbell.Linked (Sum.inl 0) a := by
    rintro (a | e)
    · fin_cases a
      · exact Linked.refl _ _
      · exact h01
    · exact e.elim
  exact fun a b => (all a).symm.trans (all b)

/-- A loop at the removed vertex becomes an edge of the inserted graph: with the triangle inserted
at the vertex `0` of the dumbbell, whose half-edges `1` and `2` form a loop, the vertices `1` and
`2` of the triangle are joined by a second edge, and the bridge ends at the vertex `0` of the
triangle. -/
theorem replaceVertex_triangle_dumbbell_pair :
    (Diagram.replaceVertex dumbbell 0 triangle legsOnVertices_triangle).pair (Sum.inl (Sum.inl 1, 0)) =
        Sum.inl (Sum.inl 2, 0) ∧
      (Diagram.replaceVertex dumbbell 0 triangle legsOnVertices_triangle).pair (Sum.inl (Sum.inl 0, 0)) =
        Sum.inl (Sum.inr ⟨1, by decide⟩, 0) := by
  decide

/-- The side of a vertex of the connected sum of two dumbbells along their bridges. -/
def dumbbellSide (a : (Fin 2 ⊕ Fin 2) ⊕ (Empty ⊕ Empty)) : Bool :=
  decide (a = Sum.inl (Sum.inl 0) ∨ a = Sum.inl (Sum.inr 1))

/-- The connected sum of two connected graphs need not be connected: the connected sum of two
dumbbells along their bridges consists of two dumbbells, the vertex `0` of the first one is not
joined to its vertex `1` any more. -/
theorem not_connected_connSum_dumbbell :
    ¬ (Diagram.connSum dumbbell dumbbell (Sum.inl (0, 0)) (Sum.inl (0, 0))).Connected := by
  rintro ⟨-, h⟩
  have hstep : ∀ x : HalfEdge (Fin 2 ⊕ Fin 2) (Empty ⊕ Empty),
      dumbbellSide (vertexOf
        ((Diagram.connSum dumbbell dumbbell (Sum.inl (0, 0)) (Sum.inl (0, 0))).pair x)) =
        dumbbellSide (vertexOf x) := by
    decide
  have key : ∀ b, (Diagram.connSum dumbbell dumbbell (Sum.inl (0, 0)) (Sum.inl (0, 0))).Linked
      (Sum.inl (Sum.inl 0)) b → dumbbellSide b = true := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl⟩ := hbc
      rw [hstep]
      exact ih
  exact absurd (key _ (h (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 1)))) (by decide)

/-! ### Modulo the relations AS and IHX -/

section Classes

variable {V W U L M N : Type*}

/-- The connected sum is associative: the sum of three graphs along two different half-edges of
the middle one can be formed in either order. -/
theorem connSum_assoc [DecidableEq V] [DecidableEq W] [DecidableEq U] [DecidableEq L]
    [DecidableEq M] [DecidableEq N] (D : Diagram V L) (E : Diagram W M) (F : Diagram U N)
    (x : HalfEdge V L) {y y' : HalfEdge W M} (hy : y ≠ y') (w : HalfEdge U N) :
    connSum D (connSum E F y' w) x (sumEquiv W U M N (Sum.inl y)) =
      (connSum (connSum D E x y) F (sumEquiv V W L M (Sum.inr y')) w).map
        (sumAssocEquiv V W U L M N) :=
  Diagram.connSum_assoc D E F x hy w

/-- Modulo AS and IHX the connected sum of two connected graphs without legs does not depend on
the half-edges along which it is taken, so neither on the two edges that are cut nor on the way
of joining them. -/
theorem cls_connSum_eq [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]
    [Fintype V] [Fintype W] [IsEmpty L] [IsEmpty M] {D : Diagram V L} {E : Diagram W M}
    (hD : D.Connected) (hE : E.Connected) (x x' : HalfEdge V L) (y y' : HalfEdge W M) :
    (connSum D E x y).cls ℚ = (connSum D E x' y').cls ℚ :=
  Diagram.cls_connSum_eq hD hE x x' y y'

/-- If the connected sum of two connected graphs is not connected, then the class of the first
graph vanishes modulo AS and IHX: its cut edge is a bridge. -/
theorem cls_eq_zero_of_connSum_not_connected [DecidableEq V] [DecidableEq W] [DecidableEq L]
    [DecidableEq M] [Fintype V] [IsEmpty L] {D : Diagram V L} {E : Diagram W M}
    (hD : D.Connected) (hE : E.Connected) (x : HalfEdge V L) (y : HalfEdge W M)
    (hC : ¬ (connSum D E x y).Connected) : D.cls ℚ = 0 :=
  Diagram.cls_eq_zero_of_connSum_not_connected hD hE x y hC

/-- Inserting a connected graph at a vertex of a connected graph gives a connected graph. -/
theorem connected_replaceVertex [DecidableEq V] {D : Diagram V L} (hD : D.Connected) (v : V)
    {E : Diagram W (Fin 3)} (hE : E.Connected) (hL : E.LegsOnVertices) :
    (D.replaceVertex v E hL).Connected :=
  hD.replaceVertex v hE

/-- A connected graph with three legs has every leg on a trivalent vertex, so that it can be
inserted at a vertex; in a connected graph the result is connected. -/
theorem exists_connected_replaceVertex [DecidableEq V] {D : Diagram V L} (hD : D.Connected) (v : V)
    {E : Diagram W (Fin 3)} (hE : E.Connected) :
    ∃ hL : E.LegsOnVertices, (D.replaceVertex v E hL).Connected :=
  ⟨hE.legsOnVertices, hD.replaceVertex v hE⟩

/-- Insertion is associative: inserting `F` at the vertex `y` of `E` inside `D` is inserting at
the vertex `x` of `D` the graph `E` with `F` inserted at `y`. -/
theorem replaceVertex_replaceVertex [DecidableEq V] [DecidableEq W] (D : Diagram V L) (x : V)
    {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices) (y : W) {F : Diagram U (Fin 3)}
    (hF : F.LegsOnVertices) :
    ∃ hEF : (E.replaceVertex y F hF).LegsOnVertices,
      ((D.replaceVertex x E hE).replaceVertex (Sum.inl y) F hF).relabel (insertAssocEquiv x y U) =
        D.replaceVertex x (E.replaceVertex y F hF) hEF :=
  ⟨hE.replaceVertex y hF, Diagram.replaceVertex_replaceVertex D x hE y hF⟩

/-- Modulo AS and IHX the insertion in a connected graph of a graph whose class is multiplied by
the sign under the permutations of its three legs does not depend on the vertex. -/
theorem cls_replaceVertex_eq [DecidableEq V] [DecidableEq L] [Fintype V] [Fintype W]
    {D : Diagram V L} (hD : D.Connected) {E : Diagram W (Fin 3)} (hE : E.LegsOnVertices)
    (hσ : ∀ σ : Equiv.Perm (Fin 3), (E.relabelLegs σ).cls ℚ = Equiv.Perm.sign σ • E.cls ℚ)
    (v w : V) : (D.replaceVertex v E hE).cls ℚ = (D.replaceVertex w E hE).cls ℚ := by
  have h := Diagram.insertAt_eq_of_connected (R := ℚ) (u := E.cls ℚ)
    (fun σ => by rw [← Diagram.cls_relabelLegs, hσ]) D hD v w
  rwa [insertAt_cls, insertAt_cls, insertCls_of_legsOnVertices _ _ hE,
    insertCls_of_legsOnVertices _ _ hE] at h

/-- The insertion of diagrams, taken linearly and modulo AS and IHX, is the action of Vogel's
`Λ`: an element of `Λ` that is a combination of classes of diagrams sends the class of a connected
graph to the same combination of the graphs with those diagrams inserted, at whichever vertex. -/
theorem act_cls_eq_sum_replaceVertex [DecidableEq V] [DecidableEq L] [Fintype V] {ι : Type*}
    [Fintype ι] [Fintype W] (u : Lambda) (c : ι → ℚ) (E : ι → Diagram W (Fin 3))
    (hE : ∀ k, (E k).LegsOnVertices) (hu : Lambda.val u = ∑ k, c k • (E k).cls ℚ)
    {D : Diagram V L} (hD : D.Connected) (v : V) :
    Lambda.act L u (D.cls ℚ) = ∑ k, c k • (D.replaceVertex v (E k) (hE k)).cls ℚ := by
  rw [Lambda.act_cls u D hD v, hu, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, insertAt_cls, insertCls_of_legsOnVertices _ _ (hE k)]

end Classes

end OperationsSanity

end Jacobi
