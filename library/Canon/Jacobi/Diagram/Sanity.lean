import Canon.Jacobi.Diagram
import Canon.Lemmas.Checks.JacobiKontsevich.UniTrivalentGraph
import Canon.Topology.Knot.FiniteType.JacobiDiagram
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Tests of `Jacobi.Diagram`

The handshake count, the smallest graphs, sets of vertices and legs that carry no graph (among
them all infinite sets: a graph is finite), the components and connectedness of a graph, the
effect of the transport operations on the edges, and isomorphism of graphs: rotating the
half-edges at a vertex is harmless, exchanging two is not. With its legs put at points of a type,
a graph is a `UniTrivalentGraph` of the same degree, strict when every component has a leg. The
diagrams are exactly the finite graphs, given by vertices and edges, with vertices of valence one
and three and a cyclic order at each vertex.
-/

namespace Jacobi

namespace DiagramSanity

section Count

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

/-- The half-edges of a graph are matched in pairs, so their number is even. -/
theorem even_card_halfEdge (D : Diagram V L) : Even (Fintype.card (HalfEdge V L)) := by
  have h2 : D.pair ^ 2 = 1 := by
    ext x
    simp [pow_two]
  have hs : D.pair.support = Finset.univ := by
    ext x
    simp [D.pair_ne]
  have h := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ] at h
  exact even_iff_two_dvd.mpr h

/-- The handshake count: a uni-trivalent graph has an even number of vertices, trivalent and
univalent together. -/
theorem even_card_vertices (D : Diagram V L) : Even (Fintype.card V + Fintype.card L) := by
  have h := even_card_halfEdge D
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [Nat.even_add] at h ⊢
  rw [← h, Nat.even_mul]
  have h3 : ¬ Even 3 := by decide
  simp [h3]

end Count

section Finiteness

variable {V L : Type*}

/-- A graph is finite: no graph has infinitely many trivalent vertices. -/
theorem isEmpty_of_infinite_vertices [Infinite V] : IsEmpty (Diagram V L) :=
  ⟨fun D => haveI := D.finite_vertices; not_finite V⟩

/-- A graph is finite: no graph has infinitely many legs. -/
theorem isEmpty_of_infinite_legs [Infinite L] : IsEmpty (Diagram V L) :=
  ⟨fun D => haveI := D.finite_legs; not_finite L⟩

/-- No graph has the natural numbers as its trivalent vertices. -/
theorem isEmpty_nat_vertices : IsEmpty (Diagram ℕ Empty) :=
  isEmpty_of_infinite_vertices

/-- No graph has the natural numbers as its legs, although they can be matched in pairs: an
infinite family of struts is not a graph. -/
theorem isEmpty_nat_legs : IsEmpty (Diagram Empty ℕ) :=
  isEmpty_of_infinite_legs

/-- The handshake count on any sets of vertices and legs: the vertices of a graph, trivalent and
univalent together, are finite and even in number, so that half their number, the degree of the
graph, is a natural number. -/
theorem even_natCard_vertices (D : Diagram V L) : Even (Nat.card V + Nat.card L) := by
  classical
  have := D.finite_vertices
  have := D.finite_legs
  have := Fintype.ofFinite V
  have := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact even_card_vertices D

/-- The trivalent vertices of a graph can be counted: if the graph has a trivalent vertex, then
their number `Nat.card V`, which is zero on an infinite set, is positive. -/
theorem natCard_pos_of_nonempty (D : Diagram V L) [Nonempty V] : 0 < Nat.card V :=
  haveI := D.finite_vertices
  Nat.card_pos

end Finiteness

/-- The strut: no trivalent vertex, and one edge joining the two legs. -/
def strut : Diagram Empty (Fin 2) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- The theta graph: two trivalent vertices joined by three edges, half-edge `i` of the one to
half-edge `i` of the other. -/
def thetaGraph : Diagram (Fin 2) Empty where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 0)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 1))
    * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 2))
  pair_pair := by decide
  pair_ne := by decide

/-- The empty graph: no vertex and no edge. -/
def emptyGraph : Diagram Empty Empty where
  pair := Equiv.refl _
  pair_pair _ := rfl
  pair_ne x := isEmptyElim x

/-- There is exactly one graph without vertices, the empty graph. -/
theorem existsUnique_empty : ∃! _D : Diagram Empty Empty, True :=
  ⟨emptyGraph, trivial, fun _ _ => Diagram.ext fun x => isEmptyElim x⟩

/-- The strut is the only graph with two legs and no trivalent vertex. -/
theorem eq_strut (D : Diagram Empty (Fin 2)) : D = strut := by
  have key : ∀ x : HalfEdge Empty (Fin 2), D.pair x = strut.pair x := by
    have h0 := D.pair_ne (Sum.inr 0)
    have h1 := D.pair_ne (Sum.inr 1)
    rintro (⟨v, -⟩ | l)
    · exact v.elim
    · rcases h : D.pair (Sum.inr l) with ⟨v, -⟩ | m
      · exact v.elim
      · fin_cases l <;> fin_cases m <;> simp_all [strut]
  exact Diagram.ext key

/-- No graph has one trivalent vertex and no leg: its three half-edges cannot be matched. -/
theorem isEmpty_one_vertex : IsEmpty (Diagram (Fin 1) Empty) :=
  ⟨fun D => by simpa using even_card_vertices D⟩

/-- No graph has a single leg and no trivalent vertex. -/
theorem isEmpty_one_leg : IsEmpty (Diagram Empty (Fin 1)) :=
  ⟨fun D => by simpa using even_card_vertices D⟩

/-- A closed trivalent graph has an even number of vertices. -/
theorem even_card_of_closed {n : ℕ} (D : Diagram (Fin n) Empty) : Even n := by
  simpa using even_card_vertices D

/-- A graph with three legs has an odd number of trivalent vertices. -/
theorem odd_card_of_three_legs {n : ℕ} (D : Diagram (Fin n) (Fin 3)) : Odd n := by
  have h := even_card_vertices D
  rw [Fintype.card_fin, Fintype.card_fin, Nat.even_add] at h
  rw [← Nat.not_even_iff_odd, h]
  decide

/-- The lollipop: one trivalent vertex that carries a self-loop, and one leg. -/
def lollipop : Diagram (Fin 1) (Fin 1) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))
  pair_pair := by decide
  pair_ne := by decide

/-- Self-loops are allowed: in the lollipop an edge joins two half-edges of the vertex. -/
theorem lollipop_loop : lollipop.pair (Sum.inl (0, 1)) = Sum.inl (0, 2) := by
  decide

/-- The tripod: one trivalent vertex, whose half-edge `i` is joined to the leg `i`. -/
def tripodGraph : Diagram (Fin 1) (Fin 3) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (0, 1)) (Sum.inr 1)
    * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 2)
  pair_pair := by decide
  pair_ne := by decide

theorem tripodGraph_pair : ∀ i : Fin 3, tripodGraph.pair (Sum.inl (0, i)) = Sum.inr i := by
  decide

/-- The wheel with two spokes: a rim through two trivalent vertices, and a leg on the first
half-edge of each, so that the rim is a double edge. -/
def twoWheel : Diagram (Fin 2) (Fin 2) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) * Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1)
    * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 1))
  pair_pair := by decide
  pair_ne := by decide

/-- The rim of the wheel with two spokes is a double edge. -/
theorem twoWheel_rim : twoWheel.pair (Sum.inl (0, 1)) = Sum.inl (1, 2) ∧
    twoWheel.pair (Sum.inl (0, 2)) = Sum.inl (1, 1) := by
  decide

/-- Multiple edges are allowed: the two vertices of the theta graph are joined by three edges. -/
theorem thetaGraph_multiple_edges :
    ∀ i : Fin 3, thetaGraph.pair (Sum.inl (0, i)) = Sum.inl (1, i) := by
  decide

section Degree

variable {V L : Type*} [Fintype V] [Fintype L]

/-- The degree of a graph: half the number of its vertices, trivalent and univalent. -/
def degree (_ : Diagram V L) : ℕ := (Fintype.card V + Fintype.card L) / 2

/-- The number of vertices of a graph is twice its degree. -/
theorem two_mul_degree [DecidableEq V] [DecidableEq L] (D : Diagram V L) :
    2 * degree D = Fintype.card V + Fintype.card L :=
  Nat.two_mul_div_two_of_even (even_card_vertices D)

/-- The strut, the theta graph and the lollipop have degree one, the tripod has degree two. -/
theorem degree_values :
    degree strut = 1 ∧ degree thetaGraph = 1 ∧ degree lollipop = 1 ∧ degree tripodGraph = 2 := by
  simp [degree]

end Degree

section Components

variable {V L : Type*}

/-- Two half-edges are adjacent when they are the two halves of an edge or lie at one trivalent
vertex. -/
def Adjacent (D : Diagram V L) (x y : HalfEdge V L) : Prop :=
  D.pair x = y ∨ ∃ (v : V) (i j : Fin 3), x = Sum.inl (v, i) ∧ y = Sum.inl (v, j)

/-- Every connected component of the graph contains a leg: from every half-edge a leg is reached
along edges and through vertices. These are the open Jacobi diagrams among all uni-trivalent
graphs. -/
def HasLegInEveryComponent (D : Diagram V L) : Prop :=
  ∀ x : HalfEdge V L, ∃ l : L, Relation.ReflTransGen (Adjacent D) x (Sum.inr l)

/-- A graph without legs that has a trivalent vertex, such as the theta graph, has a component
without legs. -/
theorem not_hasLegInEveryComponent_of_isEmpty [IsEmpty L] (D : Diagram V L) (v : V) :
    ¬ HasLegInEveryComponent D := fun h => by
  obtain ⟨l, -⟩ := h (Sum.inl (v, 0))
  exact isEmptyElim l

theorem not_hasLegInEveryComponent_thetaGraph : ¬ HasLegInEveryComponent thetaGraph :=
  not_hasLegInEveryComponent_of_isEmpty thetaGraph 0

/-- Every component of the tripod contains a leg. -/
theorem hasLegInEveryComponent_tripodGraph : HasLegInEveryComponent tripodGraph := by
  rintro (⟨v, i⟩ | l)
  · have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    exact ⟨i, Relation.ReflTransGen.single (Or.inl (tripodGraph_pair i))⟩
  · exact ⟨l, Relation.ReflTransGen.refl⟩

/-- Every component of the lollipop contains a leg, although it carries a self-loop. -/
theorem hasLegInEveryComponent_lollipop : HasLegInEveryComponent lollipop := by
  have h0 : Relation.ReflTransGen (Adjacent lollipop) (Sum.inl (0, 0)) (Sum.inr 0) :=
    Relation.ReflTransGen.single (Or.inl (by decide))
  rintro (⟨v, i⟩ | l)
  · have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    exact ⟨0, Relation.ReflTransGen.head (Or.inr ⟨0, i, 0, rfl, rfl⟩) h0⟩
  · exact ⟨l, Relation.ReflTransGen.refl⟩

/-- Every component of the wheel with two spokes contains a leg, and its degree is two. -/
theorem hasLegInEveryComponent_twoWheel :
    HasLegInEveryComponent twoWheel ∧ degree twoWheel = 2 := by
  refine ⟨?_, by simp [degree]⟩
  have hleg : ∀ v : Fin 2, twoWheel.pair (Sum.inl (v, 0)) = Sum.inr v := by decide
  rintro (⟨v, i⟩ | l)
  · exact ⟨v, Relation.ReflTransGen.head (Or.inr ⟨v, i, 0, rfl, rfl⟩)
      (Relation.ReflTransGen.single (Or.inl (hleg v)))⟩
  · exact ⟨l, Relation.ReflTransGen.refl⟩

/-- The graph is connected: the graph on its half-edges, in which two half-edges are joined when
they are adjacent, is connected. With the legs numbered, the connected graphs are the fixed
diagrams among all uni-trivalent graphs. -/
def IsConnected (D : Diagram V L) : Prop :=
  (SimpleGraph.fromRel (Adjacent D)).Connected

/-- Adjacency of half-edges is symmetric. -/
theorem adjacent_symm (D : Diagram V L) {x y : HalfEdge V L} (h : Adjacent D x y) :
    Adjacent D y x := by
  rcases h with h | ⟨v, i, j, rfl, rfl⟩
  · exact Or.inl (by rw [← h, D.pair_pair])
  · exact Or.inr ⟨v, j, i, rfl, rfl⟩

/-- A graph is connected exactly when it has a half-edge and any two of its half-edges are joined
along edges and through vertices. -/
theorem isConnected_iff (D : Diagram V L) :
    IsConnected D ↔
      Nonempty (HalfEdge V L) ∧ ∀ x y : HalfEdge V L, Relation.ReflTransGen (Adjacent D) x y := by
  have key : ∀ x y : HalfEdge V L, (SimpleGraph.fromRel (Adjacent D)).Reachable x y ↔
      Relation.ReflTransGen (Adjacent D) x y := by
    intro x y
    rw [SimpleGraph.reachable_iff_reflTransGen]
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases ((SimpleGraph.fromRel_adj (Adjacent D) _ _).mp hbc).2 with h' | h'
        · exact ih.tail h'
        · exact ih.tail (adjacent_symm D h')
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        by_cases hne : b = c
        · exact hne ▸ ih
        · exact ih.tail ((SimpleGraph.fromRel_adj (Adjacent D) b c).mpr ⟨hne, Or.inl hbc⟩)
  constructor
  · intro h
    exact ⟨h.nonempty, fun x y => (key x y).mp (h.preconnected x y)⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun x y => (key x y).mpr (h x y)⟩

/-- In a connected graph with a leg, every component contains a leg: the fixed diagrams with at
least one leg are open Jacobi diagrams. -/
theorem IsConnected.hasLegInEveryComponent {D : Diagram V L} (h : IsConnected D) (l : L) :
    HasLegInEveryComponent D :=
  fun x => ⟨l, ((isConnected_iff D).mp h).2 x (Sum.inr l)⟩

/-- The theta graph is connected. -/
theorem isConnected_thetaGraph : IsConnected thetaGraph := by
  refine (isConnected_iff _).mpr ⟨⟨Sum.inl (0, 0)⟩, ?_⟩
  have hback : ∀ j : Fin 3, thetaGraph.pair (Sum.inl (1, j)) = Sum.inl (0, j) := by decide
  rintro (⟨v, i⟩ | l) (⟨w, j⟩ | m)
  · have h1 : Relation.ReflTransGen (Adjacent thetaGraph) (Sum.inl (v, i)) (Sum.inl (v, j)) :=
      Relation.ReflTransGen.single (Or.inr ⟨v, i, j, rfl, rfl⟩)
    fin_cases v <;> fin_cases w
    · exact h1
    · exact h1.tail (Or.inl (thetaGraph_multiple_edges j))
    · exact h1.tail (Or.inl (hback j))
    · exact h1
  · exact m.elim
  · exact l.elim
  · exact l.elim

/-- The tripod is connected. -/
theorem isConnected_tripodGraph : IsConnected tripodGraph := by
  refine (isConnected_iff _).mpr ⟨⟨Sum.inl (0, 0)⟩, ?_⟩
  have hto : ∀ x : HalfEdge (Fin 1) (Fin 3),
      Relation.ReflTransGen (Adjacent tripodGraph) x (Sum.inl (0, 0)) := by
    rintro (⟨v, i⟩ | l)
    · have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      exact Relation.ReflTransGen.single (Or.inr ⟨0, i, 0, rfl, rfl⟩)
    · have hl : tripodGraph.pair (Sum.inr l) = Sum.inl (0, l) := by
        rw [← tripodGraph_pair l, Diagram.pair_pair]
      exact Relation.ReflTransGen.head (Or.inl hl)
        (Relation.ReflTransGen.single (Or.inr ⟨0, l, 0, rfl, rfl⟩))
  have hsymm : ∀ x y : HalfEdge (Fin 1) (Fin 3),
      Relation.ReflTransGen (Adjacent tripodGraph) x y →
        Relation.ReflTransGen (Adjacent tripodGraph) y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (adjacent_symm _ hbc) ih
  exact fun x y => (hto x).trans (hsymm _ _ (hto y))

/-- Two disjoint struts: four legs, the first two joined by an edge and the last two by another. -/
def twoStruts : Diagram Empty (Fin 4) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1) * Equiv.swap (Sum.inr 2) (Sum.inr 3)
  pair_pair := by decide
  pair_ne := by decide

/-- Every component of the two struts contains a leg. -/
theorem hasLegInEveryComponent_twoStruts : HasLegInEveryComponent twoStruts := by
  rintro (⟨v, -⟩ | l)
  · exact v.elim
  · exact ⟨l, Relation.ReflTransGen.refl⟩

/-- The two struts are not connected: no chain joins a leg of the one to a leg of the other. So
connectedness is not part of `Jacobi.Diagram`; it is the property `IsConnected`. -/
theorem not_isConnected_twoStruts : ¬ IsConnected twoStruts := by
  intro h
  have h02 := ((isConnected_iff _).mp h).2 (Sum.inr 0) (Sum.inr 2)
  let side : HalfEdge Empty (Fin 4) → Prop := fun x => x = Sum.inr 0 ∨ x = Sum.inr 1
  have hstep : ∀ x y : HalfEdge Empty (Fin 4), Adjacent twoStruts x y → side x → side y := by
    rintro x y (hxy | ⟨v, -⟩) hx
    · subst hxy
      rcases hx with rfl | rfl
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
    · exact v.elim
  have hall : ∀ y : HalfEdge Empty (Fin 4),
      Relation.ReflTransGen (Adjacent twoStruts) (Sum.inr 0) y → side y := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hbc ih => exact hstep _ _ hbc ih
  rcases hall _ h02 with h' | h'
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)

end Components

section Linking

variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L] {α : Type*}

/-- A graph whose legs are put at distinct points of `α` is a uni-trivalent graph on `α` in the
sense of `UniTrivalentGraph`: the same half-edges and edges, the rotation `i ↦ i + 1` at each
trivalent vertex, and the point `ι l` as the foot of the leg `l`. -/
def toUniTrivalentGraph (D : Diagram V L) (ι : L ↪ α) : UniTrivalentGraph α where
  HalfEdge := HalfEdge V L
  pair := D.pair
  pair_pair := D.pair_pair
  pair_ne := D.pair_ne
  rot := Sum.map (fun p => (p.1, p.2 + 1)) id
  rot_rot_rot := by
    rintro (⟨v, i⟩ | l)
    · simp only [Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq, true_and]
      revert i; decide
    · rfl
  foot := Sum.elim (fun _ => none) (fun l => some (ι l))
  rot_eq_of_foot := by
    rintro (⟨v, i⟩ | l) a h
    · simp at h
    · rfl
  foot_injective := by
    rintro (⟨v, i⟩ | l) (⟨w, j⟩ | m) a h h' <;> simp at h h'
    exact congrArg Sum.inr (ι.injective (h.trans h'.symm))

/-- The two encodings have the same degree. -/
theorem toUniTrivalentGraph_degree (D : Diagram V L) (ι : L ↪ α) :
    (toUniTrivalentGraph D ι).degree = degree D := by
  have key : ∀ {X Y : Type} [Fintype X] [Fintype Y] (p : X → Prop) [DecidablePred p] (e : Y → X),
      Function.Injective e → (∀ x, p x ↔ ∃ y, e y = x) →
        (Finset.univ.filter p).card = Fintype.card Y := by
    intro X Y _ _ p _ e he hp
    rw [← Finset.card_univ]
    refine (Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => he h) ?_).symm
    · intro y _; simp [hp]
    · intro x hx; simpa [hp] using hx
  unfold UniTrivalentGraph.degree degree
  rw [key (fun h => (toUniTrivalentGraph D ι).rot h = h) Sum.inr Sum.inr_injective,
    key (fun h => (toUniTrivalentGraph D ι).rot h ≠ h) Sum.inl Sum.inl_injective, Fintype.card_prod,
    Fintype.card_fin, Nat.mul_div_cancel _ (by decide : (0 : ℕ) < 3), Nat.add_comm]
  · rintro (⟨v, i⟩ | l) <;> simp [toUniTrivalentGraph]
  · rintro (⟨v, i⟩ | l) <;> simp [toUniTrivalentGraph]

/-- The graph on `α` is strict exactly when every component of the graph has a leg. -/
theorem toUniTrivalentGraph_isStrict_iff (D : Diagram V L) (ι : L ↪ α) :
    (toUniTrivalentGraph D ι).IsStrict ↔ HasLegInEveryComponent D := by
  let G := toUniTrivalentGraph D ι
  let R : HalfEdge V L → HalfEdge V L → Prop := fun a b => b = G.pair a ∨ b = G.rot a
  have key : ∀ x y, Relation.ReflTransGen R x y ↔
      Relation.ReflTransGen (Adjacent D) x y := by
    intro x y
    constructor <;> intro h <;> induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih => ?_
    · rcases hab with rfl | rfl
      · exact ih.tail (Or.inl rfl)
      · rcases a with ⟨v, i⟩ | l
        · exact ih.tail (Or.inr ⟨v, i, i + 1, rfl, rfl⟩)
        · exact ih
    · rcases hab with h | ⟨v, i, j, rfl, rfl⟩
      · exact ih.tail (Or.inl h.symm)
      · have hstep : ∀ k : Fin 3, Relation.ReflTransGen R (Sum.inl (v, k)) (Sum.inl (v, k + 1)) :=
          fun k => Relation.ReflTransGen.single (Or.inr rfl)
        have hfin : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
        have hk := hfin i j
        rcases hk with rfl | rfl | rfl
        · exact ih
        · exact ih.trans (hstep i)
        · exact ih.trans ((hstep i).trans (hstep (i + 1)))
  constructor
  · rintro ⟨-, h⟩ x
    obtain ⟨y, hy, hxy⟩ := h x
    rcases y with ⟨v, i⟩ | l
    · exact absurd rfl hy
    · exact ⟨l, (key _ _).mp hxy⟩
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · rintro (⟨v, i⟩ | l) hx
      · exact absurd hx (by simp [toUniTrivalentGraph])
      · simp [toUniTrivalentGraph]
    · obtain ⟨l, hl⟩ := h x
      exact ⟨Sum.inr l, by simp [toUniTrivalentGraph], (key _ _).mpr hl⟩

end Linking

section Graph

universe u

open Checks.UniTrivalentGraph

/-- Every finite graph each of whose vertices is univalent or trivalent, with a cyclic order of
the ends of edges at every vertex, is a diagram. The graph has the vertices `P` and the edges `E`:
the edge `a` joins `vertex (a, 0)` to `vertex (a, 1)`, every vertex has one or three ends of
edges, and `next` runs through the ends at a vertex in their cyclic order. The vertices, the
half-edges, the edges and the cyclic orders of the diagram are those of the graph. -/
theorem exists_diagram_of_graph {P : Type u} {E : Type*} [Finite P] (vertex : E × Fin 2 → P)
    (hcard : ∀ p, Nat.card {x // vertex x = p} = 1 ∨ Nat.card {x // vertex x = p} = 3)
    (next : Equiv.Perm (E × Fin 2)) (hnext : ∀ x y, next.SameCycle x y ↔ vertex x = vertex y) :
    ∃ (V L : Type u) (D : Diagram V L) (f : P ≃ V ⊕ L) (e : E × Fin 2 ≃ HalfEdge V L),
      (∀ x, f (vertex x) = Sum.map Prod.fst id (e x)) ∧ (∀ a, D.pair (e (a, 0)) = e (a, 1)) ∧
        ∀ x, e (next x) = Sum.map (fun h => (h.1, h.2 + 1)) id (e x) := by
  obtain ⟨V, L, D, f, e, h⟩ := exists_diagram ⟨vertex, hcard, next, hnext⟩
  exact ⟨V, L, D, f, e, h.vertex, h.pair, h.next⟩

/-- Conversely every diagram is such a graph: its vertices are the trivalent vertices and the
legs, and its edges are the pairs of half-edges that `pair` exchanges. -/
theorem exists_graph_of_diagram {V L : Type u} (D : Diagram V L) :
    ∃ (E : Type u) (vertex : E × Fin 2 → V ⊕ L) (next : Equiv.Perm (E × Fin 2))
      (e : E × Fin 2 ≃ HalfEdge V L),
      (∀ p, Nat.card {x // vertex x = p} = 1 ∨ Nat.card {x // vertex x = p} = 3) ∧
        (∀ x y, next.SameCycle x y ↔ vertex x = vertex y) ∧
        (∀ x, vertex x = Sum.map Prod.fst id (e x)) ∧ (∀ a, D.pair (e (a, 0)) = e (a, 1)) ∧
        ∀ x, e (next x) = Sum.map (fun h => (h.1, h.2 + 1)) id (e x) := by
  obtain ⟨E, G, e, h⟩ := exists_orientedGraph D
  exact ⟨E, G.vertex, G.next, e, G.card_ends, G.sameCycle_iff, h.vertex, h.pair, h.next⟩

end Graph

section Transport

variable {V W L : Type*}

section

variable [DecidableEq V] [DecidableEq L]

/-- Letting a transposition of two half-edges act exchanges their partners. -/
theorem conj_swap_pair_left (D : Diagram V L) {a b : HalfEdge V L} (h : D.pair b ≠ a) :
    (D.conj (Equiv.swap a b)).pair a = D.pair b := by
  have hb : D.pair b ≠ b := D.pair_ne b
  simp [Diagram.conj, Equiv.swap_apply_of_ne_of_ne h hb]

/-- Letting a transposition of two half-edges act does not change the other edges. -/
theorem conj_swap_pair_of_ne (D : Diagram V L) {a b x : HalfEdge V L} (hxa : x ≠ a)
    (hxb : x ≠ b) (hpa : D.pair x ≠ a) (hpb : D.pair x ≠ b) :
    (D.conj (Equiv.swap a b)).pair x = D.pair x := by
  simp [Diagram.conj, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hpa hpb]

/-- Exchanging the two halves of one edge does not change the graph. -/
theorem conj_swap_of_pair (D : Diagram V L) {a b : HalfEdge V L} (h : D.pair a = b) :
    D.conj (Equiv.swap a b) = D := by
  have h' : D.pair b = a := by rw [← h, D.pair_pair]
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp [Diagram.conj, h, h']
  · by_cases hxb : x = b
    · subst hxb
      simp [Diagram.conj, h, h']
    · have hpa : D.pair x ≠ a := fun e => hxb (by rw [← h, ← e, D.pair_pair])
      have hpb : D.pair x ≠ b := fun e => hxa (by rw [← h', ← e, D.pair_pair])
      exact conj_swap_pair_of_ne D hxa hxb hpa hpb

end

/-- Renaming the trivalent vertices carries the edges along: the half-edges `(v, i)` and `(w, j)`
form an edge exactly when `(f v, i)` and `(f w, j)` form an edge of the renamed graph. -/
theorem relabel_pair_iff (f : V ≃ W) (D : Diagram V L) (v w : V) (i j : Fin 3) :
    (D.relabel f).pair (Sum.inl (f v, i)) = Sum.inl (f w, j) ↔
      D.pair (Sum.inl (v, i)) = Sum.inl (w, j) := by
  rw [Diagram.relabel_pair_inl]
  constructor
  · intro h
    have h2 : Diagram.vertexEquiv L f (D.pair (Sum.inl (v, i))) = Diagram.vertexEquiv L f (Sum.inl (w, j)) := h
    exact (Diagram.vertexEquiv L f).injective h2
  · intro h
    rw [h]
    rfl

end Transport

section Isomorphism

variable {V W L : Type*}

/-- The bijection of half-edges given by a bijection `f` of the trivalent vertices and a rotation
`r v` of the three half-edges at each vertex `v`: the half-edge `(v, i)` goes to `(f v, i + r v)`
and the legs stay. These are the bijections of half-edges that respect the vertices, the legs and
the cyclic order at each vertex. -/
def rotateEquiv (L : Type*) (f : V ≃ W) (r : V → Fin 3) : HalfEdge V L ≃ HalfEdge W L :=
  Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) (Equiv.refl L)

/-- Two graphs with the same legs are isomorphic when a bijection of the trivalent vertices,
together with a rotation of the half-edges at each vertex, carries the edges of the first to the
edges of the second: an isomorphism of graphs that fixes the legs and preserves the cyclic order
at each trivalent vertex. -/
def Isomorphic (D : Diagram V L) (E : Diagram W L) : Prop :=
  ∃ (f : V ≃ W) (r : V → Fin 3), D.map (rotateEquiv L f r) = E

/-- Renaming the trivalent vertices gives an isomorphic graph. -/
theorem isomorphic_relabel (f : V ≃ W) (D : Diagram V L) : Isomorphic D (D.relabel f) := by
  refine ⟨f, fun _ => 0, ?_⟩
  have h : rotateEquiv L f (fun _ => 0) = Diagram.vertexEquiv L f := by
    ext x
    rcases x with ⟨v, i⟩ | l
    · simp [rotateEquiv]
    · rfl
  rw [h]
  rfl

/-- The theta graph with the half-edges at its second vertex rotated: half-edge `i` of the first
vertex is joined to half-edge `i + 1` of the second. -/
def thetaRotated : Diagram (Fin 2) Empty where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (1, 1)) * Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2))
    * Equiv.swap (Sum.inl (0, 2)) (Sum.inl (1, 0))
  pair_pair := by decide
  pair_ne := by decide

/-- The rotated theta graph joins other half-edges than the theta graph. -/
theorem thetaRotated_ne : thetaRotated ≠ thetaGraph := by
  intro h
  have h2 := congrArg (fun D => D.pair (Sum.inl (0, 0))) h
  revert h2
  decide

/-- Rotating the half-edges at a vertex gives an isomorphic graph: only the cyclic order of the
three half-edges at a vertex matters, not which of them is listed first. -/
theorem isomorphic_thetaGraph_thetaRotated : Isomorphic thetaGraph thetaRotated := by
  refine ⟨Equiv.refl _, ![0, 1], ?_⟩
  ext x
  revert x
  decide

/-- Exchanging two half-edges at one vertex of the theta graph reverses the cyclic order there, and
the graph obtained is not isomorphic to the theta graph. -/
theorem not_isomorphic_thetaGraph_conj_swap :
    ¬ Isomorphic thetaGraph
      (Diagram.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) thetaGraph) := by
  rintro ⟨f, r, h⟩
  have key : ∀ (a b : Fin 2) (s t : Fin 3), a ≠ b →
      ¬ ∀ i : Fin 3, (Diagram.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) thetaGraph).pair
        (Sum.inl (a, i + s)) = Sum.inl (b, i + t) := by
    decide
  refine key (f 0) (f 1) (r 0) (r 1) (fun h01 => absurd (f.injective h01) (by decide)) fun i => ?_
  rw [← h]
  exact (Diagram.map_pair_apply (rotateEquiv Empty f r) thetaGraph (Sum.inl (0, i))).trans
    (congrArg (rotateEquiv Empty f r) (thetaGraph_multiple_edges i))

end Isomorphism

/-- In the theta graph with its vertices exchanged the same half-edges are joined. -/
theorem thetaGraph_relabel_swap : Diagram.relabel (Equiv.swap 0 1) thetaGraph = thetaGraph := by
  ext x
  revert x
  decide

/-- Letting the half-edges `(0, 1)` and `(0, 2)` of the theta graph exchange their partners gives
another graph. -/
theorem thetaGraph_conj_swap_ne :
    Diagram.conj (Equiv.swap (Sum.inl (0, 1)) (Sum.inl (0, 2))) thetaGraph ≠ thetaGraph := by
  intro h
  have h2 := congrArg (fun D => D.pair (Sum.inl (0, 1))) h
  revert h2
  decide

end DiagramSanity

end Jacobi
