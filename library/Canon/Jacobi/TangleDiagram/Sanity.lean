import Canon.Jacobi.TangleDiagram
import Canon.Jacobi.TangleSpace
import Canon.Jacobi.DiagramEquivalence
import Canon.Jacobi.SupportDiagramClass
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.AttachingPoints
import Canon.Lemmas.Jacobi.ChordDegree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype

/-!
# Tests for Jacobi diagrams on a skeleton

Concrete diagrams (the strut, the lollipop, the tripod, the two chord diagrams with two chords, a
diagram with legs on two sites, a diagram with a site without legs, the lollipop on a fork), their
degrees and numbers of legs, and the general facts that make the structure a diagram: every leg
sits at exactly one site, once; a diagram meets finitely many intervals, whatever the set of
sites; the number of vertices is even; a diagram without legs has no trivalent vertex; every
connected component has a leg, which need not be adjacent to each of its trivalent vertices; a
diagram whose legs are joined in pairs by chords has no trivalent vertex; the degree does not
depend on the names of the vertices; a diagram of degree one has the vertices of the strut or of
the lollipop.

A diagram is presented with choices: names for the vertices and legs, a slot for each of the three
half-edges at a trivalent vertex, a starting point on each circle of the skeleton, an order for
free legs. `SameDiagram κ D E` says that `D` and `E` differ only by these choices, for a skeleton
whose sites have the kinds `κ`; it is an equivalence relation, and presentations of one diagram
have the same degree, the same numbers of legs and the same class in the space of diagrams. The
choices that are not part of a diagram are shown harmless one by one (the slots at a vertex, the
cut of a circle, the order of free legs), and those that are part of it are shown to matter: the
cyclic order at a trivalent vertex (the tripod on a circle and its mirror image, which agree for
free legs) and the order of the legs along an interval (a diagram on a segment and a circle, which
is a mixed diagram when its second site is read as a free colour). On a skeleton of intervals and
circles the chord diagrams with `n` chords span the part of degree `n` of the space of diagrams.

Last, the source's notion is given back for an arbitrary skeleton: up to `Equivalent circle` the
diagrams are the chord diagrams with support (`Jacobi.SupportDiagram circle`) in which every
trivalent vertex is joined to the skeleton, each once; and they are the uni-trivalent graphs that
contain their skeleton as an oriented subgraph (`SkeletonGraph`), up to the isomorphisms that
preserve the skeleton and the cyclic orders off it.
-/

namespace Jacobi

namespace TangleDiagramTest

open Diagram

/-! ### Concrete diagrams -/

/-- The strut: one edge joining two legs, seen as an open diagram or as a chord. -/
def strut : TangleDiagram Unit where
  V := Empty
  L := Fin 2
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1)
      pair_pair := by rintro (⟨v, _⟩ | l) <;> simp
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · fin_cases l <;> simp }
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- The tripod: one trivalent vertex whose half-edge in slot `i` is joined to the leg `i`. -/
def tripod : TangleDiagram Unit where
  V := Unit
  L := Fin 3
  graph :=
    { pair := (Equiv.sumCongr (Equiv.punitProd (Fin 3)) (Equiv.punitProd (Fin 3)).symm).trans
        (Equiv.sumComm _ _)
      pair_pair := by rintro (⟨v, i⟩ | l) <;> rfl
      pair_ne := by rintro (⟨v, i⟩ | l) <;> simp }
  legs := fun _ => [0, 1, 2]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The chord diagram with two chords joining the legs `p 0`, `p 1` and `p 2`, `p 3`, the four
legs being met in the order `0, 1, 2, 3` along the skeleton. -/
def chords (σ : Equiv.Perm (Fin 4)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    TangleDiagram Unit where
  V := Empty
  L := Fin 4
  graph :=
    { pair := Equiv.sumCongr (Equiv.refl _) σ
      pair_pair := by rintro (⟨v, _⟩ | l) <;> simp [h]
      pair_ne := by
        rintro (⟨v, _⟩ | l)
        · exact v.elim
        · simpa using h' l }
  legs := fun _ => [0, 1, 2, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- Two chords side by side: `0 — 1` and `2 — 3`. -/
def parallelChords : TangleDiagram Unit :=
  chords (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

/-- Two crossing chords: `0 — 2` and `1 — 3`. -/
def crossedChords : TangleDiagram Unit :=
  chords (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

/-- The pairing of the diagram `H`: an edge joins the two trivalent vertices, the first vertex
carries the legs `0`, `1` and the second the legs `2`, `3`. -/
def hPair : HalfEdge (Fin 2) (Fin 4) → HalfEdge (Fin 2) (Fin 4)
  | Sum.inl (v, 0) => Sum.inl (1 - v, 0)
  | Sum.inl (v, 1) => Sum.inr (Fin.castLE (by decide) v * 2)
  | Sum.inl (v, 2) => Sum.inr (Fin.castLE (by decide) v * 2 + 1)
  | Sum.inr 0 => Sum.inl (0, 1)
  | Sum.inr 1 => Sum.inl (0, 2)
  | Sum.inr 2 => Sum.inl (1, 1)
  | Sum.inr 3 => Sum.inl (1, 2)

/-- The diagram `H` with the legs of its first vertex at the site `true` and those of the second
at the site `false`. -/
def hDiagram : TangleDiagram Bool where
  V := Fin 2
  L := Fin 4
  graph :=
    { pair := ⟨hPair, hPair, by decide, by decide⟩
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun s => if s then [0, 1] else [2, 3]
  legs_nodup := by decide
  legs_disjoint := fun s t h => by cases s <;> cases t <;> simp at h ⊢
  legs_cover := by decide
  linked_leg := fun v =>
    ⟨Fin.castLE (by decide) v * 2, Relation.ReflTransGen.single ⟨Sum.inl (v, 1), rfl, rfl⟩⟩

/-- The pairing of the lollipop: slot `0` of the trivalent vertex is joined to the leg, and a loop
joins its slots `1` and `2`. -/
def lollipopPair : HalfEdge Unit Unit → HalfEdge Unit Unit
  | Sum.inl (_, 0) => Sum.inr ()
  | Sum.inl (_, 1) => Sum.inl ((), 2)
  | Sum.inl (_, 2) => Sum.inl ((), 1)
  | Sum.inr _ => Sum.inl ((), 0)

/-- The lollipop: one trivalent vertex with a loop, joined to one leg. -/
def lollipop : TangleDiagram Unit where
  V := Unit
  L := Unit
  graph :=
    { pair := ⟨lollipopPair, lollipopPair, by decide, by decide⟩
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun _ => [()]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun _ => ⟨(), by simp⟩
  linked_leg := fun v => ⟨(), Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The strut with both legs at the site `true` of two sites; the site `false` carries no leg. -/
def strutAtTrue : TangleDiagram Bool where
  V := Empty
  L := Fin 2
  graph := strut.graph
  legs := fun s => if s then [0, 1] else []
  legs_nodup := by decide
  legs_disjoint := fun s t h => by cases s <;> cases t <;> simp at h ⊢
  legs_cover := fun l => ⟨true, by fin_cases l <;> simp⟩
  linked_leg := fun v => v.elim

/-- The pairing of the lollipop on a fork: a loop joins the slots `1` and `2` of the vertex `0`,
an edge joins the slots `0` of the two vertices, and the vertex `1` carries the two legs. -/
def forkedLollipopPair : HalfEdge (Fin 2) (Fin 2) → HalfEdge (Fin 2) (Fin 2)
  | Sum.inl (0, 0) => Sum.inl (1, 0)
  | Sum.inl (0, 1) => Sum.inl (0, 2)
  | Sum.inl (0, 2) => Sum.inl (0, 1)
  | Sum.inl (1, 0) => Sum.inl (0, 0)
  | Sum.inl (1, 1) => Sum.inr 0
  | Sum.inl (1, 2) => Sum.inr 1
  | Sum.inr 0 => Sum.inl (1, 1)
  | Sum.inr 1 => Sum.inl (1, 2)

/-- The lollipop on a fork: a trivalent vertex with a loop, joined by an edge to a second
trivalent vertex, which carries two legs. -/
def forkedLollipop : TangleDiagram Unit where
  V := Fin 2
  L := Fin 2
  graph :=
    { pair := ⟨forkedLollipopPair, forkedLollipopPair, by decide, by decide⟩
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v =>
    ⟨0, by
      fin_cases v
      · exact Relation.ReflTransGen.head ⟨Sum.inl ((0 : Fin 2), (0 : Fin 3)), rfl, rfl⟩
          (Relation.ReflTransGen.single ⟨Sum.inl ((1 : Fin 2), (1 : Fin 3)), rfl, rfl⟩)
      · exact Relation.ReflTransGen.single ⟨Sum.inl ((1 : Fin 2), (1 : Fin 3)), rfl, rfl⟩⟩

/-! ### Legs -/

theorem strut_legs : strut.legs () = [(0 : Fin 2), 1] := rfl

theorem tripod_numLegs : tripod.numLegs () = 3 := rfl

theorem crossedChords_numLegs : crossedChords.numLegs () = 4 := rfl

theorem hDiagram_numLegs : hDiagram.numLegs true = 2 ∧ hDiagram.numLegs false = 2 := by
  decide

theorem lollipop_numLegs : lollipop.numLegs () = 1 := rfl

/-- A site may carry no leg. -/
theorem strutAtTrue_numLegs : strutAtTrue.numLegs true = 2 ∧ strutAtTrue.numLegs false = 0 :=
  ⟨rfl, rfl⟩

/-- Every leg sits at exactly one site. -/
theorem existsUnique_site {S : Type} (D : TangleDiagram S) (l : D.L) : ∃! s, l ∈ D.legs s := by
  obtain ⟨s, hs⟩ := D.legs_cover l
  refine ⟨s, hs, fun t ht => ?_⟩
  by_contra hne
  exact D.legs_disjoint t s hne ht hs

/-- A leg occurs once in the list of its site. -/
theorem count_legs_le_one {S : Type} (D : TangleDiagram S) (s : S) (l : D.L) :
    (D.legs s).count l ≤ 1 :=
  List.nodup_iff_count_le_one.mp (D.legs_nodup s) l

/-- The numbers of legs at the sites add up to the number of legs. -/
theorem sum_numLegs {S : Type} [Fintype S] (D : TangleDiagram S) :
    ∑ s, D.numLegs s = Fintype.card D.L := by
  classical
  have h1 : ∀ s, D.numLegs s = (D.legs s).toFinset.card := fun s =>
    (List.toFinset_card_of_nodup (D.legs_nodup s)).symm
  have h2 : (Finset.univ : Finset D.L) = Finset.univ.biUnion fun s => (D.legs s).toFinset := by
    ext l
    obtain ⟨s, hs⟩ := D.legs_cover l
    simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_and, true_iff]
    exact ⟨s, hs⟩
  rw [← Finset.card_univ, h2, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun s _ => h1 s
  · intro s _ t _ hst
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl hl'
    exact D.legs_disjoint s t hst (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hl')

/-- A diagram meets finitely many intervals of its skeleton, whatever the set of sites: it is a
diagram on the finite skeleton formed by the intervals that carry a leg. -/
theorem finite_setOf_legs_ne_nil {S : Type} (D : TangleDiagram S) :
    {s | D.legs s ≠ []}.Finite := by
  classical
  refine (Set.finite_range fun l : D.L => (D.legs_cover l).choose).subset ?_
  intro s hs
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hs
  exact ⟨l, ((existsUnique_site D l).unique (D.legs_cover l).choose_spec hl)⟩

/-! ### The graph -/

/-- In the diagram `H` the two trivalent vertices are adjacent. -/
theorem hDiagram_adj : hDiagram.graph.Adj (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) :=
  ⟨Sum.inl ((0 : Fin 2), (0 : Fin 3)), rfl, rfl⟩

/-- In the diagram `H` a leg of the first vertex is linked to a leg of the second. -/
theorem hDiagram_linked :
    hDiagram.graph.Linked (Sum.inr (0 : Fin 4)) (Sum.inr (3 : Fin 4)) :=
  ((Relation.ReflTransGen.single ⟨Sum.inr (0 : Fin 4), rfl, rfl⟩).tail
    ⟨Sum.inl ((0 : Fin 2), (0 : Fin 3)), rfl, rfl⟩).tail
    ⟨Sum.inl ((1 : Fin 2), (2 : Fin 3)), rfl, rfl⟩

/-- The two ends of a chord are linked. -/
theorem parallelChords_linked :
    parallelChords.graph.Linked (Sum.inr (0 : Fin 4)) (Sum.inr (1 : Fin 4)) :=
  Relation.ReflTransGen.single ⟨Sum.inr (0 : Fin 4), rfl, rfl⟩

/-- Legs on different chords are not linked. -/
theorem parallelChords_not_linked :
    ¬ parallelChords.graph.Linked (Sum.inr (0 : Fin 4)) (Sum.inr (2 : Fin 4)) := by
  intro h
  have key : ∀ b, parallelChords.graph.Linked (Sum.inr (0 : Fin 4)) b →
      b = Sum.inr (0 : Fin 4) ∨ b = Sum.inr (1 : Fin 4) := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨x, hx, hy⟩ := hbc
      rcases x with ⟨v, _⟩ | l
      · exact v.elim
      · rcases ih with ih | ih
        · obtain rfl : l = (0 : Fin 4) := Sum.inr_injective (hx.trans ih)
          exact Or.inr hy.symm
        · obtain rfl : l = (1 : Fin 4) := Sum.inr_injective (hx.trans ih)
          exact Or.inl hy.symm
  rcases key _ h with h | h
  · exact absurd (Sum.inr_injective h : (2 : Fin 4) = 0) (by decide)
  · exact absurd (Sum.inr_injective h : (2 : Fin 4) = 1) (by decide)

/-- A diagram with a trivalent vertex has a leg: closed graphs such as the theta graph are not
diagrams. -/
theorem nonempty_legs {S : Type} (D : TangleDiagram S) (v : D.V) : Nonempty D.L :=
  (D.linked_leg v).nonempty

/-- A diagram without legs is empty. -/
theorem card_V_eq_zero {S : Type} (D : TangleDiagram S) (h : Fintype.card D.L = 0) :
    Fintype.card D.V = 0 := by
  rw [Fintype.card_eq_zero_iff] at h ⊢
  exact ⟨fun v => h.elim (D.linked_leg v).choose⟩

/-- Every connected component has a leg: a non-empty set of vertices that contains the
neighbours of its members contains a leg. So a theta graph beside a chord is not a diagram. -/
theorem exists_leg_mem_of_adj_closed {S : Type} (D : TangleDiagram S) (C : Set (D.V ⊕ D.L))
    (hC : ∀ a b, D.graph.Adj a b → a ∈ C → b ∈ C) (hne : C.Nonempty) :
    ∃ l : D.L, Sum.inr l ∈ C := by
  obtain ⟨a, ha⟩ := hne
  have key : ∀ b, D.graph.Linked a b → b ∈ C := by
    intro b hb
    induction hb with
    | refl => exact ha
    | tail _ hbc ih => exact hC _ _ hbc ih
  rcases a with v | l
  · obtain ⟨l, hl⟩ := D.linked_leg v
    exact ⟨l, key _ hl⟩
  · exact ⟨l, ha⟩

/-- A diagram all of whose legs are joined in pairs by chords is a chord diagram: it has no
trivalent vertex. In particular a chord beside a theta graph is not a diagram. -/
theorem isEmpty_V_of_legs_paired {S : Type} (D : TangleDiagram S)
    (h : ∀ l : D.L, ∃ l' : D.L, D.graph.pair (Sum.inr l) = Sum.inr l') : IsEmpty D.V := by
  refine ⟨fun v => ?_⟩
  obtain ⟨l, hl⟩ := D.linked_leg v
  have key : ∀ b, D.graph.Linked (Sum.inl v) b → ∃ w : D.V, b = Sum.inl w := by
    intro b hb
    induction hb with
    | refl => exact ⟨v, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨w, rfl⟩ := ih
      obtain ⟨x, hx, hy⟩ := hbc
      rcases hx' : D.graph.pair x with ⟨w', i⟩ | l'
      · exact ⟨w', by rw [← hy, hx']; rfl⟩
      · obtain ⟨l'', hl''⟩ := h l'
        have hxx : D.graph.pair (Sum.inr l') = x := by rw [← hx', D.graph.pair_pair]
        rw [hxx] at hl''
        rw [hl''] at hx
        exact absurd hx (by simp [Diagram.vertexOf])
  obtain ⟨w, hw⟩ := key _ hl
  exact absurd hw (by simp)

/-- In the lollipop on a fork the vertex of the loop is adjacent to no leg: two edges lead from
it to a leg. -/
theorem forkedLollipop_not_adj (l : Fin 2) :
    ¬ forkedLollipop.graph.Adj (Sum.inl (0 : Fin 2)) (Sum.inr l) := by
  rintro ⟨x, hx, hy⟩
  revert hx hy
  revert x l
  decide

/-- A trivalent vertex of a diagram need not be adjacent to a leg: a chain of edges to a leg is
what is asked. -/
theorem exists_vertex_not_adj_leg :
    ∃ (D : TangleDiagram Unit) (v : D.V), ∀ l : D.L, ¬ D.graph.Adj (Sum.inl v) (Sum.inr l) :=
  ⟨forkedLollipop, (0 : Fin 2), forkedLollipop_not_adj⟩

/-! ### The degree -/

theorem degree_strut : strut.degree = 1 := by decide

theorem degree_tripod : tripod.degree = 2 := by decide

theorem degree_parallelChords : parallelChords.degree = 2 := by decide

theorem degree_crossedChords : crossedChords.degree = 2 := by decide

theorem degree_hDiagram : hDiagram.degree = 3 := by decide

theorem degree_lollipop : lollipop.degree = 1 := by decide

theorem degree_strutAtTrue : strutAtTrue.degree = 1 := by decide

theorem degree_forkedLollipop : forkedLollipop.degree = 2 := by decide

/-- The degree is half the number of vertices, which is even. -/
theorem two_mul_degree {S : Type} (D : TangleDiagram S) :
    2 * D.degree = Fintype.card D.V + Fintype.card D.L := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.graph.pair) (by ext x; simp [sq])
  have hs : D.graph.pair.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, D.graph.pair_ne]
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  unfold TangleDiagram.degree
  omega

/-- A chord diagram with `n` chords, that is, a diagram without trivalent vertices and with
`2 n` legs, has degree `n`. -/
theorem degree_of_chords {S : Type} (D : TangleDiagram S) (n : ℕ) (hV : Fintype.card D.V = 0)
    (hL : Fintype.card D.L = 2 * n) : D.degree = n := by
  have h := two_mul_degree D
  omega

/-- The degree does not depend on the names of the vertices and legs, nor on the sites: two
diagrams whose trivalent vertices and whose legs are in bijection have the same degree. -/
theorem degree_eq_of_equiv {S T : Type} (D : TangleDiagram S) (E : TangleDiagram T)
    (f : D.V ≃ E.V) (g : D.L ≃ E.L) : D.degree = E.degree := by
  unfold TangleDiagram.degree
  rw [Fintype.card_congr f, Fintype.card_congr g]

/-- A diagram of degree one has the vertices of the strut, no trivalent vertex and two legs, or
those of the lollipop, one trivalent vertex and one leg. -/
theorem card_of_degree_eq_one {S : Type} (D : TangleDiagram S) (h : D.degree = 1) :
    (Fintype.card D.V = 0 ∧ Fintype.card D.L = 2) ∨
      (Fintype.card D.V = 1 ∧ Fintype.card D.L = 1) := by
  have h2 := two_mul_degree D
  have h0 : Fintype.card D.L = 0 → Fintype.card D.V = 0 := card_V_eq_zero D
  omega

/-! ### Presentations of one diagram

A presentation names the vertices, lists the three half-edges at each trivalent vertex in three
slots, lists the legs on each component of the skeleton from a starting point, and lists free
legs in some order. Presentations that differ only in these choices give the same diagram, and
the same element of every space of diagrams. -/

/-- The presentations `D` and `E` give the same diagram on a skeleton whose sites have the kinds
`κ`: bijections `f` of the trivalent vertices and `g` of the legs, together with a turn `r v` of
the three half-edges at each trivalent vertex `v`, which keeps their cyclic order, carry the edges
of `D` to the edges of `E`; and at each site the images of the legs of `D` are placed as the legs
of `E` are: in the same order on an interval, in the same cyclic order on a circle, and in any
order at a free colour. -/
def SameDiagram {S : Type} (κ : S → SiteKind) (D E : TangleDiagram S) : Prop :=
  ∃ (f : D.V ≃ E.V) (g : D.L ≃ E.L) (r : D.V → Fin 3),
    (∀ x, E.graph.pair (Sum.map (fun p => (f p.1, p.2 + r p.1)) g x)
      = Sum.map (fun p => (f p.1, p.2 + r p.1)) g (D.graph.pair x)) ∧
    ∀ s, match κ s with
      | SiteKind.interval => E.legs s = (D.legs s).map g
      | SiteKind.circle => (E.legs s).IsRotated ((D.legs s).map g)
      | SiteKind.asterisk => (E.legs s).Perm ((D.legs s).map g)
      | SiteKind.circledAsterisk => (E.legs s).Perm ((D.legs s).map g)

/-- The placement of two lists of legs at a site, by the kind of the site. -/
theorem sameLegs_iff {α : Type*} (c : SiteKind) (l l' : List α) :
    c.SameLegs l l' ↔
      match c with
      | SiteKind.interval => l = l'
      | SiteKind.circle => l.IsRotated l'
      | SiteKind.asterisk => l.Perm l'
      | SiteKind.circledAsterisk => l.Perm l' := by
  cases c <;> exact Iff.rfl

theorem sameDiagram_refl {S : Type} (κ : S → SiteKind) (D : TangleDiagram S) :
    SameDiagram κ D D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => 0,
    fun x => by
      have h := TangleDiagram.turnMap_refl_zero x
      have h' := TangleDiagram.turnMap_refl_zero (D.graph.pair x)
      exact (congrArg D.graph.pair h).trans h'.symm,
    fun s => (sameLegs_iff _ _ _).mp (SiteKind.SameLegs.of_eq _ (by simp))⟩

theorem sameDiagram_symm {S : Type} {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : SameDiagram κ D E) : SameDiagram κ E D := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  have hpair' : ∀ x, E.graph.pair (TangleDiagram.turnMap f g r x)
      = TangleDiagram.turnMap f g r (D.graph.pair x) := hpair
  refine ⟨f.symm, g.symm, fun w => -r (f.symm w), fun y => ?_,
    fun s => (sameLegs_iff _ _ _).mp ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, TangleDiagram.turnMap f g r x = y :=
      ⟨_, TangleDiagram.turnMap_turnMap_symm f g r y⟩
    have key : D.graph.pair (TangleDiagram.turnMap f.symm g.symm (fun w => -r (f.symm w))
          (TangleDiagram.turnMap f g r x))
        = TangleDiagram.turnMap f.symm g.symm (fun w => -r (f.symm w))
          (E.graph.pair (TangleDiagram.turnMap f g r x)) := by
      rw [hpair', TangleDiagram.turnMap_symm_turnMap, TangleDiagram.turnMap_symm_turnMap]
    exact key
  · have key := (((sameLegs_iff _ _ _).mpr (hlegs s)).map g.symm).symm
    simpa using key

theorem sameDiagram_trans {S : Type} {κ : S → SiteKind} {D E F : TangleDiagram S}
    (h : SameDiagram κ D E) (h' : SameDiagram κ E F) : SameDiagram κ D F := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  obtain ⟨f', g', r', hpair', hlegs'⟩ := h'
  have h₁ : ∀ x, E.graph.pair (TangleDiagram.turnMap f g r x)
      = TangleDiagram.turnMap f g r (D.graph.pair x) := hpair
  have h₂ : ∀ x, F.graph.pair (TangleDiagram.turnMap f' g' r' x)
      = TangleDiagram.turnMap f' g' r' (E.graph.pair x) := hpair'
  refine ⟨f.trans f', g.trans g', fun v => r v + r' (f v), fun x => ?_,
    fun s => (sameLegs_iff _ _ _).mp ?_⟩
  · have key : F.graph.pair
          (TangleDiagram.turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) x)
        = TangleDiagram.turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v))
          (D.graph.pair x) := by
      rw [← TangleDiagram.turnMap_turnMap, ← TangleDiagram.turnMap_turnMap, h₂, h₁]
    exact key
  · have key := ((sameLegs_iff _ _ _).mpr (hlegs' s)).trans
      (((sameLegs_iff _ _ _).mpr (hlegs s)).map g')
    simpa using key

/-- Diagrams that the spaces of diagrams identify from the start, by a renaming of the vertices
and the legs that keeps every slot, give the same diagram. -/
theorem sameDiagram_of_iso {S : Type} {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : TangleDiagram.Iso κ D E) : SameDiagram κ D E := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  refine ⟨f, g, fun _ => 0, fun x => ?_, fun s => (sameLegs_iff _ _ _).mp (hlegs s)⟩
  have key : E.graph.pair (TangleDiagram.turnMap f g (fun _ => 0) x)
      = TangleDiagram.turnMap f g (fun _ => 0) (D.graph.pair x) := by
    rw [TangleDiagram.turnMap_zero, TangleDiagram.turnMap_zero]
    exact TangleDiagram.Iso.pair_eq hgraph x
  exact key

/-- Presentations of one diagram have the same class in the space of diagrams, over any ring of
coefficients and for all kinds of sites: the names of the vertices and legs, the slot in which
each half-edge at a trivalent vertex is listed, the point at which a circle is cut and the order
in which free legs are listed do not matter. -/
theorem of_eq_of_sameDiagram (k : Type*) [CommRing k] {S : Type} {κ : S → SiteKind}
    {D E : TangleDiagram S} (h : SameDiagram κ D E) :
    TangleSpace.of k κ E = TangleSpace.of k κ D := by
  obtain ⟨f, g, r, hpair, hlegs⟩ := h
  exact TangleSpace.of_eq_of_turnMap f g r hpair fun s => (sameLegs_iff _ _ _).mpr (hlegs s)

/-- Presentations of one diagram have the same degree. -/
theorem degree_eq_of_sameDiagram {S : Type} {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : SameDiagram κ D E) : E.degree = D.degree := by
  obtain ⟨f, g, -, -, -⟩ := h
  exact (degree_eq_of_equiv D E f g).symm

/-- Presentations of one diagram have the same number of legs at each site. -/
theorem numLegs_eq_of_sameDiagram {S : Type} {κ : S → SiteKind} {D E : TangleDiagram S}
    (h : SameDiagram κ D E) (s : S) : E.numLegs s = D.numLegs s := by
  obtain ⟨-, g, -, -, hlegs⟩ := h
  have key := (SiteKind.SameLegs.perm ((sameLegs_iff _ _ _).mpr (hlegs s))).length_eq
  rwa [List.length_map] at key

/-- The slots at a trivalent vertex: the presentation in which each of the three half-edges at
`v` is listed in the next slot, obtained by two exchanges of slots, gives the same diagram. -/
theorem sameDiagram_swapSlots_swapSlots {S : Type} (κ : S → SiteKind) (D : TangleDiagram S)
    (v : D.V) : SameDiagram κ D ((D.swapSlots v 1 2).swapSlots v 0 1) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun w => if w = v then 1 else 0, fun x => ?_,
    fun s => (sameLegs_iff _ _ _).mp (SiteKind.SameLegs.of_eq _ (List.map_id _).symm)⟩
  have h1 := TangleDiagram.turnMap_single D v x
  have h2 := TangleDiagram.turnMap_single D v (D.graph.pair x)
  exact (congrArg _ h1).trans ((TangleDiagram.swapSlots_swapSlots_pair D v x).trans h2.symm)

/-- The cut of a circle and the order of free legs: listing the legs of every site anew, in the
same order on an interval, from another starting point on a circle and in any order at a free
colour, gives the same diagram. -/
theorem sameDiagram_mk_legs {S : Type} {κ : S → SiteKind} (D : TangleDiagram S)
    (legs : S → List D.L) (h₁ : ∀ s, (legs s).Nodup)
    (h₂ : ∀ s t, s ≠ t → (legs s).Disjoint (legs t)) (h₃ : ∀ l, ∃ s, l ∈ legs s)
    (h : ∀ s, match κ s with
      | SiteKind.interval => legs s = D.legs s
      | SiteKind.circle => (legs s).IsRotated (D.legs s)
      | SiteKind.asterisk => (legs s).Perm (D.legs s)
      | SiteKind.circledAsterisk => (legs s).Perm (D.legs s)) :
    SameDiagram κ D
      { D with legs := legs, legs_nodup := h₁, legs_disjoint := h₂, legs_cover := h₃ } := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 0, fun x => ?_, fun s => ?_⟩
  · have h1 := TangleDiagram.turnMap_refl_zero x
    have h2 := TangleDiagram.turnMap_refl_zero (D.graph.pair x)
    exact (congrArg D.graph.pair h1).trans h2.symm
  · have e : List.map (Equiv.refl D.L) (D.legs s) = D.legs s := by simp
    have key := h s
    rw [← e] at key
    exact key

/-- The tripod with the cyclic order at its vertex reversed: the half-edge in slot `0` is joined
to the leg `0`, the one in slot `1` to the leg `2` and the one in slot `2` to the leg `1`. -/
def mirrorTripod : TangleDiagram Unit where
  V := Unit
  L := Fin 3
  graph :=
    { pair := (Equiv.sumCongr ((Equiv.punitProd (Fin 3)).trans (Equiv.swap 1 2))
          ((Equiv.swap 1 2).trans (Equiv.punitProd (Fin 3)).symm)).trans (Equiv.sumComm _ _)
      pair_pair := by rintro (⟨v, i⟩ | l) <;> simp
      pair_ne := by rintro (⟨v, i⟩ | l) <;> simp }
  legs := fun _ => [0, 1, 2]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), by fin_cases l <;> simp⟩
  linked_leg := fun v => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- In the mirror image of the tripod, slot `j` of the vertex is joined to the leg that the
exchange of `1` and `2` gives from `j`. -/
theorem mirrorTripod_pair (j : Fin 3) :
    mirrorTripod.graph.pair (Sum.inl ((), j)) = Sum.inr (Equiv.swap (1 : Fin 3) 2 j) :=
  rfl

/-- The mirror image of the tripod is the tripod with two slots of its vertex exchanged, the
operation of the antisymmetry relation. -/
theorem sameDiagram_mirrorTripod_swapSlots (κ : Unit → SiteKind) :
    SameDiagram κ mirrorTripod (tripod.swapSlots () 1 2) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 0, ?_,
    fun s => (sameLegs_iff _ _ _).mp (SiteKind.SameLegs.of_eq _ (List.map_id _).symm)⟩
  rintro (⟨v, i⟩ | l)
  · fin_cases i <;> rfl
  · fin_cases l <;> rfl

/-- No turn of the three legs of the tripod followed by the exchange of two of them is a
rotation of the three legs. -/
theorem not_isRotated_swap_add (c : Fin 3) :
    ¬ List.IsRotated ([0, 1, 2] : List (Fin 3))
      [Equiv.swap (1 : Fin 3) 2 (0 + c), Equiv.swap (1 : Fin 3) 2 (1 + c),
        Equiv.swap (1 : Fin 3) 2 (2 + c)] := by
  revert c
  decide

/-- The cyclic order at a trivalent vertex is part of a diagram: the tripod with its legs on a
circle and its mirror image are two diagrams. -/
theorem not_sameDiagram_tripod_mirrorTripod :
    ¬ SameDiagram (fun _ : Unit => SiteKind.circle) tripod mirrorTripod := by
  rintro ⟨f, g, r, hpair, hlegs⟩
  have hg : ∀ i : Fin 3, g i = Equiv.swap (1 : Fin 3) 2 (i + r ()) := by
    intro i
    have key : mirrorTripod.graph.pair (Sum.inl ((), i + r ())) = Sum.inr (g i) :=
      hpair (Sum.inl ((), i))
    rw [mirrorTripod_pair] at key
    exact (Sum.inr_injective key).symm
  have hrot : List.IsRotated ([0, 1, 2] : List (Fin 3))
      [g (0 : Fin 3), g (1 : Fin 3), g (2 : Fin 3)] := hlegs ()
  rw [hg 0, hg 1, hg 2] at hrot
  exact not_isRotated_swap_add (r ()) hrot

/-- With free legs the tripod is its own mirror image: exchanging two legs undoes the reversal
of the cyclic order. -/
theorem sameDiagram_tripod_mirrorTripod :
    SameDiagram (fun _ : Unit => SiteKind.asterisk) tripod mirrorTripod := by
  refine ⟨Equiv.refl _, (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)), fun _ => 0, ?_, ?_⟩
  · rintro (⟨v, i⟩ | l)
    · fin_cases i <;> rfl
    · fin_cases l <;> rfl
  · intro s
    exact (by decide : List.Perm ([0, 1, 2] : List (Fin 3)) [0, 2, 1])

/-- The pairing of a diagram on a segment and a circle: the trivalent vertex is joined to the
legs `0` and `2`, on the segment, and to the leg `3`, on the circle, and a chord joins the leg
`1` of the segment to the leg `4` of the circle. -/
def segmentCirclePair : HalfEdge Unit (Fin 5) → HalfEdge Unit (Fin 5)
  | Sum.inl (_, 0) => Sum.inr 0
  | Sum.inl (_, 1) => Sum.inr 2
  | Sum.inl (_, 2) => Sum.inr 3
  | Sum.inr 0 => Sum.inl ((), 0)
  | Sum.inr 1 => Sum.inr 4
  | Sum.inr 2 => Sum.inl ((), 1)
  | Sum.inr 3 => Sum.inl ((), 2)
  | Sum.inr 4 => Sum.inr 1

/-- A diagram on two sites, `true` and `false`, with the pairing `segmentCirclePair`: the legs
listed in `a` lie on the site `true` and those listed in `b` on the site `false`. -/
def segmentCircleWith (a b : List (Fin 5)) (ha : a.Perm [0, 1, 2]) (hb : b.Perm [3, 4]) :
    TangleDiagram Bool where
  V := Unit
  L := Fin 5
  graph :=
    { pair := ⟨segmentCirclePair, segmentCirclePair, by decide, by decide⟩
      pair_pair := by decide
      pair_ne := by decide }
  legs := fun s => if s then a else b
  legs_nodup := fun s => by
    cases s
    · exact hb.nodup_iff.mpr (by decide)
    · exact ha.nodup_iff.mpr (by decide)
  legs_disjoint := fun s t h => by
    have disj : ∀ x : Fin 5, x ∈ ([0, 1, 2] : List (Fin 5)) → x ∉ ([3, 4] : List (Fin 5)) := by
      decide
    have key : a.Disjoint b := fun x hx hx' => disj x (ha.subset hx) (hb.subset hx')
    cases s <;> cases t <;> first | exact absurd rfl h | exact key | exact key.symm
  legs_cover := fun l => by
    have key : l ∈ ([0, 1, 2] : List (Fin 5)) ∨ l ∈ ([3, 4] : List (Fin 5)) := by
      revert l
      decide
    rcases key with h | h
    · exact ⟨true, ha.symm.subset h⟩
    · exact ⟨false, hb.symm.subset h⟩
  linked_leg := fun v => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- A diagram whose skeleton consists of a line segment, the site `true`, and a circle, the site
`false`: the legs `0`, `1`, `2` follow each other on the segment, and the legs `3`, `4` lie on
the circle. -/
def segmentCircle : TangleDiagram Bool :=
  segmentCircleWith [0, 1, 2] [3, 4] (List.Perm.refl _) (List.Perm.refl _)

/-- The kinds of the two components of the skeleton of `segmentCircle`. -/
def segmentCircleKind : Bool → SiteKind := fun s =>
  if s then SiteKind.interval else SiteKind.circle

theorem degree_segmentCircle : segmentCircle.degree = 3 := by decide

theorem segmentCircle_numLegs :
    segmentCircle.numLegs true = 3 ∧ segmentCircle.numLegs false = 2 :=
  ⟨rfl, rfl⟩

/-- The chord of `segmentCircle` and its trivalent vertex lie in different components of the
graph, each of which meets the skeleton. -/
theorem segmentCircle_linked :
    segmentCircle.graph.Linked (Sum.inr (1 : Fin 5)) (Sum.inr (4 : Fin 5)) ∧
      segmentCircle.graph.Linked (Sum.inl ()) (Sum.inr (3 : Fin 5)) :=
  ⟨Relation.ReflTransGen.single ⟨Sum.inr (1 : Fin 5), rfl, rfl⟩,
    Relation.ReflTransGen.single ⟨Sum.inl ((), (2 : Fin 3)), rfl, rfl⟩⟩

/-- The second site of `segmentCircle`, with its two legs listed in the other order: the two
presentations give the same diagram unless that site is an interval. On a circle this is another
cut, and at a free colour, where the diagram is a mixed diagram with two free legs, another order
of the free legs. -/
theorem sameDiagram_segmentCircle_cut_iff (κ : Bool → SiteKind) :
    SameDiagram κ segmentCircle
        (segmentCircleWith [0, 1, 2] [4, 3] (List.Perm.refl _) (List.Perm.swap _ _ _))
      ↔ κ false ≠ SiteKind.interval := by
  constructor
  · rintro ⟨f, g, r, hpair, hlegs⟩ hκ
    have h2 : ([4, 3] : List (Fin 5)) = [g (3 : Fin 5), g (4 : Fin 5)] := by
      have h := (sameLegs_iff _ _ _).mpr (hlegs false)
      rw [hκ] at h
      exact h
    have hg4 : g (4 : Fin 5) = (3 : Fin 5) := (List.cons.inj (List.cons.inj h2).2).1.symm
    have key : segmentCircle.graph.pair (Sum.inr (g (4 : Fin 5))) = Sum.inr (g (1 : Fin 5)) :=
      hpair (Sum.inr (4 : Fin 5))
    rw [hg4] at key
    exact Sum.inl_ne_inr key
  · intro hκ
    refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 0, fun x => ?_, fun s => ?_⟩
    · have h1 := TangleDiagram.turnMap_refl_zero x
      have h2 := TangleDiagram.turnMap_refl_zero (segmentCircle.graph.pair x)
      exact (congrArg segmentCircle.graph.pair h1).trans h2.symm
    · cases s
      · have key : (κ false).SameLegs ([4, 3] : List (Fin 5)) ([3, 4] : List (Fin 5)) := by
          cases h : κ false
          · exact absurd h hκ
          · exact ⟨1, rfl⟩
          · exact List.Perm.swap _ _ _
          · exact List.Perm.swap _ _ _
        exact (sameLegs_iff _ _ _).mp key
      · exact (sameLegs_iff _ _ _).mp (SiteKind.SameLegs.of_eq _ rfl)

/-- A mixed diagram: the legs `0`, `1`, `2` of `segmentCircle` on a segment of the skeleton and
the legs `3`, `4` hanging free, with one colour. The order in which the free legs are listed does
not matter. -/
theorem sameDiagram_segmentCircle_free :
    SameDiagram (fun s : Bool => if s then SiteKind.interval else SiteKind.asterisk)
      segmentCircle
      (segmentCircleWith [0, 1, 2] [4, 3] (List.Perm.refl _) (List.Perm.swap _ _ _)) :=
  (sameDiagram_segmentCircle_cut_iff _).mpr (by decide)

/-- The order of the legs along an interval is part of a diagram: exchanging the first two legs
on the segment of `segmentCircle` gives another diagram, whatever the kind of the second site. -/
theorem not_sameDiagram_segmentCircle_swap (κ : Bool → SiteKind)
    (hκ : κ true = SiteKind.interval) :
    ¬ SameDiagram κ segmentCircle
      (segmentCircleWith [1, 0, 2] [3, 4] (List.Perm.swap _ _ _) (List.Perm.refl _)) := by
  rintro ⟨f, g, r, hpair, hlegs⟩
  have hl : ([1, 0, 2] : List (Fin 5)) = [g (0 : Fin 5), g (1 : Fin 5), g (2 : Fin 5)] := by
    have h := (sameLegs_iff _ _ _).mpr (hlegs true)
    rw [hκ] at h
    exact h
  have hg : g (1 : Fin 5) = (0 : Fin 5) := (List.cons.inj (List.cons.inj hl).2).1.symm
  have key : segmentCircle.graph.pair (Sum.inr (g (1 : Fin 5))) = Sum.inr (g (4 : Fin 5)) :=
    hpair (Sum.inr (1 : Fin 5))
  rw [hg] at key
  exact Sum.inl_ne_inr key

/-- Cutting the circle of `segmentCircle` between its two legs instead gives the same
diagram. -/
theorem sameDiagram_segmentCircle_cut :
    SameDiagram segmentCircleKind segmentCircle
      (segmentCircleWith [0, 1, 2] [4, 3] (List.Perm.refl _) (List.Perm.swap _ _ _)) :=
  (sameDiagram_segmentCircle_cut_iff _).mpr (by decide)

/-- The point at which a component is cut matters when the component is an interval: with two
segments for a skeleton, the same two presentations are two diagrams. -/
theorem not_sameDiagram_segmentCircle_cut :
    ¬ SameDiagram (fun _ : Bool => SiteKind.interval) segmentCircle
      (segmentCircleWith [0, 1, 2] [4, 3] (List.Perm.refl _) (List.Perm.swap _ _ _)) :=
  fun h => (sameDiagram_segmentCircle_cut_iff _).mp h rfl

/-- On a segment and a circle, exchanging the first two legs on the segment of `segmentCircle`
gives another diagram. -/
theorem not_sameDiagram_segmentCircle_swap_circle :
    ¬ SameDiagram segmentCircleKind segmentCircle
      (segmentCircleWith [1, 0, 2] [3, 4] (List.Perm.swap _ _ _) (List.Perm.refl _)) :=
  not_sameDiagram_segmentCircle_swap segmentCircleKind rfl

/-! ### Chord diagrams span each degree -/

/-- On a skeleton of intervals and circles, the classes of the diagrams of degree `n` and the
classes of the chord diagrams with `n` chords, the diagrams without trivalent vertices and with
`2 n` legs, span the same subspace of the space of diagrams. -/
theorem span_degree_eq_span_chords (k : Type*) [CommRing k] {S : Type} {κ : S → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (n : ℕ) :
    Submodule.span k {x | ∃ D : TangleDiagram S, D.degree = n ∧ x = TangleSpace.of k κ D}
      = Submodule.span k {x | ∃ E : TangleDiagram S, IsEmpty E.V ∧ Fintype.card E.L = 2 * n ∧
          x = TangleSpace.of k κ E} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨D, hD, rfl⟩
    refine Submodule.span_mono ?_ (TangleSpace.of_mem_span_isEmpty_degree hκ D)
    rintro y ⟨E, hE, hdeg, rfl⟩
    refine ⟨E, hE, ?_, rfl⟩
    have h := two_mul_degree E
    have hV : Fintype.card E.V = 0 := Fintype.card_eq_zero_iff.mpr hE
    omega
  · refine Submodule.span_mono ?_
    rintro x ⟨E, hE, hL, rfl⟩
    exact ⟨E, degree_of_chords E n (Fintype.card_eq_zero_iff.mpr hE) hL, rfl⟩

/-- The diagrams of the source, given back from their lists. A diagram on a skeleton of intervals
has its legs at distinct points of the intervals: every `D : TangleDiagram S` arises from such
points, increasing along each list, and the interval and point of each leg determine the lists,
so that two diagrams with the same graph whose legs sit at the same points have the same lists. -/
theorem legs_iff_attachingPoints {S : Type} (D : TangleDiagram S) :
    ∃ p : D.L → ℝ, (∀ l, p l ∈ Set.Ioo 0 1) ∧
      (∀ s, (D.legs s).Pairwise fun a b => p a < p b) ∧
      ∀ legs : S → List D.L,
        (∀ s, (legs s).Pairwise (fun a b => p a < p b) ∧ ∀ l, l ∈ legs s ↔ l ∈ D.legs s) →
          legs = D.legs := by
  obtain ⟨p, hp, hs⟩ := TangleDiagram.exists_position D
  refine ⟨p, hp, hs, fun legs h => funext fun s => ?_⟩
  have hn : (legs s).Nodup :=
    List.Pairwise.imp (R := fun a b => p a < p b) (fun hab e => absurd (congrArg p e) hab.ne)
      (h s).1
  exact TangleDiagram.eq_of_pairwise_position (h s).1 (hs s)
    ((List.perm_ext_iff_of_nodup hn (D.legs_nodup s)).2 (h s).2)

/-- The diagrams on circles, given back from their lists. The legs of a diagram on a skeleton of
circles sit at points of the circles, each circle read as `[0, 1)` with its ends glued, and lists
of its legs are presentations of the same diagram exactly when they are read off from cuts of
the circles, one cut on each. Such presentations have one class in the space of diagrams. -/
theorem legs_circle_iff_cuts {S : Type} (D : TangleDiagram S) :
    ∃ p : D.L → ℝ, (∀ l, p l ∈ Set.Ico 0 1) ∧
      (∀ s, (D.legs s).Pairwise fun a b => p a < p b) ∧
      ∀ legs : S → List D.L,
        ((∀ s, (legs s).IsRotated (D.legs s)) ↔
          ∀ s, ∃ c ∈ Set.Ico (0 : ℝ) 1, (legs s).Perm (D.legs s) ∧
            (legs s).Pairwise fun a b => Int.fract (p a - c) < Int.fract (p b - c)) ∧
        ∀ (k : Type) [CommRing k] (h₁ : ∀ s, (legs s).Nodup)
          (h₂ : ∀ s t, s ≠ t → (legs s).Disjoint (legs t)) (h₃ : ∀ l, ∃ s, l ∈ legs s),
          (∀ s, (legs s).IsRotated (D.legs s)) →
            TangleSpace.of k (fun _ => SiteKind.circle)
                { D with legs := legs, legs_nodup := h₁, legs_disjoint := h₂, legs_cover := h₃ }
              = TangleSpace.of k (fun _ => SiteKind.circle) D := by
  obtain ⟨p, hp, hs⟩ := TangleDiagram.exists_position D
  have hp' : ∀ l, p l ∈ Set.Ico (0 : ℝ) 1 := fun l => Set.Ioo_subset_Ico_self (hp l)
  refine ⟨p, hp', hs, fun legs => ⟨forall_congr' fun s => ?_, ?_⟩⟩
  · exact List.isRotated_comm.trans
      (TangleDiagram.sameLegs_circle_iff_exists_cut (hs s) fun l _ => hp' l)
  · intro k _ h₁ h₂ h₃ h
    exact of_eq_of_sameDiagram k (sameDiagram_mk_legs D legs h₁ h₂ h₃ h)

/-! ### The diagrams of the source on any skeleton -/

/-- A diagram read as a presentation of a chord diagram with support the skeleton. -/
def toListed {S : Type} (D : TangleDiagram S) : ListedDiagram S :=
  ListedDiagram.mk D.V D.L D.graph D.legs D.legs_nodup D.legs_disjoint D.legs_cover

/-- On a skeleton with the circles marked by `circle` and the other components intervals, two
diagrams are equivalent exactly when they give one chord diagram with that support: so the
marked points on circles, the turns of the slots and the names are all that is forgotten. -/
theorem equivalent_iff_same_toListed {S : Type} (circle : S → Bool) (D E : TangleDiagram S) :
    TangleDiagram.Equivalent circle D E ↔ ListedDiagram.Same circle (toListed D) (toListed E) := by
  constructor
  · rintro ⟨f, g, r, hp, hl⟩
    refine ⟨f, r, g, fun a => hp a, fun s => ?_⟩
    have h := hl s
    cases hc : circle s <;> simp [hc, SiteKind.SameLegs] at h ⊢ <;> exact h
  · rintro ⟨f, r, g, hp, hl⟩
    refine ⟨f, g, r, fun a => hp a, fun s => ?_⟩
    have h := hl s
    cases hc : circle s <;> simp [hc, SiteKind.SameLegs] at h ⊢ <;> exact h

/-- The chord diagrams with support that come from tangle diagrams are those in which every
trivalent vertex is joined to a point of the skeleton. -/
theorem exists_toListed_eq_iff {S : Type} (F : ListedDiagram S) :
    (∃ D : TangleDiagram S, toListed D = F) ↔
      ∀ v : F.V, ∃ l : F.L, F.graph.Linked (Sum.inl v) (Sum.inr l) := by
  constructor
  · rintro ⟨D, rfl⟩
    exact D.linked_leg
  · intro h
    obtain ⟨⟨V, L, ⟨iV, dV⟩, iL, dL⟩, G, legs, h₁, h₂, h₃⟩ := F
    exact ⟨{ V := V, L := L, fintypeV := iV, decEqV := dV, fintypeL := iL, decEqL := dL,
             graph := G, legs := legs, legs_nodup := h₁, legs_disjoint := h₂, legs_cover := h₃,
             linked_leg := h }, rfl⟩

/-! ### Graphs that contain their skeleton

The source takes the skeleton for a subgraph of the diagram, so that the ends of its intervals are
univalent vertices and the legs are trivalent ones. These graphs, up to isomorphism, are given back
by the lists. -/

section SkeletonGraph

open Relation

variable {S : Type} {circle : S → Bool}

/-- A uni-trivalent graph that contains its skeleton. The components of the skeleton are named by
`S`; the component `s` is an oriented circle when `circle s` holds, and an oriented interval
otherwise. A half-edge on the skeleton has a side `(s, b)`: it belongs to the component `s`, which
leaves the vertex along it for `b = true` and arrives along it for `b = false`. -/
structure SkeletonGraph (circle : S → Bool) where
  /-- The half-edges. -/
  H : Type
  /-- The graph is finite. -/
  finite_H : Finite H
  /-- The other half of the edge of a half-edge. -/
  other : H → H
  other_other : ∀ x, other (other x) = x
  other_ne : ∀ x, other x ≠ x
  /-- The next half-edge at the same vertex, which has three half-edges in a cyclic order, or a
  single one. -/
  turn : H → H
  turn_turn_turn : ∀ x, turn (turn (turn x)) = x
  /-- The side of a half-edge on the skeleton. -/
  side : H → Option (S × Bool)
  /-- An edge of the skeleton belongs to one component, which leaves one end and arrives at the
  other. -/
  side_other : ∀ x s b, side x = some (s, b) → side (other x) = some (s, !b)
  /-- At a trivalent vertex on the skeleton a component arrives along one half-edge and leaves
  along another one, which is taken for the next; so the cyclic order is no datum there. -/
  side_turn : ∀ x s, turn x ≠ x → (side (turn x) = some (s, true) ↔ side x = some (s, false))
  /-- There are no univalent vertices other than the boundary points of the skeleton. -/
  side_univalent : ∀ x, turn x = x → ∃ s b, side x = some (s, b) ∧ circle s = false
  /-- An interval begins at a univalent vertex. -/
  exists_start : ∀ s, circle s = false → ∃ x, turn x = x ∧ side x = some (s, true)
  /-- A component of the skeleton is connected: of any two vertices that it leaves, it passes from
  one to the other. -/
  passes : ∀ s x y, side x = some (s, true) → side y = some (s, true) →
    ReflTransGen (fun a b => b = turn (other a) ∧ side b = some (s, true)) x y ∨
      ReflTransGen (fun a b => b = turn (other a) ∧ side b = some (s, true)) y x
  /-- Each component of the graph contains a component of the skeleton. -/
  linked : ∀ x, ∃ y, side y ≠ none ∧ ReflTransGen (fun a b => b = other a ∨ b = turn a) x y

namespace SkeletonGraph

/-- There is an isomorphism of graphs that preserves the skeleton, each of its components with its
orientation, and the cyclic order of the half-edges at the trivalent vertices. -/
def Same (F G : SkeletonGraph circle) : Prop :=
  ∃ φ : F.H ≃ G.H, (∀ x, G.other (φ x) = φ (F.other x)) ∧ (∀ x, G.turn (φ x) = φ (F.turn x)) ∧
    ∀ x, G.side (φ x) = F.side x

/-- The points of the skeleton at which an edge of it begins: the starting points of the intervals
and the legs. An edge ends at the next leg or at the end of its interval, which also bears the name
of the interval. -/
abbrev Place (circle : S → Bool) (L : Type) : Type :=
  {s // circle s = false} ⊕ L

/-- The half-edges of the graph drawn from lists: those off the skeleton, and the two sides of each
place. -/
abbrev Half (circle : S → Bool) (V L : Type) : Type :=
  HalfEdge V L ⊕ Place circle L × Bool

/-- The next half-edge at a vertex: at a leg the skeleton arrives, leaves and is followed by the
half-edge off the skeleton. -/
def turnHalf {V L : Type} : Half circle V L → Half circle V L
  | Sum.inl (Sum.inl (v, i)) => Sum.inl (Sum.inl (v, i + 1))
  | Sum.inl (Sum.inr l) => Sum.inr (Sum.inr l, false)
  | Sum.inr (Sum.inr l, false) => Sum.inr (Sum.inr l, true)
  | Sum.inr (Sum.inr l, true) => Sum.inl (Sum.inr l)
  | Sum.inr (Sum.inl s, b) => Sum.inr (Sum.inl s, b)

variable (circle) (D : TangleDiagram S)

/-- The component of the skeleton on which a place lies. -/
noncomputable def site : Place circle D.L → S :=
  Sum.elim Subtype.val fun l => (D.legs_cover l).choose

/-- The places on a component of the skeleton, in order. -/
def places (s : S) : List (Place circle D.L) :=
  (if h : circle s = false then [Sum.inl ⟨s, h⟩] else []) ++ (D.legs s).map Sum.inr

theorem mem_places (s : S) (p : Place circle D.L) :
    p ∈ places circle D s ↔ site circle D p = s := by
  rcases p with ⟨t, ht⟩ | l
  · by_cases h : circle s = false
    · simp [places, site, h, eq_comm]
    · simpa [places, h, site] using fun e : t = s => h (e ▸ ht)
  · have h1 := (D.legs_cover l).choose_spec
    have h2 : (Sum.inr l : Place circle D.L) ∈ places circle D s ↔ l ∈ D.legs s := by
      by_cases h : circle s = false <;> simp [places, h]
    rw [h2]
    refine ⟨fun h => ?_, fun h => h ▸ h1⟩
    by_contra hne
    exact D.legs_disjoint _ _ hne h1 h

theorem nodup_places (s : S) : (places circle D s).Nodup := by
  have h1 : ((D.legs s).map (Sum.inr : D.L → Place circle D.L)).Nodup :=
    (D.legs_nodup s).map Sum.inr_injective
  by_cases h : circle s = false <;> simpa [places, h] using h1

open Classical in
/-- The next place on the component of a place. After the last one, a circle comes back to its
first leg and an interval to its end. -/
noncomputable def next : Equiv.Perm (Place circle D.L) where
  toFun p := (places circle D (site circle D p)).formPerm p
  invFun p := (places circle D (site circle D p)).formPerm.symm p
  left_inv p := by
    have h : site circle D ((places circle D (site circle D p)).formPerm p) = site circle D p :=
      (mem_places ..).1 (List.formPerm_apply_mem_of_mem ((mem_places ..).2 rfl))
    simp only [h]
    exact Equiv.symm_apply_apply _ _
  right_inv p := by
    have h : site circle D ((places circle D (site circle D p)).formPerm.symm p) =
        site circle D p :=
      (mem_places ..).1 (List.formPerm_mem_iff_mem.1 (by
        rw [Equiv.apply_symm_apply]
        exact (mem_places ..).2 rfl))
    simp only [h]
    exact Equiv.apply_symm_apply _ _

theorem site_next (p : Place circle D.L) : site circle D (next circle D p) = site circle D p := by
  classical
  exact (mem_places ..).1 (List.formPerm_apply_mem_of_mem ((mem_places ..).2 rfl))

theorem next_getElem (s : S) (i : ℕ) (h : i < (places circle D s).length) :
    next circle D (places circle D s)[i] =
      (places circle D s)[(i + 1) % (places circle D s).length]'(Nat.mod_lt _ (by omega)) := by
  classical
  have hs : site circle D (places circle D s)[i] = s := (mem_places ..).1 (List.getElem_mem h)
  change (places circle D (site circle D (places circle D s)[i])).formPerm _ = _
  rw [hs]
  exact List.formPerm_apply_getElem _ (nodup_places circle D s) i h

/-- The other half of an edge: off the skeleton it is the one of `D`, and an edge of the skeleton
joins a place to the next one. -/
noncomputable def otherHalf : Half circle D.V D.L → Half circle D.V D.L
  | Sum.inl x => Sum.inl (D.graph.pair x)
  | Sum.inr (p, true) => Sum.inr (next circle D p, false)
  | Sum.inr (p, false) => Sum.inr ((next circle D).symm p, true)

/-- The side of a half-edge on the skeleton. -/
noncomputable def sideHalf : Half circle D.V D.L → Option (S × Bool)
  | Sum.inl _ => none
  | Sum.inr (p, b) => some (site circle D p, b)

theorem reach_linked (v : D.V) (i : Fin 3) {w : D.V ⊕ D.L} (h : D.graph.Linked (Sum.inl v) w) :
    ∃ y, vertexOf y = w ∧ ReflTransGen (fun a b => b = otherHalf circle D a ∨ b = turnHalf a)
      (Sum.inl (Sum.inl (v, i))) (Sum.inl y) := by
  induction h with
  | refl => exact ⟨_, rfl, .refl⟩
  | tail _ h ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    obtain ⟨z, hz, rfl⟩ := h
    refine ⟨_, rfl, ReflTransGen.tail (b := Sum.inl z) ?_ (Or.inl rfl)⟩
    rcases y with ⟨u, j⟩ | l <;> rcases z with ⟨u', k⟩ | l' <;> simp [vertexOf] at hz
    · subst hz
      have h1 := hy.tail (Or.inr rfl)
      have h2 := h1.tail (Or.inr rfl)
      have e : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
      rcases e j k with rfl | rfl | rfl
      exacts [hy, h1, h2]
    · subst hz
      exact hy

theorem pass_places (s : S) (i j : ℕ) (h : i ≤ j) (hj : j < (places circle D s).length) :
    ReflTransGen (fun a b => b = turnHalf (otherHalf circle D a) ∧
        sideHalf circle D b = some (s, true))
      (Sum.inr ((places circle D s)[i], true)) (Sum.inr ((places circle D s)[j], true)) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl
  | succ j h ih =>
    refine (ih (by omega)).tail ⟨?_, ?_⟩
    · have h1 := next_getElem circle D s j (by omega)
      simp only [Nat.mod_eq_of_lt hj] at h1
      obtain ⟨l, hl⟩ : ∃ l, (places circle D s)[j + 1] = Sum.inr l := by
        by_cases hs : circle s = false <;> simp [places, hs]
      rw [otherHalf, h1, hl]
      rfl
    · exact congrArg (fun t => some (t, true)) ((mem_places ..).1 (List.getElem_mem hj))

end SkeletonGraph

open SkeletonGraph

/-- The graph that contains its skeleton, drawn from the lists of a diagram. -/
noncomputable def graphOf [Finite S] (circle : S → Bool) (D : TangleDiagram S) :
    SkeletonGraph circle where
  H := Half circle D.V D.L
  finite_H := inferInstance
  other := otherHalf circle D
  other_other := by
    rintro (x | ⟨p, b | b⟩) <;> simp [otherHalf]
  other_ne := by
    rintro (x | ⟨p, b | b⟩) <;> simp [otherHalf, D.graph.pair_ne]
  turn := turnHalf
  turn_turn_turn := by
    have h : ∀ i : Fin 3, i + 1 + 1 + 1 = i := by decide
    rintro ((⟨v, i⟩ | l) | ⟨s | l, b | b⟩) <;> simp [turnHalf, h]
  side := sideHalf circle D
  side_other := by
    rintro (x | ⟨p, b | b⟩) s c <;> simp only [sideHalf, otherHalf, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq, false_implies]
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      conv_rhs => rw [← (next circle D).apply_symm_apply p]
      exact (site_next ..).symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨site_next .., rfl⟩
  side_turn := by
    rintro ((⟨v, i⟩ | l) | ⟨s | l, b | b⟩) t h <;> simp [turnHalf, sideHalf] at h ⊢
  side_univalent := by
    rintro ((⟨v, i⟩ | l) | ⟨s | l, b | b⟩) h <;> simp [turnHalf] at h
    exacts [⟨s, false, rfl, s.2⟩, ⟨s, true, rfl, s.2⟩]
  exists_start s h := ⟨Sum.inr (Sum.inl ⟨s, h⟩, true), rfl, rfl⟩
  passes := by
    rintro s (x | ⟨p, b | b⟩) (y | ⟨q, c | c⟩) hx hy <;>
      simp only [sideHalf, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_false, and_true]
        at hx hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_places ..).2 hx)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_places ..).2 hy)
    exact (le_total i j).imp (pass_places circle D s i j · hj) (pass_places circle D s j i · hi)
  linked := by
    rintro ((⟨v, i⟩ | l) | ⟨p, b⟩)
    · obtain ⟨l, hl⟩ := D.linked_leg v
      obtain ⟨y, hy, h⟩ := reach_linked circle D v i hl
      obtain rfl : y = Sum.inr l := by
        rcases y with ⟨w, j⟩ | m
        · simp [vertexOf] at hy
        · simpa [vertexOf] using hy
      exact ⟨Sum.inr (Sum.inr l, false), by simp [sideHalf], h.tail (Or.inr rfl)⟩
    · exact ⟨Sum.inr (Sum.inr l, false), by simp [sideHalf], .single (Or.inr rfl)⟩
    · exact ⟨Sum.inr (p, b), by simp [sideHalf], .refl⟩

namespace SkeletonGraph

section

variable {D E : TangleDiagram S} {g : D.L → E.L} {s : S} {k : ℕ}

theorem getElem_places_of_rotate
    (h : (places circle E s).rotate k = (places circle D s).map (Sum.map id g)) (i : ℕ)
    (hi : i < (places circle D s).length) :
    ∃ hi' : (i + k) % (places circle E s).length < (places circle E s).length,
      (places circle E s)[(i + k) % (places circle E s).length] =
        Sum.map id g (places circle D s)[i] := by
  have hl : (places circle E s).length = (places circle D s).length := by
    simpa using congrArg List.length h
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  have h1 : ((places circle E s).rotate k)[i]'(by simpa [hl] using hi) =
      ((places circle D s).map (Sum.map id g))[i]'(by simpa using hi) := by
    simp only [h]
  simpa [List.getElem_rotate] using h1

theorem next_map (h : (places circle E s).rotate k = (places circle D s).map (Sum.map id g))
    (p : Place circle D.L) (hp : site circle D p = s) :
    site circle E (Sum.map id g p) = s ∧
      next circle E (Sum.map id g p) = Sum.map id g (next circle D p) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_places ..).2 hp)
  have hl : (places circle E s).length = (places circle D s).length := by
    simpa using congrArg List.length h
  obtain ⟨h1, h2⟩ := getElem_places_of_rotate h i hi
  obtain ⟨h3, h4⟩ := getElem_places_of_rotate h ((i + 1) % (places circle D s).length)
    (Nat.mod_lt _ (by omega))
  rw [← h2]
  refine ⟨(mem_places ..).1 (List.getElem_mem _), ?_⟩
  rw [next_getElem, next_getElem, ← h4]
  congr 1
  simp only [hl, Nat.mod_add_mod, Nat.add_right_comm]

theorem rotate_places (hl : (places circle E s).length = (places circle D s).length)
    (hn : ∀ p, next circle E (Sum.map id g p) = Sum.map id g (next circle D p))
    (h0 : ∀ (h : 0 < (places circle D s).length), ∃ h' : k < (places circle E s).length,
      (places circle E s)[k] = Sum.map id g (places circle D s)[0]) :
    (places circle E s).rotate k = (places circle D s).map (Sum.map id g) := by
  refine List.ext_getElem (by simpa using hl) fun i hi hi' => ?_
  rw [List.getElem_rotate, List.getElem_map]
  have hi1 : i < (places circle D s).length := by simpa using hi'
  induction i with
  | zero =>
    obtain ⟨h1, h2⟩ := h0 hi1
    simpa [Nat.mod_eq_of_lt h1] using h2
  | succ i ih =>
    have h1 := ih (by rw [List.length_rotate]; omega) (by rw [List.length_map]; omega) (by omega)
    have h2 := congrArg (next circle E) h1
    rw [next_getElem, hn, next_getElem] at h2
    simp only [Nat.mod_eq_of_lt hi1] at h2
    rw [← h2]
    congr 1
    simp only [Nat.mod_add_mod, Nat.add_right_comm]

end

section

variable {D E : TangleDiagram S} (φ : Half circle D.V D.L ≃ Half circle E.V E.L)

theorem exists_vertex_of_same (ht : ∀ x, turnHalf (φ x) = φ (turnHalf x))
    (hs : ∀ x, sideHalf circle E (φ x) = sideHalf circle D x) (v : D.V) :
    ∃ w j, ∀ i, φ (Sum.inl (Sum.inl (v, i))) = Sum.inl (Sum.inl (w, i + j)) := by
  have h0 := hs (Sum.inl (Sum.inl (v, 0)))
  have h1 := hs (turnHalf (Sum.inl (Sum.inl (v, 0))))
  rw [← ht] at h1
  rcases h : φ (Sum.inl (Sum.inl (v, 0))) with (⟨w, j⟩ | l) | p
  · have h2 := ht (Sum.inl (Sum.inl (v, 0)))
    have h3 := ht (turnHalf (Sum.inl (Sum.inl (v, 0))))
    rw [← h2, h] at h3
    rw [h] at h2
    have e : ∀ j : Fin 3, j + 1 + 1 = 2 + j := by decide
    refine ⟨w, j, fun i => ?_⟩
    fin_cases i
    · simpa using h
    · exact h2.symm.trans (congrArg (fun k => Sum.inl (Sum.inl (w, k))) (add_comm j 1))
    · exact h3.symm.trans (congrArg (fun k => Sum.inl (Sum.inl (w, k))) (e j))
  · simp [h, turnHalf, sideHalf] at h1
  · simp [h, sideHalf] at h0

theorem exists_leg_of_same (ht : ∀ x, turnHalf (φ x) = φ (turnHalf x))
    (hs : ∀ x, sideHalf circle E (φ x) = sideHalf circle D x) (l : D.L) :
    ∃ m, φ (Sum.inl (Sum.inr l)) = Sum.inl (Sum.inr m) := by
  have h0 := hs (Sum.inl (Sum.inr l))
  have h1 := hs (turnHalf (Sum.inl (Sum.inr l)))
  rw [← ht] at h1
  rcases h : φ (Sum.inl (Sum.inr l)) with (⟨w, j⟩ | m) | p
  · simp [h, turnHalf, sideHalf] at h1
  · exact ⟨m, rfl⟩
  · simp [h, sideHalf] at h0

end

end SkeletonGraph

/-- Equivalent diagrams are those that draw isomorphic graphs: the isomorphism preserves the
skeleton and the cyclic orders off it. -/
theorem equivalent_iff_same_graphOf [Finite S] (D E : TangleDiagram S) :
    TangleDiagram.Equivalent circle D E ↔ (graphOf circle D).Same (graphOf circle E) := by
  constructor
  · rintro ⟨f, g, r, hp, hl⟩
    have hrot (s) : ∃ k,
        (places circle E s).rotate k = (places circle D s).map (Sum.map id g) := by
      have h := hl s
      cases hs : circle s <;> simp [hs, SiteKind.SameLegs] at h
      · exact ⟨0, by simp [places, hs, h]⟩
      · obtain ⟨k, hk⟩ := h
        exact ⟨k, by simp [places, hs, ← List.map_rotate, hk]⟩
    choose k hk using hrot
    have hnext (p) := (next_map (hk _) p rfl).2
    have hsymm (p) : (next circle E).symm (Sum.map id g p) =
        Sum.map id g ((next circle D).symm p) := by
      rw [Equiv.symm_apply_eq, hnext, Equiv.apply_symm_apply]
    refine ⟨⟨Sum.map (TangleDiagram.turnMap f g r) (Prod.map (Sum.map id g) id),
      Sum.map (TangleDiagram.turnMap f.symm g.symm fun w => -r (f.symm w))
        (Prod.map (Sum.map id g.symm) id), ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro (x | ⟨s | l, b⟩)
      · exact congrArg Sum.inl (TangleDiagram.turnMap_symm_turnMap f g r x)
      · rfl
      · exact congrArg (fun m => Sum.inr (Sum.inr m, b)) (g.symm_apply_apply l)
    · rintro (x | ⟨s | l, b⟩)
      · exact congrArg Sum.inl (TangleDiagram.turnMap_turnMap_symm f g r x)
      · rfl
      · exact congrArg (fun m => Sum.inr (Sum.inr m, b)) (g.apply_symm_apply l)
    · rintro (x | ⟨p, b | b⟩)
      · exact congrArg Sum.inl (hp x)
      · exact congrArg (fun q => Sum.inr (q, true)) (hsymm p)
      · exact congrArg (fun q => Sum.inr (q, false)) (hnext p)
    · rintro ((⟨v, i⟩ | l) | ⟨s | l, b | b⟩)
      · exact congrArg (fun j => Sum.inl (Sum.inl (f v, j))) (add_right_comm i (r v) 1)
      all_goals rfl
    · rintro (x | ⟨p, b⟩)
      · rfl
      · exact congrArg (fun t => some (t, b)) (next_map (hk _) p rfl).1
  · rintro ⟨φ, ho, ht, hs⟩
    change Half circle D.V D.L ≃ Half circle E.V E.L at φ
    change ∀ x, otherHalf circle E (φ x) = φ (otherHalf circle D x) at ho
    change ∀ x, turnHalf (φ x) = φ (turnHalf x) at ht
    change ∀ x, sideHalf circle E (φ x) = sideHalf circle D x at hs
    have ht' (x) : turnHalf (φ.symm x) = φ.symm (turnHalf x) := by
      rw [Equiv.eq_symm_apply, ← ht, Equiv.apply_symm_apply]
    have hs' (x) : sideHalf circle D (φ.symm x) = sideHalf circle E x := by
      rw [← hs, Equiv.apply_symm_apply]
    choose f r hf using exists_vertex_of_same φ ht hs
    choose f' r' hf' using exists_vertex_of_same φ.symm ht' hs'
    choose g hg using exists_leg_of_same φ ht hs
    choose g' hg' using exists_leg_of_same φ.symm ht' hs'
    let F : D.V ≃ E.V := ⟨f, f', fun v => by
      have h := hf' (f v) (0 + r v)
      rw [← hf, Equiv.symm_apply_apply] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.1.symm, fun w => by
      have h := hf (f' w) (0 + r' w)
      rw [← hf', Equiv.apply_symm_apply] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.1.symm⟩
    let G : D.L ≃ E.L := ⟨g, g', fun l => by
      have h := hg' (g l)
      rw [← hg, Equiv.symm_apply_apply] at h
      simpa using h.symm, fun m => by
      have h := hg (g' m)
      rw [← hg', Equiv.apply_symm_apply] at h
      simpa using h.symm⟩
    have hinl (x : HalfEdge D.V D.L) :
        φ (Sum.inl x) = Sum.inl (TangleDiagram.turnMap F G r x) := by
      rcases x with ⟨v, i⟩ | l
      exacts [hf v i, hg l]
    have hinr (p : Place circle D.L) (b : Bool) :
        φ (Sum.inr (p, b)) = Sum.inr (Sum.map id G p, b) := by
      rcases p with s | l
      · have h1 := ht (Sum.inr (Sum.inl s, b))
        have h2 := hs (Sum.inr (Sum.inl s, b))
        rcases h : φ (Sum.inr (Sum.inl s, b)) with (⟨v, i⟩ | m) | ⟨t | m, _ | _⟩ <;>
          simp [h, turnHalf, sideHalf, site] at h1 h2
        all_goals
          obtain ⟨e, rfl⟩ := h2
          rw [Subtype.ext e]
          rfl
      · have h1 := (ht (Sum.inl (Sum.inr l))).symm
        rw [hg] at h1
        have h2 := (ht (turnHalf (Sum.inl (Sum.inr l)))).symm
        rw [h1] at h2
        cases b
        exacts [h1, h2]
    refine ⟨F, G, r, fun x => ?_, fun s => ?_⟩
    · have h := ho (Sum.inl x)
      rw [hinl] at h
      exact Sum.inl_injective (h.trans (hinl _))
    · have hsite (p) : site circle E (Sum.map id G p) = site circle D p := by
        have h := hs (Sum.inr (p, true))
        rw [hinr] at h
        simpa [sideHalf] using h
      have hnext (p) : next circle E (Sum.map id G p) = Sum.map id G (next circle D p) := by
        have h := ho (Sum.inr (p, true))
        rw [hinr] at h
        exact (Prod.mk.inj (Sum.inr_injective (h.trans (hinr _ _)))).1
      have hm : Function.Injective (Sum.map id G : Place circle D.L → Place circle E.L) :=
        Sum.map_injective.2 ⟨Function.injective_id, G.injective⟩
      have hperm : (places circle E s).Perm ((places circle D s).map (Sum.map id G)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_places ..) ((nodup_places ..).map hm)).2
          fun q => ?_
        obtain ⟨p, rfl⟩ := (Sum.map_surjective.2 ⟨Function.surjective_id, G.surjective⟩) q
        rw [List.mem_map_of_injective hm, mem_places, mem_places, hsite]
      have hl : (places circle E s).length = (places circle D s).length := by
        simpa using hperm.length_eq
      cases hc : circle s
      · have h := rotate_places (k := 0) hl hnext fun h => ⟨by omega, by simp [places, hc]⟩
        have e : ((E.legs s).map Sum.inr : List (Place circle E.L)) =
            ((D.legs s).map G).map Sum.inr := by
          simpa [places, hc, Function.comp_def] using h
        simpa [hc, SiteKind.SameLegs] using Sum.inr_injective.list_map e
      · obtain ⟨k, hk⟩ : ∃ k,
            (places circle E s).rotate k = (places circle D s).map (Sum.map id G) := by
          by_cases h0 : 0 < (places circle D s).length
          · obtain ⟨k, hk, h⟩ := List.getElem_of_mem
              (hperm.mem_iff.2 (List.mem_map_of_mem (List.getElem_mem h0)))
            exact ⟨k, rotate_places hl hnext fun _ => ⟨hk, h⟩⟩
          · exact ⟨0, rotate_places hl hnext fun h => absurd h h0⟩
        have e : (((E.legs s).rotate k).map Sum.inr : List (Place circle E.L)) =
            ((D.legs s).map G).map Sum.inr := by
          simpa [places, hc, ← List.map_rotate, Function.comp_def] using hk
        simpa [hc, SiteKind.SameLegs] using ⟨k, Sum.inr_injective.list_map e⟩

/-- The orbit of a point under a permutation of a finite set, listed from this point on. -/
theorem exists_orbit_list {P : Type} [Finite P] [DecidableEq P] (N : Equiv.Perm P) (p : P) :
    ∃ t : List P, (p :: t).Nodup ∧ (∀ q, q ∈ p :: t ↔ N.SameCycle p q) ∧
      ∀ q ∈ p :: t, (p :: t).formPerm q = N q := by
  have := Fintype.ofFinite P
  by_cases hp : N p = p
  · refine ⟨[], by simp, fun q => ?_, fun q hq => ?_⟩
    · rw [List.mem_singleton]
      exact ⟨fun h => h ▸ Equiv.Perm.SameCycle.refl _ _, fun h => (h.eq_of_left hp).symm⟩
    · obtain rfl := List.mem_singleton.1 hq
      simpa using hp.symm
  · have hs : p ∈ N.support := Equiv.Perm.mem_support.2 hp
    obtain ⟨q, t, ht⟩ := List.exists_cons_of_ne_nil
      (mt Equiv.Perm.toList_eq_nil_iff.1 (not_not.2 hs))
    obtain rfl : q = p := by simpa [ht] using N.toList_getElem_zero p hs
    refine ⟨t, ht ▸ N.nodup_toList _, fun r => ?_, fun r hr => ?_⟩
    · rw [← ht, Equiv.Perm.mem_toList_iff, and_iff_left hs]
    · rw [← ht, Equiv.Perm.mem_toList_iff] at hr
      rw [← ht, Equiv.Perm.formPerm_toList, hr.1.cycleOf_apply]

/-- The points of a finite set on which a rotation of order three is free are numbered by its
orbits and the three slots. -/
theorem exists_fin_three {T : Type} [Finite T] (t : T → T) (h3 : ∀ x, t (t (t x)) = x)
    (h : ∀ x, t x ≠ x) :
    ∃ (V : Type) (_ : Finite V) (e : V × Fin 3 ≃ T), ∀ v i, e (v, i + 1) = t (e (v, i)) := by
  let a (i : Fin 3) : T → T := t^[i]
  have ha (i j x) : a (i + j) x = a i (a j x) := by
    fin_cases i <;> fin_cases j <;> simp [a, h3]
  have h1 (i x) (hx : a i x = x) : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd hx (h x)
    · exact absurd ((congrArg t hx).symm.trans (h3 x)) (h x)
  let r : Setoid T := ⟨fun x y => ∃ i, a i x = y, fun x => ⟨0, rfl⟩,
    fun ⟨i, h⟩ => ⟨-i, by rw [← h, ← ha, neg_add_cancel]; rfl⟩,
    fun ⟨i, h⟩ ⟨j, h'⟩ => ⟨j + i, by rw [ha, h, h']⟩⟩
  refine ⟨Quotient r, inferInstance, Equiv.ofBijective (fun p => a p.2 p.1.out) ⟨?_, ?_⟩,
    fun v i => (congrArg (a · v.out) (add_comm i 1)).trans (ha 1 i _)⟩
  · rintro ⟨v, i⟩ ⟨w, j⟩ e
    have e' : a (-j + i) v.out = w.out := by
      rw [ha, show a i v.out = a j w.out from e, ← ha, neg_add_cancel]
      rfl
    obtain rfl : v = w := Quotient.out_equiv_out.1 ⟨_, e'⟩
    rw [neg_add_eq_zero.1 (h1 _ _ e')]
  · intro x
    obtain ⟨i, hi⟩ := Quotient.mk_out (s := r) x
    exact ⟨(⟦x⟧, i), hi⟩

namespace SkeletonGraph

section

variable (G : SkeletonGraph circle) {x y : G.H} {s : S}

theorem turn_injective : Function.Injective G.turn := fun x y h => by
  rw [← G.turn_turn_turn x, h, G.turn_turn_turn]

theorem side_arrive (h : G.side x = some (s, false)) (hx : G.turn x ≠ x) :
    G.side (G.turn x) = some (s, true) ∧ G.side (G.turn (G.turn x)) = none := by
  have h1 := (G.side_turn x s hx).2 h
  have hx1 := G.turn_injective.ne hx
  refine ⟨h1, ?_⟩
  by_contra hne
  obtain ⟨⟨t, b | b⟩, hb⟩ := Option.ne_none_iff_exists'.1 hne
  · have h2 := (G.side_turn _ t (G.turn_injective.ne hx1)).2 hb
    simp [G.turn_turn_turn, h] at h2
  · have h2 := (G.side_turn _ t hx1).1 hb
    simp [h1] at h2

theorem side_leave (h : G.side x = some (s, true)) (hx : G.turn x ≠ x) :
    G.side (G.turn (G.turn x)) = some (s, false) ∧ G.side (G.turn x) = none := by
  have hx2 := G.turn_injective.ne (G.turn_injective.ne hx)
  have h1 := (G.side_turn (G.turn (G.turn x)) s hx2).1 (by rwa [G.turn_turn_turn])
  have h2 := (G.side_arrive h1 hx2).2
  rw [G.turn_turn_turn] at h2
  exact ⟨h1, h2⟩

theorem turn_ne_of_side (h : G.side x = none) : G.turn x ≠ x := fun hx => by
  obtain ⟨s, b, hb, -⟩ := G.side_univalent x hx
  simp [h] at hb

theorem side_off (h : G.side x = none) :
    (G.side (G.turn x) = none ∧ G.side (G.turn (G.turn x)) = none) ∨
      ∃ s, G.side (G.turn x) = some (s, false) ∧ G.side (G.turn (G.turn x)) = some (s, true) := by
  have hx := G.turn_ne_of_side h
  have hx1 := G.turn_injective.ne hx
  rcases h1 : G.side (G.turn x) with _ | ⟨s, b | b⟩
  · refine Or.inl ⟨rfl, ?_⟩
    rcases h2 : G.side (G.turn (G.turn x)) with _ | ⟨s, b | b⟩
    · rfl
    · have h3 := (G.side_arrive h2 (G.turn_injective.ne hx1)).1
      simp [G.turn_turn_turn, h] at h3
    · simpa [h1] using (G.side_turn _ s hx1).1 h2
  · exact Or.inr ⟨s, rfl, (G.side_arrive h1 hx1).1⟩
  · simpa [h] using (G.side_turn _ s hx).1 h1

theorem side_of_pass (h : ReflTransGen (fun a b => b = G.turn (G.other a) ∧
    G.side b = some (s, true)) x y) (hx : G.side x = some (s, true)) :
    G.side y = some (s, true) := by
  rcases h.cases_tail with rfl | ⟨z, -, -, h⟩
  exacts [hx, h]

theorem start_unique (hx : G.turn x = x) (hy : G.turn y = y) (hxs : G.side x = some (s, true))
    (hys : G.side y = some (s, true)) : x = y := by
  have key {x y : G.H} (hy : G.turn y = y) (hxs : G.side x = some (s, true))
      (hys : G.side y = some (s, true)) (h : ReflTransGen (fun a b => b = G.turn (G.other a) ∧
        G.side b = some (s, true)) x y) : x = y := by
    rcases h.cases_tail with rfl | ⟨z, h, hz, -⟩
    · rfl
    · have h1 := G.side_other z s true (G.side_of_pass h hxs)
      rw [← G.turn_injective (hy.trans hz), hys] at h1
      simp at h1
  rcases G.passes s x y hxs hys with h | h
  exacts [key hy hxs hys h, (key hx hys hxs h).symm]

theorem stop_unique (hx : G.turn x = x) (hy : G.turn y = y) (hxs : G.side x = some (s, false))
    (hys : G.side y = some (s, false)) : x = y := by
  have key {x z : G.H} (hx : G.turn x = x) (hxs : G.side x = some (s, false))
      (h : ReflTransGen (fun a b => b = G.turn (G.other a) ∧ G.side b = some (s, true))
        (G.other x) z) : G.other x = z := by
    rcases h.cases_head with h | ⟨z, ⟨hz, h⟩, -⟩
    · exact h
    · rw [hz, G.other_other, hx, hxs] at h
      simp at h
  rcases G.passes s (G.other x) (G.other y) (G.side_other x s _ hxs) (G.side_other y s _ hys)
    with h | h
  · rw [← G.other_other x, key hx hxs h, G.other_other]
  · rw [← G.other_other y, key hy hys h, G.other_other]

/-- An interval of the skeleton ends at a univalent vertex, as the graph is finite. -/
theorem exists_stop (h : circle s = false) : ∃ x, G.turn x = x ∧ G.side x = some (s, false) := by
  by_contra hne
  push Not at hne
  have := G.finite_H
  let σ (x : {x // G.side x = some (s, true)}) : {x // G.side x = some (s, true)} :=
    ⟨G.turn (G.other x), (G.side_arrive (G.side_other x s true x.2)
      fun h => hne _ h (G.side_other x s true x.2)).1⟩
  have hσ : Function.Injective σ := fun x y h => by
    have h1 := G.turn_injective (congrArg Subtype.val h)
    exact Subtype.ext (by rw [← G.other_other x, h1, G.other_other])
  obtain ⟨x, hx, hxs⟩ := G.exists_start s h
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hσ ⟨x, hxs⟩
  have h1 := G.turn_injective ((congrArg Subtype.val hy).trans hx.symm)
  have h2 := G.side_other y s true y.2
  rw [h1, hxs] at h2
  simp at h2

end

/-- The half-edges of a graph that contains its skeleton, named as those of a graph drawn from
lists. -/
theorem exists_coordinates (G : SkeletonGraph circle) :
    ∃ (V L : Type) (_ : Finite V) (_ : Finite L) (ψ : Half circle V L ≃ G.H)
      (c : Place circle L → S), (∀ s, c (Sum.inl s) = s) ∧ (∀ x, G.turn (ψ x) = ψ (turnHalf x)) ∧
        (∀ x, G.side (ψ (Sum.inl x)) = none) ∧
          ∀ p b, G.side (ψ (Sum.inr (p, b))) = some (c p, b) := by
  have := G.finite_H
  choose start hst hs using fun s : {s // circle s = false} => G.exists_start s s.2
  choose stop het he using fun s : {s // circle s = false} => G.exists_stop s.2
  let T := {x // G.side x = none ∧ G.side (G.turn x) = none ∧ G.side (G.turn (G.turn x)) = none}
  let L := {x // G.side x = none ∧ G.side (G.turn x) ≠ none}
  obtain ⟨V, _, e, hturn⟩ := exists_fin_three
    (fun x : T => ⟨G.turn x, x.2.2.1, x.2.2.2, by rw [G.turn_turn_turn]; exact x.2.1⟩)
    (fun x => Subtype.ext (G.turn_turn_turn x))
    fun x h => G.turn_ne_of_side x.2.1 (congrArg Subtype.val h)
  have hL (l : L) : ∃ s, G.side (G.turn l) = some (s, false) ∧
      G.side (G.turn (G.turn l)) = some (s, true) :=
    (G.side_off l.2.1).resolve_left fun h => l.2.2 h.1
  choose c hc0 hc1 using hL
  let ψ : Half circle V L → G.H
    | Sum.inl (Sum.inl p) => (e p).1
    | Sum.inl (Sum.inr l) => l.1
    | Sum.inr (Sum.inl s, true) => start s
    | Sum.inr (Sum.inl s, false) => stop s
    | Sum.inr (Sum.inr l, false) => G.turn l
    | Sum.inr (Sum.inr l, true) => G.turn (G.turn l)
  have hnone (x) : G.side (ψ (Sum.inl x)) = none := by
    rcases x with p | l
    exacts [(e p).2.1, l.2.1]
  have hsome (p b) : G.side (ψ (Sum.inr (p, b))) = some (Sum.elim Subtype.val c p, b) := by
    rcases p with s | l <;> cases b
    exacts [he s, hs s, hc0 l, hc1 l]
  refine ⟨V, L, inferInstance, inferInstance, Equiv.ofBijective ψ ⟨?_, ?_⟩,
    Sum.elim Subtype.val c, fun s => rfl, ?_, hnone, hsome⟩
  · have hfix (s b) : G.turn (ψ (Sum.inr (Sum.inl s, b))) = ψ (Sum.inr (Sum.inl s, b)) := by
      cases b
      exacts [het s, hst s]
    have hmove (l b) : G.turn (ψ (Sum.inr (Sum.inr l, b))) ≠ ψ (Sum.inr (Sum.inr l, b)) := by
      have h := G.turn_injective.ne (G.turn_ne_of_side l.2.1)
      cases b
      exacts [h, G.turn_injective.ne h]
    rintro (x | ⟨p, b⟩) (y | ⟨q, d⟩) h
    · rcases x with p | l <;> rcases y with q | m
      · rw [e.injective (Subtype.ext h)]
      · exact absurd ((congrArg (fun x => G.side (G.turn x)) h).symm.trans (e p).2.2.1) m.2.2
      · exact absurd ((congrArg (fun x => G.side (G.turn x)) h).trans (e q).2.2.1) l.2.2
      · rw [Subtype.ext h]
    · simpa [hnone, hsome] using congrArg G.side h
    · simpa [hnone, hsome] using congrArg G.side h
    · have h1 := congrArg G.side h
      simp only [hsome, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨h1, rfl⟩ := h1
      rcases p with s | l <;> rcases q with t | m
      · rw [Subtype.ext h1]
      · exact absurd (h ▸ hfix s b) (hmove m b)
      · exact absurd (h ▸ hfix t b) (hmove l b)
      · cases b
        · rw [Subtype.ext (G.turn_injective h)]
        · rw [Subtype.ext (G.turn_injective (G.turn_injective h))]
  · intro x
    rcases h : G.side x with _ | ⟨s, b⟩
    · by_cases h1 : G.side (G.turn x) = none
      · have h2 : G.side (G.turn (G.turn x)) = none := by
          rcases G.side_off h with h | ⟨s, h, -⟩
          exacts [h.2, by simp [h] at h1]
        exact ⟨Sum.inl (Sum.inl (e.symm ⟨x, h, h1, h2⟩)),
          congrArg Subtype.val (e.apply_symm_apply _)⟩
      · exact ⟨Sum.inl (Sum.inr ⟨x, h, h1⟩), rfl⟩
    · by_cases hx : G.turn x = x
      · obtain ⟨t, d, h1, ht⟩ := G.side_univalent x hx
        obtain ⟨rfl, rfl⟩ : s = t ∧ b = d := by simpa [h] using h1
        cases b
        · exact ⟨Sum.inr (Sum.inl ⟨s, ht⟩, false), G.stop_unique (het _) hx (he _) h⟩
        · exact ⟨Sum.inr (Sum.inl ⟨s, ht⟩, true), G.start_unique (hst _) hx (hs _) h⟩
      · cases b
        · exact ⟨Sum.inr (Sum.inr ⟨G.turn (G.turn x), (G.side_arrive h hx).2, by
            simp [G.turn_turn_turn, h]⟩, false), G.turn_turn_turn x⟩
        · exact ⟨Sum.inr (Sum.inr ⟨G.turn x, (G.side_leave h hx).2, by
            simp [(G.side_leave h hx).1]⟩, true), G.turn_turn_turn x⟩
  · rintro ((⟨v, i⟩ | l) | ⟨s | l, b | b⟩)
    · exact (congrArg Subtype.val (hturn v i)).symm
    exacts [rfl, het s, hst s, rfl, G.turn_turn_turn _]

end SkeletonGraph

/-- Every uni-trivalent graph that contains its skeleton, with a component of the skeleton in each
component of the graph, is drawn from the lists of a diagram. -/
theorem exists_graphOf_same [Finite S] (G : SkeletonGraph circle) :
    ∃ D : TangleDiagram S, (graphOf circle D).Same G := by
  classical
  obtain ⟨V, L, _, _, ψ, c, hc, hturn, hnone, hsome⟩ := G.exists_coordinates
  have hpair (x) : ∃ y, G.other (ψ (Sum.inl x)) = ψ (Sum.inl y) := by
    obtain ⟨y | ⟨p, b⟩, hy⟩ := ψ.surjective (G.other (ψ (Sum.inl x)))
    · exact ⟨y, hy.symm⟩
    · have h := G.side_other _ _ _ (hsome p b)
      simp [hy, G.other_other, hnone] at h
  have hnext (p b) : ∃ q, G.other (ψ (Sum.inr (p, b))) = ψ (Sum.inr (q, !b)) ∧ c q = c p := by
    have h := G.side_other _ _ _ (hsome p b)
    obtain ⟨y | ⟨q, d⟩, hy⟩ := ψ.surjective (G.other (ψ (Sum.inr (p, b))))
    · simp [← hy, hnone] at h
    · simp only [← hy, hsome, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h, rfl⟩ := h
      exact ⟨q, hy.symm, h⟩
  choose pair hpair using hpair
  choose step hnext hc' using hnext
  have hstep (b p) : step (step p b) (!b) = p := by
    have h := G.other_other (ψ (Sum.inr (p, b)))
    rw [hnext, hnext] at h
    simpa using h
  let N : Equiv.Perm (Place circle L) := ⟨(step · true), (step · false), hstep true, hstep false⟩
  -- The places on one component are those that follow each other.
  have hpass {p q : Place circle L} (h : ReflTransGen (fun a b => b = G.turn (G.other a) ∧
      G.side b = some (c p, true)) (ψ (Sum.inr (p, true))) (ψ (Sum.inr (q, true)))) :
      N.SameCycle p q := by
    suffices ∀ z, ReflTransGen (fun a b => b = G.turn (G.other a) ∧
        G.side b = some (c p, true)) (ψ (Sum.inr (p, true))) z →
          ∃ q, z = ψ (Sum.inr (q, true)) ∧ N.SameCycle p q by
      obtain ⟨r, hr, h⟩ := this _ h
      obtain rfl : q = r := by simpa using hr
      exact h
    intro z hz
    induction hz with
    | refl => exact ⟨p, rfl, .refl _ _⟩
    | tail _ h ih =>
      obtain ⟨q, rfl, hq⟩ := ih
      obtain ⟨rfl, h⟩ := h
      have hturn' (r : Place circle L) (s)
          (h : G.side (ψ (turnHalf (Sum.inr (r, false)))) = some (s, true)) :
          ψ (turnHalf (Sum.inr (r, false))) = ψ (Sum.inr (r, true)) := by
        rcases r with t | l
        · simp [turnHalf, hsome] at h
        · rfl
      refine ⟨N q, ?_, Equiv.Perm.sameCycle_apply_right.2 hq⟩
      rw [hnext, hturn] at h ⊢
      exact hturn' _ _ h
  have hN (p q) : N.SameCycle p q ↔ c q = c p := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (hc' _ true).trans ih
    · rcases G.passes (c p) _ _ (hsome p true) (h ▸ hsome q true) with h' | h'
      exacts [hpass h', (hpass (h ▸ h')).symm]
  -- The places of each component, listed in order.
  have hQ (s) : ∃ (legs : List L) (Q : List (Place circle L)),
      Q = (if h : circle s = false then [Sum.inl ⟨s, h⟩] else []) ++ legs.map Sum.inr ∧
        Q.Nodup ∧ (∀ q, q ∈ Q ↔ c q = s) ∧ ∀ q ∈ Q, Q.formPerm q = N q := by
    have hinr {t : List (Place circle L)} (ht : ∀ q ∈ t, ∃ l, Sum.inr l = q) :
        ∃ legs : List L, legs.map Sum.inr = t := by
      have h : t ∈ Set.range (List.map (Sum.inr : L → Place circle L)) := by
        rw [Set.range_list_map]
        exact ht
      exact h
    by_cases hs : circle s = false
    · obtain ⟨t, h1, h2, h3⟩ := exists_orbit_list N (Sum.inl ⟨s, hs⟩)
      obtain ⟨legs, rfl⟩ := hinr (t := t) fun q hq => by
        rcases q with u | l
        · have h := (hN _ _).1 ((h2 _).1 (List.mem_cons_of_mem _ hq))
          rw [hc, hc] at h
          obtain rfl : u = ⟨s, hs⟩ := Subtype.ext h
          exact absurd hq (List.nodup_cons.1 h1).1
        · exact ⟨l, rfl⟩
      exact ⟨legs, _, by simp [hs], h1, fun q => by rw [h2, hN, hc], h3⟩
    · by_cases hp : ∃ p, c p = s
      · obtain ⟨p, rfl⟩ := hp
        obtain ⟨t, h1, h2, h3⟩ := exists_orbit_list N p
        obtain ⟨legs, ht⟩ := hinr (t := p :: t) fun q hq => by
          rcases q with u | l
          · have h := (hN _ _).1 ((h2 _).1 hq)
            rw [hc] at h
            exact absurd (h ▸ u.2) hs
          · exact ⟨l, rfl⟩
        exact ⟨legs, p :: t, by simp [hs, ht], h1, fun q => by rw [h2, hN], h3⟩
      · exact ⟨[], [], by simp [hs], List.nodup_nil,
          fun q => by simpa using fun h => hp ⟨q, h⟩, by simp⟩
  choose legs Q hlegs hnodup hmem hform using hQ
  have hl (s l) : l ∈ legs s ↔ c (Sum.inr l) = s := by
    rw [← hmem, hlegs]
    by_cases hs : circle s = false <;> simp [hs]
  have hpp (x) : pair (pair x) = x := by
    have h := G.other_other (ψ (Sum.inl x))
    rw [hpair, hpair] at h
    simpa using h
  let graph : Diagram V L :=
    { pair := ⟨pair, pair, hpp, hpp⟩
      pair_pair := hpp
      pair_ne := fun x h => G.other_ne (ψ (Sum.inl x))
        (by rw [hpair]; exact congrArg (fun y => ψ (Sum.inl y)) h) }
  have hleg (v) : ∃ l, graph.Linked (Sum.inl v) (Sum.inr l) := by
    obtain ⟨y, hy, h⟩ := G.linked (ψ (Sum.inl (Sum.inl (v, 0))))
    by_contra hne
    suffices ∃ w i, y = ψ (Sum.inl (Sum.inl (w, i))) ∧ graph.Linked (Sum.inl v) (Sum.inl w) by
      obtain ⟨w, i, rfl, -⟩ := this
      exact hy (hnone _)
    clear hy
    induction h with
    | refl => exact ⟨v, 0, rfl, ReflTransGen.refl⟩
    | tail _ h ih =>
      obtain ⟨w, i, rfl, hw⟩ := ih
      rcases h with rfl | rfl
      · have h : graph.Linked (Sum.inl v) (vertexOf (pair (Sum.inl (w, i)))) :=
          hw.tail ⟨Sum.inl (w, i), rfl, rfl⟩
        rw [hpair]
        generalize pair (Sum.inl (w, i)) = z at h ⊢
        rcases z with ⟨u, j⟩ | l
        exacts [⟨u, j, rfl, h⟩, absurd ⟨l, h⟩ hne]
      · exact ⟨w, i + 1, hturn _, hw⟩
  let D : TangleDiagram S :=
    { V := V
      L := L
      fintypeV := Fintype.ofFinite V
      decEqV := inferInstance
      fintypeL := Fintype.ofFinite L
      decEqL := inferInstance
      graph := graph
      legs := legs
      legs_nodup := fun s => .of_map _ (List.nodup_append.1 (hlegs s ▸ hnodup s)).2.1
      legs_disjoint := fun s t h l hs ht => h (((hl s l).1 hs).symm.trans ((hl t l).1 ht))
      legs_cover := fun l => ⟨_, (hl _ l).2 rfl⟩
      linked_leg := hleg }
  have hplaces (s) : places circle D s = Q s := (hlegs s).symm
  have hsite (p) : site circle D p = c p := by
    rw [← mem_places, hplaces, hmem]
  have hnextD : SkeletonGraph.next circle D = N := by
    ext1 p
    rw [← hform (c p) p ((hmem _ _).2 rfl), ← hplaces, ← hsite]
    change @List.formPerm _ _ _ p = _
    congr!
  refine ⟨D, ψ, ?_, hturn, ?_⟩
  · rintro (x | ⟨p, b | b⟩)
    · exact hpair x
    · exact (hnext p false).trans
        (congrArg (fun M : Equiv.Perm _ => ψ (Sum.inr (M.symm p, true))) hnextD).symm
    · exact (hnext p true).trans
        (congrArg (fun M : Equiv.Perm _ => ψ (Sum.inr (M p, false))) hnextD).symm
  · rintro (x | ⟨p, b⟩)
    · exact hnone x
    · exact (hsome p b).trans (congrArg (fun t => some (t, b)) (hsite p).symm)

end SkeletonGraph

end TangleDiagramTest

end Jacobi
