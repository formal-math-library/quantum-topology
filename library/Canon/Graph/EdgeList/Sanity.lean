import Canon.Graph.EdgeList
import Canon.Graph.EdgeListCode.Sanity
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Tactic

namespace Graph

/-! ### The data of the graph of a code -/

/-- All the `n` elements of `Fin n` are vertices, whether or not they occur in a pair. -/
theorem vertexSet_toGraph {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).vertexSet = Set.univ := rfl

/-- All the positions of the list are edges. -/
theorem edgeSet_toGraph {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).edgeSet = Set.univ := rfl

/-- A list of `m` pairs of elements of `Fin n` codes a graph with `n` vertices and `m` edges. -/
theorem ncard_vertexSet_toGraph {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).vertexSet.ncard = n := by
  rw [vertexSet_toGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ncard_edgeSet_toGraph {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).edgeSet.ncard = es.length := by
  rw [edgeSet_toGraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The edge at position `i` links `x` and `y` exactly when the `i`-th pair is `(x, y)` or
`(y, x)`. -/
theorem isLink_toGraph_iff {n : ℕ} (es : List (Fin n × Fin n)) (i : Fin es.length)
    (x y : Fin n) : (Code.toGraph es).IsLink i x y ↔ es[i] = (x, y) ∨ es[i] = (y, x) := by
  change s(x, y) = s(es[i].1, es[i].2) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Prod.ext h1.symm h2.symm)
    · exact Or.inr (Prod.ext h2.symm h1.symm)
  · rintro (h | h)
    · exact Or.inl ⟨by rw [h], by rw [h]⟩
    · exact Or.inr ⟨by rw [h], by rw [h]⟩

/-- The ends of the edge at position `i` are the two entries of the `i`-th pair. -/
theorem isLink_toGraph_getElem {n : ℕ} (es : List (Fin n × Fin n)) (i : Fin es.length) :
    (Code.toGraph es).IsLink i es[i].1 es[i].2 := rfl

theorem inc_toGraph_iff {n : ℕ} (es : List (Fin n × Fin n)) (i : Fin es.length) (x : Fin n) :
    (Code.toGraph es).Inc i x ↔ x = es[i].1 ∨ x = es[i].2 := by
  constructor
  · rintro ⟨y, hy⟩
    rcases Sym2.eq_iff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨es[i].2, rfl⟩
    · exact ⟨es[i].1, Sym2.eq_swap⟩

/-! ### Examples: a triangle, a loop, parallel edges, no edges -/

/-- The triangle `0 - 1 - 2 - 0`: the edge at position `0` joins `0` and `1`, in either
order. -/
theorem triangle_isLink_zero :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).IsLink (0 : Fin 3) 0 1 ∧
      (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).IsLink (0 : Fin 3) 1 0 := by
  constructor <;> exact (isLink_toGraph_iff _ _ _ _).2 (by decide)

theorem triangle_isLink_two :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).IsLink (2 : Fin 3) 0 2 :=
  (isLink_toGraph_iff _ _ _ _).2 (by decide)

/-- The edge at position `0` of the triangle does not join `0` and `2`, and the edge at
position `1` does not meet the vertex `0`. -/
theorem triangle_not_isLink :
    ¬ (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).IsLink (0 : Fin 3) 0 2 := by
  rw [isLink_toGraph_iff]
  decide

theorem triangle_not_inc : ¬ (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).Inc (1 : Fin 3) 0 := by
  rw [inc_toGraph_iff]
  decide

/-- Any two distinct vertices of the triangle are adjacent. -/
theorem triangle_adj (x y : Fin 3) (hxy : x ≠ y) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).Adj x y := by
  have h : ∀ x y : Fin 3, x ≠ y → ∃ i : Fin 3,
      [((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)][i] = (x, y) ∨
        [((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)][i] = (y, x) := by decide
  obtain ⟨i, hi⟩ := h x y hxy
  exact ⟨i, (isLink_toGraph_iff _ _ _ _).2 hi⟩

/-- A pair with equal entries is a loop. -/
theorem loop_isLoopAt : (Code.toGraph (n := 1) [(0, 0)]).IsLoopAt (0 : Fin 1) 0 :=
  (isLink_toGraph_iff _ _ _ _).2 (by decide)

/-- A repeated pair gives two parallel edges: two different edges with the same ends. -/
theorem parallel_isLink :
    (Code.toGraph (n := 2) [(0, 1), (0, 1)]).IsLink (0 : Fin 2) 0 1 ∧
      (Code.toGraph (n := 2) [(0, 1), (0, 1)]).IsLink (1 : Fin 2) 0 1 := by
  constructor <;> exact (isLink_toGraph_iff _ _ _ _).2 (by decide)

/-- So the graph of a code need not be simple. -/
theorem not_simple_parallel : ¬ (Code.toGraph (n := 2) [(0, 1), (0, 1)]).Simple := by
  intro h
  have := h.eq_of_isLink parallel_isLink.1 parallel_isLink.2
  exact absurd this (by decide)

/-- The empty list gives the graph on `n` vertices without edges. -/
theorem toGraph_nil (n : ℕ) :
    Code.toGraph ([] : List (Fin n × Fin n)) = noEdge Set.univ (Fin 0) := by
  refine Graph.ext rfl ?_
  intro i
  exact i.elim0

/-- A vertex that occurs in no pair is an isolated vertex of the graph: the code
`(3, [(0, 1)])` has the vertex `2`, which meets no edge. -/
theorem isolated_vertex :
    (2 : Fin 3) ∈ (Code.toGraph (n := 3) [(0, 1)]).vertexSet ∧
      ∀ i, ¬ (Code.toGraph (n := 3) [(0, 1)]).Inc i 2 := by
  refine ⟨trivial, fun i => ?_⟩
  rw [inc_toGraph_iff]
  revert i
  decide

/-! ### Properties -/

/-- The order of the two entries of a pair does not matter: swapping the entries of every
pair gives the same links. -/
theorem isLink_toGraph_map_swap {n : ℕ} (es : List (Fin n × Fin n)) (i : Fin es.length)
    (x y : Fin n) :
    (Code.toGraph (es.map Prod.swap)).IsLink (i.cast (List.length_map _).symm) x y ↔
      (Code.toGraph es).IsLink i x y := by
  rw [isLink_toGraph_iff, isLink_toGraph_iff]
  have h : (es.map Prod.swap)[i.cast (List.length_map (as := es) Prod.swap).symm] = es[i].swap := by
    simp
  rw [h]
  constructor
  · rintro (h | h)
    · exact Or.inr (by rw [← Prod.swap_swap es[i], h]; rfl)
    · exact Or.inl (by rw [← Prod.swap_swap es[i], h]; rfl)
  · rintro (h | h)
    · exact Or.inr (by rw [h]; rfl)
    · exact Or.inl (by rw [h]; rfl)

/-- Every multigraph with vertices `Fin n` and edges `Fin m` has a code: nothing but the names
of the vertices and edges is lost. -/
theorem exists_toGraph_isLink_iff {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (hV : G.vertexSet = Set.univ) (hE : G.edgeSet = Set.univ) :
    ∃ (es : List (Fin n × Fin n)) (h : es.length = m),
      (Code.toGraph es).vertexSet = G.vertexSet ∧
        ∀ i x y, (Code.toGraph es).IsLink i x y ↔ G.IsLink (i.cast h) x y := by
  have hex : ∀ i : Fin m, ∃ p : Fin n × Fin n, G.IsLink i p.1 p.2 := by
    intro i
    have hi : i ∈ G.edgeSet := by rw [hE]; trivial
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet hi
    exact ⟨(x, y), h⟩
  choose p hp using hex
  refine ⟨List.ofFn p, List.length_ofFn, hV.symm, fun i x y => ?_⟩
  have hget : (List.ofFn p)[i] = p (i.cast List.length_ofFn) := by
    rw [Fin.getElem_fin, List.getElem_ofFn]
    rfl
  have h1 := hp (i.cast List.length_ofFn)
  constructor
  · intro h
    have h' : s(x, y) = s((List.ofFn p)[i].1, (List.ofFn p)[i].2) := h
    rw [hget] at h'
    exact h1.isLink_iff_sym2_eq.2 h'.symm
  · intro h
    have h' := (h1.isLink_iff_sym2_eq.1 h).symm
    rw [← hget] at h'
    exact h'

/-! ### What the list and the graph determine of each other -/

/-- An edge is a loop exactly when the two entries of its pair are equal. -/
theorem exists_isLoopAt_toGraph_iff {n : ℕ} (es : List (Fin n × Fin n)) (i : Fin es.length) :
    (∃ x, (Code.toGraph es).IsLoopAt i x) ↔ es[i].1 = es[i].2 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases (isLink_toGraph_iff es i x x).1 hx with h | h <;> rw [h]
  · intro h
    exact ⟨es[i].1, (isLink_toGraph_iff es i _ _).2 (Or.inl (Prod.ext rfl h.symm))⟩

/-- The graph has no loop exactly when no pair of the list has equal entries. -/
theorem loopless_toGraph_iff {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).Loopless ↔ ∀ e ∈ es, e.1 ≠ e.2 := by
  constructor
  · intro h e he heq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨x, hx⟩ := (exists_isLoopAt_toGraph_iff es ⟨i, hi⟩).2 heq
    exact h.not_isLoopAt _ x hx
  · exact fun h => ⟨fun i x hx =>
      h es[i] (List.getElem_mem i.2) ((exists_isLoopAt_toGraph_iff es i).1 ⟨x, hx⟩)⟩

/-- The graph is simple exactly when no pair has equal entries and no unordered pair occurs at
two positions. -/
theorem simple_toGraph_iff {n : ℕ} (es : List (Fin n × Fin n)) :
    (Code.toGraph es).Simple ↔ (∀ e ∈ es, e.1 ≠ e.2) ∧
      ∀ i j : Fin es.length, s(es[i].1, es[i].2) = s(es[j].1, es[j].2) → i = j := by
  constructor
  · intro h
    refine ⟨(loopless_toGraph_iff es).1 h.toLoopless, fun i j hij => ?_⟩
    exact h.eq_of_isLink (isLink_toGraph_getElem es i) hij
  · rintro ⟨h1, h2⟩
    exact { toLoopless := (loopless_toGraph_iff es).2 h1
            eq_of_isLink := fun i j x y hi hj => h2 i j ((Eq.symm hi).trans hj) }

/-- Two lists of the same length give the same graph exactly when at each position they have
the same pair up to the order of its entries: only that order is forgotten. -/
theorem isLink_toGraph_ofFn_congr_iff {n m : ℕ} (p q : Fin m → Fin n × Fin n) :
    (∀ (i : Fin m) (x y : Fin n),
      (Code.toGraph (List.ofFn p)).IsLink (i.cast List.length_ofFn.symm) x y ↔
        (Code.toGraph (List.ofFn q)).IsLink (i.cast List.length_ofFn.symm) x y) ↔
      ∀ i, s((p i).1, (p i).2) = s((q i).1, (q i).2) := by
  have key : ∀ (f : Fin m → Fin n × Fin n) (i : Fin m) (x y : Fin n),
      (Code.toGraph (List.ofFn f)).IsLink (i.cast List.length_ofFn.symm) x y ↔
        s(x, y) = s((f i).1, (f i).2) := by
    intro f i x y
    change s(x, y) = s((List.ofFn f)[i.cast _].1, (List.ofFn f)[i.cast _].2) ↔ _
    simp
  simp only [key]
  exact ⟨fun h i => (h i _ _).1 rfl, fun h i x y => by rw [h i]⟩

/-- Every multigraph with `n` vertices and `m` edges, on whatever types these live, is the graph
of a list of `m` pairs of elements of `Fin n`, up to the names of vertices and edges. -/
theorem exists_equiv_toGraph {α β : Type*} (G : Graph α β) [Finite G.vertexSet]
    [Finite G.edgeSet] :
    ∃ (n : ℕ) (es : List (Fin n × Fin n)) (v : G.vertexSet ≃ Fin n)
      (f : G.edgeSet ≃ Fin es.length),
      ∀ (e : G.edgeSet) (x y : G.vertexSet),
        G.IsLink e x y ↔ (Code.toGraph es).IsLink (f e) (v x) (v y) := by
  obtain ⟨n, ⟨v⟩⟩ := Finite.exists_equiv_fin G.vertexSet
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin G.edgeSet
  have hex : ∀ i : Fin m, ∃ p : Fin n × Fin n,
      G.IsLink (f.symm i : β) (v.symm p.1 : α) (v.symm p.2 : α) := by
    intro i
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet (f.symm i).2
    exact ⟨(v ⟨x, h.left_mem⟩, v ⟨y, h.right_mem⟩), by simpa using h⟩
  choose p hp using hex
  refine ⟨n, List.ofFn p, v, f.trans (finCongr List.length_ofFn.symm), fun e x y => ?_⟩
  have h := hp (f e)
  rw [Equiv.symm_apply_apply] at h
  have hget : (List.ofFn p)[(f.trans (finCongr List.length_ofFn.symm)) e] = p (f e) := by simp
  change _ ↔ s(v x, v y) = s(_, _)
  rw [hget, h.isLink_iff_sym2_eq, Sym2.eq_iff, Sym2.eq_iff, Subtype.coe_inj, Subtype.coe_inj,
    Subtype.coe_inj, Subtype.coe_inj, Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq,
    Equiv.symm_apply_eq]
  aesop

/-! ### The multigraph that a code stands for -/

/-- The edge at position `i` joins `x` and `y` in the graph of the list of smaller and larger
ends exactly when the `i`-th unordered pair is `{x, y}`. -/
theorem isLink_toGraph_map_inf_sup {n : ℕ} (es : List (Sym2 (Fin n)))
    (i : Fin es.length) (x y : Fin n) :
    (Code.toGraph (es.map fun e => (e.inf, e.sup))).IsLink (i.cast (List.length_map _).symm) x y ↔
      es[i] = s(x, y) := by
  have hmk : ∀ e : Sym2 (Fin n), s(e.inf, e.sup) = e := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rcases le_total a b with h | h
      · simp [h]
      · simp [h, Sym2.eq_swap]
  change s(x, y) = s((es.map fun e => (e.inf, e.sup))[i.cast _].1,
    (es.map fun e => (e.inf, e.sup))[i.cast _].2) ↔ _
  simp [hmk, eq_comm]

/-- The code of a multigraph starts with the numerals of the numbers of its vertices and of its
edges, so both can be read off it. -/
theorem readNumerals_two_edgeListCode_toGraph {n : ℕ} (es : List (Sym2 (Fin n))) :
    (readNumerals 2 (edgeListCode ⟨n, es⟩)).map Prod.fst =
      some [(Code.toGraph (es.map fun e => (e.inf, e.sup))).vertexSet.ncard,
        (Code.toGraph (es.map fun e => (e.inf, e.sup))).edgeSet.ncard] := by
  rw [(readNumerals_edgeListCode n es).1, ncard_vertexSet_toGraph, ncard_edgeSet_toGraph,
    List.length_map]
  rfl

/-- Two multigraphs with the same code are the same graph: the word determines the vertices, the
edges and which vertices each edge joins. -/
theorem heq_toGraph_of_edgeListCode_eq {G G' : Σ n : ℕ, List (Sym2 (Fin n))}
    (h : edgeListCode G = edgeListCode G') :
    HEq (Code.toGraph (G.2.map fun e => (e.inf, e.sup)))
      (Code.toGraph (G'.2.map fun e => (e.inf, e.sup))) := by
  obtain rfl := edgeListCode_injective h
  rfl

/-- The code is no longer than a polynomial in the numbers of vertices and edges of the graph. -/
theorem length_edgeListCode_le_ncard {n : ℕ} (es : List (Sym2 (Fin n))) :
    (edgeListCode ⟨n, es⟩).length ≤
      4 * ((Code.toGraph (es.map fun e => (e.inf, e.sup))).vertexSet.ncard +
        (Code.toGraph (es.map fun e => (e.inf, e.sup))).edgeSet.ncard + 2) ^ 2 := by
  rw [ncard_vertexSet_toGraph, ncard_edgeSet_toGraph, List.length_map]
  exact length_edgeListCode_le ⟨n, es⟩

end Graph
