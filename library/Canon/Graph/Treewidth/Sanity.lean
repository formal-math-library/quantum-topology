import Canon.Graph.Treewidth
import Canon.Lemmas.Graph.Treewidth
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for the treewidth of a multigraph

* Values of `Graph.treewidth`: the graph without vertices (`-1`), vertices without edges (`0`),
  one vertex with loops (`0`), two vertices with parallel edges (`1`), the complete graph on `n`
  vertices (`n - 1`), stars (`1`).
* Every tree decomposition of the triangle has a bag with all three vertices: two-element bags
  along a path cover the vertices and the edges but break the subtree condition.
* The separation property of a rooted tree decomposition: no edge joins a vertex that was
  forgotten below a node to a vertex that does not occur at or below it.
* Tree decompositions: they exist exactly for graphs with finitely many vertices, have a node,
  and their width is one less than the size of a largest bag; the decomposition into one bag and
  the decomposition of a star along itself.
* The numbering of the nodes is no restriction, the minimum is attained, the treewidth is at
  least `-1` and at most the number of vertices minus one.
* Loops and parallel edges do not matter, and the treewidth is monotone under subgraphs.
* The default value `0` for graphs with infinitely many vertices.
-/

namespace Graph

namespace TreewidthSanity

open scoped Graph

variable {α β γ : Type*}

/-! ### Values -/

/-- The graph without vertices has `Graph.treewidth` equal to `-1`. -/
theorem treewidth_bot : (⊥ : Graph α β).treewidth = -1 :=
  treewidth_eq_neg_one (by simp)

/-- The graph on the natural numbers without vertices has `Graph.treewidth` equal to `-1`. -/
theorem treewidth_bot_nat : (⊥ : Graph ℕ ℕ).treewidth = -1 := treewidth_bot

/-- Finitely many vertices without edges, at least one: `Graph.treewidth` is `0`. -/
theorem treewidth_noEdge {s : Set α} (hs : s.Finite) (hne : s.Nonempty) :
    (Graph.noEdge s β).treewidth = 0 :=
  le_antisymm
    (treewidth_le_zero_of_adj_imp_eq (by simpa using hs) fun x y h => by simp [Graph.Adj] at h)
    (zero_le_treewidth (by simpa using hs) (by simpa using hne))

/-- One vertex with any set of loops: `Graph.treewidth` is `0`, so loops do not count. -/
theorem treewidth_bouquet (v : α) (F : Set β) : (Graph.bouquet v F).treewidth = 0 := by
  have h := treewidth_eq_of_pairwise_adj (G := Graph.bouquet v F) {v} (by simp) (by simp)
  simpa using h

/-- Two vertices joined by at least one edge: `Graph.treewidth` is `1`, however many parallel
edges there are. -/
theorem treewidth_banana [DecidableEq α] {u v : α} (huv : u ≠ v) {F : Set β} (hF : F.Nonempty) :
    (Graph.banana u v F).treewidth = 1 := by
  have h := treewidth_eq_of_pairwise_adj (G := Graph.banana u v F) {u, v} (by simp) (by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [Graph.banana_adj]
    refine ⟨hF, ?_⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy)
  rw [h, Finset.card_pair huv]
  rfl

/-- The complete graph on `n` vertices has `Graph.treewidth` equal to `n - 1`. -/
theorem treewidth_complete (n : ℕ) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).treewidth = (n : ℤ) - 1 := by
  have h := treewidth_eq_of_pairwise_adj (G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)))
    Finset.univ (by simp) (by
      intro x _ y _ hxy
      simpa using hxy)
  simpa using h

/-- One vertex: `Graph.treewidth` is `0`. -/
theorem treewidth_complete_one :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).treewidth = 0 := by
  simpa using treewidth_complete 1

/-- One edge: `Graph.treewidth` is `1`. -/
theorem treewidth_complete_two :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).treewidth = 1 := by
  simpa using treewidth_complete 2

/-- The triangle: `Graph.treewidth` is `2`. -/
theorem treewidth_complete_three :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).treewidth = 2 := by
  simpa using treewidth_complete 3

/-- The tree decomposition of a star along the star itself: the bag of a vertex consists of the
vertex and the centre. -/
noncomputable def starDecomposition {V : Type*} [DecidableEq V] (r : V) :
    (Graph.ofSimpleGraph (SimpleGraph.starGraph r)).TreeDecomposition V where
  tree := SimpleGraph.starGraph r
  isTree := SimpleGraph.isTree_starGraph r
  bag i := {r, i}
  bag_subset i := by simp
  exists_mem_bag v _ := ⟨v, by simp⟩
  exists_bag_of_isLink := by
    intro e x y h
    have hadj : (SimpleGraph.starGraph r).Adj x y := by
      rw [← Graph.ofSimpleGraph_adj_iff]
      exact ⟨e, h⟩
    rw [SimpleGraph.starGraph_adj] at hadj
    rcases hadj.2 with rfl | rfl
    · exact ⟨y, by simp⟩
    · exact ⟨x, by simp⟩
  preconnected v := by
    refine SimpleGraph.preconnected_induce_starGraph ?_
    by_cases hv : v = r
    · exact Or.inl (by simp [hv])
    · refine Or.inr ?_
      intro i hi j hj
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hi hj
      exact (hi.resolve_left hv).symm.trans (hj.resolve_left hv)

/-- A star with at least one edge has `Graph.treewidth` equal to `1`, whatever the number of its
vertices: the treewidth is not the number of vertices minus one. -/
theorem treewidth_star {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (r : V) :
    (Graph.ofSimpleGraph (SimpleGraph.starGraph r)).treewidth = 1 := by
  apply le_antisymm
  · refine (treewidth_le_width (starDecomposition r)).trans ?_
    refine TreeDecomposition.width_le_of_card_bag_le _ fun i => ?_
    have h : ({r, i} : Finset V).card ≤ 2 := Finset.card_le_two
    have h' : (((starDecomposition r).bag i).card : ℤ) ≤ 2 := by exact_mod_cast h
    simpa using h'
  · obtain ⟨v, hv⟩ := exists_ne r
    have h := card_sub_one_le_treewidth (G := Graph.ofSimpleGraph (SimpleGraph.starGraph r))
      (by simp) {r, v} (by simp) (by
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rw [Graph.ofSimpleGraph_adj_iff, SimpleGraph.starGraph_adj]
        refine ⟨hxy, ?_⟩
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · rcases hy with rfl | rfl
          · exact Or.inr rfl
          · exact absurd rfl hxy)
    rw [Finset.card_pair hv.symm] at h
    simpa using h

/-- The path with three vertices, a star with centre `1`: `Graph.treewidth` is `1`, not `2`. -/
theorem treewidth_star_three :
    (Graph.ofSimpleGraph (SimpleGraph.starGraph (1 : Fin 3))).treewidth = 1 :=
  treewidth_star 1

/-! ### The subtree condition -/

/-- Every tree decomposition of the triangle has a bag with all three vertices.  The bags
`{0, 1}`, `{1, 2}`, `{0, 2}` along a path cover the vertices and the edges, so it is the subtree
condition that excludes them. -/
theorem exists_bag_eq_univ_of_triangle (n : ℕ)
    (T : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).TreeDecomposition (Fin n)) :
    ∃ i, T.bag i = Finset.univ := by
  obtain ⟨i, hi⟩ := T.exists_subset_bag_of_pairwise_adj Finset.univ (by simp) (by
    intro x _ y _ hxy
    simpa using hxy)
  exact ⟨i, Finset.univ_subset_iff.1 hi⟩

/-- The bags `{0, 1}`, `{1, 2}`, `{2, 0}` are not the bags of a `Graph.TreeDecomposition` of the
triangle, along whatever tree on three nodes. -/
theorem not_exists_treeDecomposition_triangle_bag_eq :
    ¬ ∃ T : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).TreeDecomposition (Fin 3),
      ∀ i, T.bag i = {i, i + 1} := by
  rintro ⟨T, hT⟩
  obtain ⟨i, hi⟩ := exists_bag_eq_univ_of_triangle 3 T
  rw [hT i] at hi
  revert i
  decide

/-- Vertices that are adjacent two by two lie in one bag of every tree decomposition. -/
theorem exists_subset_bag_of_clique {ι : Type*} [Finite ι] {G : Graph α β}
    (T : G.TreeDecomposition ι) (K : Finset α) (hKV : (K : Set α) ⊆ V(G))
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : ∃ i, K ⊆ T.bag i :=
  T.exists_subset_bag_of_pairwise_adj K hKV hK

/-! ### Tree decompositions -/

/-- The separation property of a rooted `Graph.TreeDecomposition` with root `r`: a node lies
below `b` when every walk from it to the root passes through `b`; a vertex outside the bag of `b`
that lies in a bag below `b` has no edge to a vertex that lies in no bag below `b`. -/
theorem not_isLink_of_forgotten_of_unvisited {ι : Type*} {G : Graph α β}
    (T : G.TreeDecomposition ι) (r b : ι) {e : β} {x y : α} {j : ι} (hj : x ∈ T.bag j)
    (hjb : ∀ p : T.tree.Walk j r, b ∈ p.support) (hx : x ∉ T.bag b)
    (hy : ∀ k, (∀ p : T.tree.Walk k r, b ∈ p.support) → y ∉ T.bag k) : ¬G.IsLink e x y :=
  T.not_isLink_of_forall_notMem_bag r b hj hjb hx hy

/-- In a `Graph.TreeDecomposition`, a node whose bag contains neither end of an edge does not
separate the bags of the two ends: a walk of the tree joins them and avoids the node. -/
theorem exists_walk_avoiding_of_isLink {ι : Type*} {G : Graph α β} (T : G.TreeDecomposition ι)
    {e : β} {x y : α} (h : G.IsLink e x y) {b j k : ι} (hx : x ∉ T.bag b) (hy : y ∉ T.bag b)
    (hj : x ∈ T.bag j) (hk : y ∈ T.bag k) : ∃ p : T.tree.Walk j k, b ∉ p.support :=
  T.exists_walk_notMem_support_of_isLink h hx hy hj hk

/-- A graph has a `Graph.TreeDecomposition` with finitely many nodes exactly when it has finitely
many vertices. -/
theorem exists_treeDecomposition_iff {G : Graph α β} :
    (∃ n : ℕ, Nonempty (G.TreeDecomposition (Fin n))) ↔ V(G).Finite := by
  constructor
  · rintro ⟨n, ⟨T⟩⟩
    have hfin : (⋃ i, (T.bag i : Set α)).Finite :=
      Set.finite_iUnion fun i => (T.bag i).finite_toSet
    refine hfin.subset fun v hv => ?_
    obtain ⟨i, hi⟩ := T.exists_mem_bag v hv
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  · exact fun hV => ⟨1, ⟨TreeDecomposition.single hV⟩⟩

/-- A `Graph.TreeDecomposition` has at least one node, also for the graph without vertices. -/
theorem nonempty_of_treeDecomposition {ι : Type*} {G : Graph α β} (T : G.TreeDecomposition ι) :
    Nonempty ι :=
  T.isTree.1.nonempty

/-- One bag with all the vertices is a `Graph.TreeDecomposition`, of width the number of vertices
minus one. -/
theorem exists_treeDecomposition_width_eq {G : Graph α β} (hV : V(G).Finite) :
    ∃ T : G.TreeDecomposition (Fin 1), T.width = (V(G).ncard : ℤ) - 1 :=
  ⟨TreeDecomposition.single hV, TreeDecomposition.width_single hV⟩

/-- The `Graph.TreeDecomposition` of a star along itself, with the bags `{r, v}`, has width `1`
as soon as the star has an edge. -/
theorem width_starDecomposition {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] (r : V) :
    (starDecomposition r).width = 1 := by
  apply le_antisymm
  · refine TreeDecomposition.width_le_of_card_bag_le _ fun i => ?_
    have h : ({r, i} : Finset V).card ≤ 2 := Finset.card_le_two
    have h' : (((starDecomposition r).bag i).card : ℤ) ≤ 2 := by exact_mod_cast h
    simpa using h'
  · obtain ⟨v, hv⟩ := exists_ne r
    have h := (starDecomposition r).card_bag_le v
    have hc : ((starDecomposition r).bag v).card = 2 := Finset.card_pair hv.symm
    rw [hc] at h
    omega

/-- Every bag of a `Graph.TreeDecomposition` has at most the width plus one vertices, some bag has
exactly that many, and the width is at least `-1`. -/
theorem card_bag_le_width_add_one {ι : Type*} [Fintype ι] {G : Graph α β}
    (T : G.TreeDecomposition ι) :
    (∀ i, ((T.bag i).card : ℤ) ≤ T.width + 1) ∧ (∃ i, ((T.bag i).card : ℤ) = T.width + 1) ∧
      -1 ≤ T.width :=
  ⟨T.card_bag_le, T.exists_card_bag_eq, T.neg_one_le_width⟩

/-- The width of a `Graph.TreeDecomposition` does not depend on the names of the nodes. -/
theorem width_reindex_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {G : Graph α β}
    (T : G.TreeDecomposition ι) (e : ι ≃ κ) : (T.reindex e).width = T.width :=
  T.width_reindex e

/-! ### The minimum -/

/-- `Graph.treewidth` is at most the width of every tree decomposition with finitely many nodes,
whatever the type of the nodes. -/
theorem treewidth_le_width_of_fintype {ι : Type*} [Fintype ι] {G : Graph α β}
    (T : G.TreeDecomposition ι) : G.treewidth ≤ T.width :=
  treewidth_le_width T

/-- For a graph with finitely many vertices `Graph.treewidth` is the width of some tree
decomposition, and no tree decomposition has a smaller width. -/
theorem exists_width_eq_treewidth_and_le {G : Graph α β} (hV : V(G).Finite) :
    (∃ (n : ℕ) (T : G.TreeDecomposition (Fin n)), T.width = G.treewidth) ∧
      ∀ (ι : Type) [Fintype ι] (T : G.TreeDecomposition ι), G.treewidth ≤ T.width :=
  ⟨exists_width_eq_treewidth hV, fun _ _ T => treewidth_le_width T⟩

/-- The bounds `-1 ≤ Graph.treewidth G ≤ n - 1` for a graph with `n` vertices. -/
theorem neg_one_le_treewidth_and_le {G : Graph α β} (hV : V(G).Finite) :
    -1 ≤ G.treewidth ∧ G.treewidth ≤ (V(G).ncard : ℤ) - 1 :=
  ⟨neg_one_le_treewidth G, treewidth_le_ncard_sub_one hV⟩

/-- A clique with `k` vertices forces `Graph.treewidth` at least `k - 1`. -/
theorem card_sub_one_le_treewidth_of_clique {G : Graph α β} (hV : V(G).Finite) (K : Finset α)
    (hKV : (K : Set α) ⊆ V(G)) (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) :
    (K.card : ℤ) - 1 ≤ G.treewidth :=
  card_sub_one_le_treewidth hV K hKV hK

/-! ### Multigraphs and subgraphs -/

/-- `Graph.treewidth` is monotone under subgraphs. -/
theorem treewidth_mono {G H : Graph α β} (hG : V(G).Finite) (h : H ≤ G) :
    H.treewidth ≤ G.treewidth :=
  treewidth_le_of_adj hG h.vertexSet_mono fun _ _ _ hxy => hxy.mono h

/-- `Graph.treewidth` depends only on the vertices and on which distinct vertices are adjacent:
loops and the number of parallel edges do not matter. -/
theorem treewidth_eq_of_adj_iff {G : Graph α β} {H : Graph α γ} (hG : V(G).Finite)
    (hV : V(H) = V(G)) (hadj : ∀ x y, x ≠ y → (H.Adj x y ↔ G.Adj x y)) :
    H.treewidth = G.treewidth :=
  treewidth_congr hG hV hadj

/-! ### The default value -/

/-- A graph with infinitely many vertices gets the default `Graph.treewidth` equal to `0`. -/
theorem treewidth_noEdge_univ_nat : (Graph.noEdge (Set.univ : Set ℕ) ℕ).treewidth = 0 :=
  treewidth_of_infinite (by simpa using Set.infinite_univ)

end TreewidthSanity

end Graph
