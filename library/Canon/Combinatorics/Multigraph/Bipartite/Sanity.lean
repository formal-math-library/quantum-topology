import Canon.Combinatorics.Multigraph.Bipartite
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Canon.Combinatorics.Multigraph.TuttePolynomial

namespace BipartiteChecks

open Graph

/-- A graph with a single vertex `x` and no edges is bipartite, with `V₀ = {x}` and `V₁ = ∅`.
See more: Kowalski, An introduction to expander graphs, Example 2.1.24 (1), pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartition_noEdge_singleton :
    (Graph.noEdge ({0} : Set ℕ) ℕ).IsBipartition {0} ∅ := by
  refine ⟨by simp, by simp, fun e he => ?_⟩
  simp at he

/-- The two parts must cover the vertex set: the empty pair is no bipartition of a vertex.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem not_isBipartition_noEdge_singleton_empty :
    ¬ (Graph.noEdge ({0} : Set ℕ) ℕ).IsBipartition ∅ ∅ := by
  rintro ⟨hcov, -, -⟩
  have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) ∪ ∅ := by
    rw [hcov]
    simp
  simp at h0

/-- As soon as a bipartite graph contains an edge, both parts of a bipartition are non-empty.
See more: Kowalski, An introduction to expander graphs, Example 2.1.24 (1), pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem IsBipartition.nonempty_of_mem_edgeSet {α β : Type*} {G : Graph α β} {V₀ V₁ : Set α}
    {e : β} (h : G.IsBipartition V₀ V₁) (he : e ∈ E(G)) : V₀.Nonempty ∧ V₁.Nonempty := by
  obtain ⟨⟨x, hx, -⟩, ⟨y, hy, -⟩⟩ := h.2.2 e he
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

/-- Bipartiteness criterion: `G` is bipartite if and only if some colouring of the vertices by
two colours gives the two ends of every edge different colours (the vertex map of a graph map to
the path `P₁` of length one; its edge map is forced).
See more: Kowalski, An introduction to expander graphs, Proposition 2.1.25, pdf p. 24 (p. 20).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartite_iff_exists_colouring {α β : Type*} (G : Graph α β) :
    G.IsBipartite ↔ ∃ f : α → Bool, ∀ ⦃e x y⦄, G.IsLink e x y → f x ≠ f y := by
  classical
  constructor
  · rintro ⟨V₀, V₁, -, hdisj, hedge⟩
    refine ⟨fun x => decide (x ∈ V₁), fun e x y hxy => ?_⟩
    obtain ⟨⟨a, ha0, hae⟩, ⟨b, hb1, hbe⟩⟩ := hedge e hxy.edge_mem
    have ha1 : a ∉ V₁ := Set.disjoint_left.mp hdisj ha0
    have hab : a ≠ b := fun h => ha1 (h ▸ hb1)
    rcases hae.eq_or_eq_of_isLink hxy with hax | hay <;>
      rcases hbe.eq_or_eq_of_isLink hxy with hbx | hby
    · exact absurd (hax.trans hbx.symm) hab
    · subst hax hby
      simp [ha1, hb1]
    · subst hay hbx
      simp [ha1, hb1]
    · exact absurd (hay.trans hby.symm) hab
  · rintro ⟨f, hf⟩
    refine ⟨{x | x ∈ V(G) ∧ f x = false}, {x | x ∈ V(G) ∧ f x = true}, ?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
      · intro hx
        cases h : f x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    · rw [Set.disjoint_left]
      rintro x ⟨-, h0⟩ ⟨-, h1⟩
      rw [h0] at h1
      exact Bool.false_ne_true h1
    · intro e he
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      have hne := hf hxy
      cases hx : f x
      · have hy : f y = true := by
          rw [hx] at hne
          cases h : f y
          · exact absurd h.symm hne
          · rfl
        exact ⟨⟨x, ⟨hxy.left_mem, hx⟩, hxy.inc_left⟩, ⟨y, ⟨hxy.right_mem, hy⟩, hxy.inc_right⟩⟩
      · have hy : f y = false := by
          rw [hx] at hne
          cases h : f y
          · rfl
          · exact absurd h.symm hne
        exact ⟨⟨y, ⟨hxy.right_mem, hy⟩, hxy.inc_right⟩, ⟨x, ⟨hxy.left_mem, hx⟩, hxy.inc_left⟩⟩

/-- Bipartiteness criterion in the source's own form: `G` is bipartite if and only if there is a
graph map `(f, f∗)` from `G` to the path `P₁` of length one (here the vertices `false`, `true`
joined by a single edge), that is, a vertex map `f` and an edge map `f∗` such that the set of
extremities of `f∗ e` is the image under `f` of the set of extremities of `e`, for every edge `e`.
See more: Kowalski, An introduction to expander graphs, Proposition 2.1.25, pdf p. 24 (p. 20).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartite_iff_exists_graphMap_pathOne {α β : Type*} (G : Graph α β) :
    G.IsBipartite ↔ ∃ (f : α → Bool) (g : β → Unit), ∀ e ∈ E(G),
      {z | (Graph.banana false true (Set.univ : Set Unit)).Inc (g e) z} =
        f '' {x | G.Inc e x} := by
  have hP : ∀ u : Unit,
      {z | (Graph.banana false true (Set.univ : Set Unit)).Inc u z} = Set.univ := by
    intro u
    ext z
    rw [Set.mem_ofPred_eq, Graph.banana_inc]
    cases z <;> simp
  rw [isBipartite_iff_exists_colouring]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun _ => (), fun e he => ?_⟩
    rw [hP, eq_comm, Set.eq_univ_iff_forall]
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    have hne := hf hxy
    intro b
    by_cases hb : f x = b
    · exact ⟨x, hxy.inc_left, hb⟩
    · refine ⟨y, hxy.inc_right, ?_⟩
      cases b <;> cases hfx : f x <;> cases hfy : f y <;> simp_all
  · rintro ⟨f, g, hfg⟩
    refine ⟨f, fun e x y hxy heq => ?_⟩
    have h := hfg e hxy.edge_mem
    rw [hP] at h
    have hsub : f '' {z | G.Inc e z} ⊆ {f x} := by
      rintro _ ⟨z, hz, rfl⟩
      rcases hz.eq_or_eq_of_isLink hxy with hzx | hzy
      · rw [hzx]
        exact Set.mem_singleton _
      · rw [hzy, heq]
        exact Set.mem_singleton _
    have h1 : (!f x) ∈ f '' {z | G.Inc e z} := by
      rw [← h]
      exact Set.mem_univ _
    have h2 := hsub h1
    rw [Set.mem_singleton_iff] at h2
    revert h2
    cases f x <;> simp

/-- Two vertices joined by two parallel edges form a bipartite graph, with parts `{0}`, `{1}`.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartition_banana_two_edges :
    (Graph.banana (0 : ℕ) 1 (Set.univ : Set (Fin 2))).IsBipartition {0} {1} := by
  refine ⟨by ext; simp [or_comm], by simp, fun e _ => ⟨⟨0, rfl, ?_⟩, ⟨1, rfl, ?_⟩⟩⟩ <;> simp

/-- A vertex with a loop is not bipartite: the loop has a single extremity, which cannot lie in
both of two disjoint parts.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem not_isBipartite_bouquet_one_loop :
    ¬ (Graph.bouquet (0 : ℕ) (Set.univ : Set (Fin 1))).IsBipartite := by
  rw [isBipartite_iff_exists_colouring]
  rintro ⟨f, hf⟩
  exact hf (e := 0) (x := 0) (y := 0) (by simp) rfl

/-- The triangle (the complete graph on three vertices) is not bipartite.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem not_isBipartite_triangle :
    ¬ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).IsBipartite := by
  rw [isBipartite_iff_exists_colouring]
  rintro ⟨f, hf⟩
  have h01 : f 0 ≠ f 1 := hf (e := s(0, 1)) ⟨rfl, by simp⟩
  have h12 : f 1 ≠ f 2 := hf (e := s(1, 2)) ⟨rfl, by simp⟩
  have h02 : f 0 ≠ f 2 := hf (e := s(0, 2)) ⟨rfl, by simp⟩
  have key : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False := by decide
  exact key _ _ _ h01 h12 h02

/-- The complete bipartite graph `K₂,₃` is bipartite.
See more: Kowalski, An introduction to expander graphs, Example 2.1.24 (2), pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartite_completeBipartite_two_three :
    (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 2) (Fin 3))).IsBipartite := by
  rw [isBipartite_iff_exists_colouring]
  refine ⟨Sum.isLeft, fun e x y hxy => ?_⟩
  obtain ⟨rfl, hmem⟩ := hxy
  rw [SimpleGraph.mem_edgeSet] at hmem
  rcases x with x | x <;> rcases y with y | y <;> simp_all

/-- On simple graphs the notion agrees with Mathlib's bipartiteness of a `SimpleGraph` (a proper
colouring by two colours): the graph built from a simple graph `G` is bipartite exactly when `G`
is two-colourable. The source does not speak of `SimpleGraph`: Proposition 2.1.25 names the
criterion (a map to the path `P₁`, that is a two-colouring) on which the comparison rests.
See more: Kowalski, An introduction to expander graphs, Proposition 2.1.25, pdf p. 24 (p. 20).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartite_ofSimpleGraph_iff {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).IsBipartite ↔ G.IsBipartite := by
  rw [isBipartite_iff_exists_colouring]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if f v then (1 : Fin 2) else 0) ?_⟩
    intro x y hxy
    have hne : f x ≠ f y := hf (e := s(x, y)) ⟨rfl, hxy⟩
    have key : ∀ a b : Bool, a ≠ b →
        (if a then (1 : Fin 2) else 0) ≠ (if b then (1 : Fin 2) else 0) := by decide
    exact key _ _ hne
  · rintro ⟨c⟩
    refine ⟨fun v => decide (c v = 0), fun e x y hxy => ?_⟩
    obtain ⟨rfl, hmem⟩ := hxy
    have hne : c x ≠ c y := c.valid hmem
    have key : ∀ a b : Fin 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
    exact key _ _ hne

/-- A vertex of `G` outside the first part of a bipartition lies in the second, and conversely.
See more: Kowalski, An introduction to expander graphs, Definition 2.1.23, pdf p. 23 (p. 19).
Catalogue: qt-def-bipartite-graph. -/
theorem IsBipartition.mem_right_iff {α β : Type*} {G : Graph α β} {V₀ V₁ : Set α}
    (h : G.IsBipartition V₀ V₁) {z : α} (hz : z ∈ V(G)) : z ∈ V₁ ↔ z ∉ V₀ := by
  constructor
  · intro h1 h0
    exact Set.disjoint_left.mp h.2.1 h0 h1
  · intro h0
    rw [← h.1] at hz
    exact hz.resolve_left h0

/-- The two ends of an edge lie in different parts of a bipartition: one end is in the first part
exactly when the other is in the second.
See more: Kowalski, An introduction to expander graphs, Proposition 2.1.25 (its proof),
pdf p. 24 (p. 20).
Catalogue: qt-def-bipartite-graph. -/
theorem IsBipartition.mem_left_iff_of_isLink {α β : Type*} {G : Graph α β} {V₀ V₁ : Set α}
    (h : G.IsBipartition V₀ V₁) {e : β} {x y : α} (hxy : G.IsLink e x y) :
    x ∈ V₀ ↔ y ∈ V₁ := by
  obtain ⟨⟨a, ha0, hae⟩, ⟨b, hb1, hbe⟩⟩ := h.2.2 e hxy.edge_mem
  constructor
  · intro hx0
    have hx1 : x ∉ V₁ := Set.disjoint_left.mp h.2.1 hx0
    rcases hbe.eq_or_eq_of_isLink hxy with hbx | hby
    · exact absurd (hbx ▸ hb1) hx1
    · exact hby ▸ hb1
  · intro hy1
    have hy0 : y ∉ V₀ := fun hy0 => Set.disjoint_left.mp h.2.1 hy0 hy1
    rcases hae.eq_or_eq_of_isLink hxy with hax | hay
    · exact hax ▸ ha0
    · exact absurd (hay ▸ ha0) hy0

/-- The bipartition of a connected bipartite graph is unique up to the order of its parts: if
`(V₀, V₁)` and `(W₀, W₁)` both exhibit the bipartiteness of a connected `G`, then
`(W₀, W₁) = (V₀, V₁)` or `(W₀, W₁) = (V₁, V₀)`.
See more: Kowalski, An introduction to expander graphs, Exercise 2.2.11 (2), pdf p. 28 (p. 24).
Catalogue: qt-def-bipartite-graph. -/
theorem IsBipartition.eq_or_eq_swap_of_connected {α β : Type*} {G : Graph α β}
    {V₀ V₁ W₀ W₁ : Set α} (hG : G.Connected) (hV : G.IsBipartition V₀ V₁)
    (hW : G.IsBipartition W₀ W₁) : (W₀ = V₀ ∧ W₁ = V₁) ∨ (W₀ = V₁ ∧ W₁ = V₀) := by
  have step : ∀ ⦃e : β⦄ ⦃x y : α⦄, G.IsLink e x y →
      ((x ∈ V₀ ↔ x ∈ W₀) ↔ (y ∈ V₀ ↔ y ∈ W₀)) := by
    intro e x y hxy
    rw [IsBipartition.mem_left_iff_of_isLink hV hxy, IsBipartition.mem_left_iff_of_isLink hW hxy,
      IsBipartition.mem_right_iff hV hxy.right_mem, IsBipartition.mem_right_iff hW hxy.right_mem]
    exact not_iff_not
  obtain ⟨x₀, hx₀⟩ := hG.1
  have key : ∀ z, Relation.ReflTransGen G.Adj x₀ z →
      ((x₀ ∈ V₀ ↔ x₀ ∈ W₀) ↔ (z ∈ V₀ ↔ z ∈ W₀)) := by
    intro z hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨e, he⟩ := hbc
      exact ih.trans (step he)
  have sub : ∀ {S T : Set α}, G.IsBipartition S T → S ⊆ V(G) ∧ T ⊆ V(G) := by
    intro S T h
    rw [← h.1]
    exact ⟨Set.subset_union_left, Set.subset_union_right⟩
  have ext_on : ∀ {S T : Set α}, S ⊆ V(G) → T ⊆ V(G) → (∀ z ∈ V(G), z ∈ S ↔ z ∈ T) →
      S = T := fun hS hT h =>
    Set.ext fun z => ⟨fun hz => (h z (hS hz)).mp hz, fun hz => (h z (hT hz)).mpr hz⟩
  have hall : ∀ z ∈ V(G), (x₀ ∈ V₀ ↔ x₀ ∈ W₀) ↔ (z ∈ V₀ ↔ z ∈ W₀) :=
    fun z hz => key z (hG.2 hx₀ hz).2
  by_cases hx : x₀ ∈ V₀ ↔ x₀ ∈ W₀
  · left
    have h0 : ∀ z ∈ V(G), z ∈ W₀ ↔ z ∈ V₀ := fun z hz => ((hall z hz).mp hx).symm
    refine ⟨ext_on (sub hW).1 (sub hV).1 h0, ext_on (sub hW).2 (sub hV).2 fun z hz => ?_⟩
    rw [IsBipartition.mem_right_iff hV hz, IsBipartition.mem_right_iff hW hz, h0 z hz]
  · right
    have h0 : ∀ z ∈ V(G), ¬ (z ∈ V₀ ↔ z ∈ W₀) := fun z hz h => hx ((hall z hz).mpr h)
    refine ⟨ext_on (sub hW).1 (sub hV).2 fun z hz => ?_,
      ext_on (sub hW).2 (sub hV).1 fun z hz => ?_⟩
    · rw [IsBipartition.mem_right_iff hV hz]
      have := h0 z hz
      tauto
    · rw [IsBipartition.mem_right_iff hW hz]
      have := h0 z hz
      tauto

/-- In the connected graph of two vertices `0`, `1` joined by two parallel edges, every pair of
parts that exhibits its bipartiteness is `({0}, {1})` or `({1}, {0})`.
See more: Kowalski, An introduction to expander graphs, Exercise 2.2.11 (2), pdf p. 28 (p. 24).
Catalogue: qt-def-bipartite-graph. -/
theorem isBipartition_banana_two_edges_eq {W₀ W₁ : Set ℕ}
    (hW : (Graph.banana (0 : ℕ) 1 (Set.univ : Set (Fin 2))).IsBipartition W₀ W₁) :
    (W₀ = {0} ∧ W₁ = {1}) ∨ (W₀ = {1} ∧ W₁ = {0}) := by
  refine IsBipartition.eq_or_eq_swap_of_connected ?_ isBipartition_banana_two_edges hW
  have h01 : (Graph.banana (0 : ℕ) 1 (Set.univ : Set (Fin 2))).Adj 0 1 :=
    Graph.banana_adj.mpr ⟨Set.univ_nonempty, rfl⟩
  refine ⟨⟨0, by simp⟩, fun x hx y hy => ⟨hx, ?_⟩⟩
  have hx' : x = 0 ∨ x = 1 := hx
  have hy' : y = 0 ∨ y = 1 := hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h01.symm
  · exact Relation.ReflTransGen.refl

end BipartiteChecks
