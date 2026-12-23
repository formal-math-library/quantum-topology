import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Lemmas.Graph.EdgeListTrees
import Canon.Lemmas.Graph.TutteValues

/-!
# Tests for spanning trees, activities and the spanning tree expansion of the Tutte polynomial

* Two vertices joined by a set of parallel edges (`Graph.banana`), worked out from the
  definitions: reachability, connectedness, bridges, spanning trees.
* Reachability: an equivalence relation on the vertices, the same as being joined by a walk and
  as reachability in Mathlib's simple graph; the ends of a path reach each other, the two edges
  of a disconnected graph do not.
* Components: the count agrees with `Graph.numComponentsB` and with the connected components of
  Mathlib's simple graph; values for edgeless graphs, for two disjoint edges, for two vertices
  joined by an edge; a graph is connected iff it has one component.
* The cyclomatic number is the nullity of the edge set; it is zero exactly for the acyclic graphs
  and counts the edges outside a spanning tree; values for the triangle, two loops, a path, the
  complete graph on four vertices minus an edge.
* Spanning trees: a path in the triangle; a loop, two parallel edges, the triangle, a graph
  without vertices and a subgraph on fewer vertices are not spanning trees; trees are the
  connected graphs without a cycle; a spanning tree is given by its edges, has one edge less
  than there are vertices, contains every bridge and no loop; a finite graph has a spanning tree
  iff it is connected.
* Cuts and cycles: the cut of a tree edge joins the two parts of the tree without that edge, the
  cycle of an edge outside the tree is the edge set of the one cycle it closes; both contain the
  edge that defines them.
* Activities of the spanning trees of two parallel edges, of the triangle and of the complete
  graph on four vertices minus an edge.
* The Tutte polynomial: it is the rank generating polynomial `Graph.tuttePolynomialB`, for every
  total order on the edges; its coefficients count the spanning trees by their two activities;
  values `1`, `x`, `y`, `x + y`, `x ^ 2 + x + y` and
  `x ^ 3 + 2 x ^ 2 + x + 2 x y + y + y ^ 2` for one vertex, a bridge, a loop, two parallel edges,
  the triangle, and the complete graph on four vertices minus an edge.
-/

namespace Graph.SpanningTreeSanity

variable {α β : Type*} {G : Graph α β}

/-! ### Two vertices joined by parallel edges -/

/-- The subgraph of two vertices joined by the edges of `S` spanned by a set `A` of edges. -/
theorem restrict_banana (u v : α) (S A : Set β) :
    (banana u v S).restrict A = banana u v (S ∩ A) :=
  Graph.ext rfl fun e x y => by
    simp only [restrict_isLink, banana_isLink, Set.mem_inter_iff]
    tauto

/-- Deleting a set `F` of edges from two vertices joined by the edges of `S`. -/
theorem deleteEdges_banana (u v : α) (S F : Set β) :
    (banana u v S).deleteEdges F = banana u v (S \ F) :=
  Graph.ext rfl fun e x y => by
    simp only [deleteEdges_isLink, banana_isLink, Set.mem_sdiff]
    tauto

/-- Reachability between two vertices joined by the edges of `S`: a vertex reaches itself, and
the other vertex when there is an edge. -/
theorem reachable_banana_iff {u v x y : α} {S : Set β} :
    (banana u v S).Reachable x y ↔
      (x = u ∨ x = v) ∧ (x = y ∨ (S.Nonempty ∧ (y = u ∨ y = v))) := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hbc _ =>
      obtain ⟨hS, hbc⟩ := banana_adj.1 hbc
      refine Or.inr ⟨hS, ?_⟩
      rcases Sym2.eq_iff.1 hbc with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr h
      · exact Or.inl h
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rcases h with rfl | ⟨hS, hy⟩
    · exact .refl
    · by_cases hxy : x = y
      · rw [hxy]
      · refine .single (banana_adj.2 ⟨hS, ?_⟩)
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hxy

/-- Two vertices joined by the edges of `S` form a connected graph iff they are one vertex or
there is an edge. -/
theorem connected_banana_iff {u v : α} {S : Set β} :
    (banana u v S).Connected ↔ u = v ∨ S.Nonempty := by
  constructor
  · rintro ⟨-, h⟩
    have h1 := reachable_banana_iff.1
      (h (x := u) (Set.mem_insert u {v}) (y := v) (Set.mem_insert_of_mem u rfl))
    rcases h1.2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2.1
  · intro h
    refine ⟨⟨u, Set.mem_insert u {v}⟩, fun x hx y hy => reachable_banana_iff.2 ⟨hx, ?_⟩⟩
    rcases h with rfl | hS
    · left
      have hx' : x = u := by simpa using hx
      have hy' : y = u := by simpa using hy
      rw [hx', hy']
    · exact Or.inr ⟨hS, hy⟩

/-- An edge `e` between two vertices joined by the edges of `S` is a bridge iff the two vertices
are distinct and `e` is the only edge. -/
theorem isBridge_banana_iff {u v : α} {S : Set β} {e : β} :
    (banana u v S).IsBridge e ↔ e ∈ S ∧ u ≠ v ∧ S ⊆ {e} := by
  unfold IsBridge
  simp only [deleteEdges_banana, reachable_banana_iff, banana_isLink]
  constructor
  · rintro ⟨x, y, ⟨he, hxy⟩, hn⟩
    refine ⟨he, ?_, ?_⟩
    · rintro rfl
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hn ⟨Or.inl rfl, Or.inl rfl⟩
    · intro f hf
      by_contra hfe
      refine hn ⟨?_, Or.inr ⟨⟨f, hf, hfe⟩, ?_⟩⟩
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
  · rintro ⟨he, huv, hS⟩
    refine ⟨u, v, ⟨he, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨-, h | ⟨⟨f, hf, hfe⟩, -⟩⟩
    · exact huv h
    · exact hfe (hS hf)

/-- Two vertices joined by the edges of `A` form a spanning tree of the same two vertices joined
by the edges of `S` iff `A ⊆ S` and either the vertices are one and `A` is empty, or they are
distinct and `A` is a single edge. -/
theorem isSpanningTree_banana_iff {u v : α} {S A : Set β} :
    (banana u v A).IsSpanningTree (banana u v S) ↔
      A ⊆ S ∧ (u = v ∨ A.Nonempty) ∧ ∀ e ∈ A, u ≠ v ∧ A ⊆ {e} := by
  unfold IsSpanningTree IsTree IsAcyclic
  simp only [connected_banana_iff, isBridge_banana_iff, edgeSet_banana]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by simpa using h1.le.edgeSet_mono, h2, fun e he => (h3 he).2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨IsSpanningSubgraph.banana_mono h1, h2, fun e he => ⟨he, h3 e he⟩⟩

/-! ### Reachability -/

/-- A point that is not a vertex reaches nothing. -/
theorem not_reachable_of_notMem {x y : α} (hx : x ∉ V(G)) : ¬ G.Reachable x y :=
  fun h => hx h.1

/-- Every vertex reaches itself. -/
theorem reachable_self {x : α} (hx : x ∈ V(G)) : G.Reachable x x :=
  Reachable.refl hx

/-- A point outside the vertex set does not reach itself. -/
theorem not_reachable_from_outside :
    ¬ (noEdge ({0} : Set (Fin 2)) (Fin 1)).Reachable 1 1 :=
  not_reachable_of_notMem (fun h => absurd (Set.mem_singleton_iff.1 h) (by decide))

/-- The vertex of the graph with one vertex and no edge reaches itself, by the empty chain. -/
theorem reachable_single_vertex : (noEdge ({0} : Set (Fin 1)) (Fin 1)).Reachable 0 0 :=
  reachable_self (Set.mem_singleton 0)

/-- Reachability is symmetric. -/
theorem reachable_symm {x y : α} (h : G.Reachable x y) : G.Reachable y x :=
  h.symm

/-- Reachability is transitive. -/
theorem reachable_trans {x y z : α} (h : G.Reachable x y) (h' : G.Reachable y z) :
    G.Reachable x z :=
  h.trans h'

/-- The two ends of an edge reach each other. -/
theorem reachable_of_isLink {e : β} {x y : α} (h : G.IsLink e x y) : G.Reachable x y :=
  h.reachable

/-- A vertex reaches exactly the ends of the walks that start at it. -/
theorem reachable_iff_exists_isWalk {x y : α} : G.Reachable x y ↔ ∃ w, G.IsWalk x w y := by
  constructor
  · intro h
    obtain ⟨w, hw, -⟩ := exists_path_of_reflTransGen h.2 h.right_mem
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨hw.start_mem, hw.reflTransGen⟩

/-- A vertex reaches exactly the vertices in its connected component of Mathlib's simple graph
of the multigraph. -/
theorem reachable_iff_toSimpleGraph {x y : α} :
    G.Reachable x y ↔
      ∃ (hx : x ∈ V(G)) (hy : y ∈ V(G)), G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  reachable_iff_exists_toSimpleGraph_reachable

/-- In a graph without edges a vertex reaches only itself. -/
theorem reachable_noEdge_iff {V : Set α} {x y : α} :
    (noEdge V β).Reachable x y ↔ x ∈ V ∧ x = y := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    induction h with
    | refl => rfl
    | tail _ hbc _ => exact absurd hbc (by rintro ⟨e, he⟩; exact he)
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, .refl⟩

/-- The two ends of a path with two edges reach each other, by a chain of two adjacencies. -/
theorem reachable_path_ends : (Code.toGraph (n := 3) [(0, 1), (1, 2)]).Reachable 0 2 := by
  have h1 : (Code.toGraph (n := 3) [(0, 1), (1, 2)]).IsLink ⟨0, by decide⟩ 0 1 := rfl
  have h2 : (Code.toGraph (n := 3) [(0, 1), (1, 2)]).IsLink ⟨1, by decide⟩ 1 2 := rfl
  exact h1.reachable.trans h2.reachable

/-- In the graph of two disjoint edges `01` and `23` the vertex `0` does not reach `2`. -/
theorem not_reachable_two_disjoint_edges :
    ¬ (Code.toGraph (n := 4) [(0, 1), (2, 3)]).Reachable 0 2 := by
  rintro ⟨-, h⟩
  have hstep : ∀ (e : Fin 2) (b c : Fin 4),
      s(b, c) = s(([((0 : Fin 4), (1 : Fin 4)), (2, 3)][e]).1,
        ([((0 : Fin 4), (1 : Fin 4)), (2, 3)][e]).2) → b < 2 → c < 2 := by
    decide
  have key : ∀ y : Fin 4,
      Relation.ReflTransGen (Code.toGraph (n := 4) [(0, 1), (2, 3)]).Adj 0 y → y < 2 := by
    intro y hy
    induction hy with
    | refl => decide
    | tail _ hbc ih =>
      obtain ⟨e, he⟩ := hbc
      exact hstep e _ _ he ih
  exact absurd (key 2 h) (by decide)

/-! ### Components -/

/-- The number of components agrees with the count `Graph.numComponentsB` by the classes of the
equivalence relation that the links generate. -/
theorem numComponents_eq_count_of_classes [Finite α] [Finite β] (G : Graph α β) :
    G.numComponents = G.numComponentsB :=
  numComponents_eq_numComponentsB G

/-- The number of components is the number of connected components of Mathlib's simple graph of
the multigraph. -/
theorem numComponents_eq_natCard_connectedComponent [Finite α] [Finite β] (G : Graph α β) :
    G.numComponents = Nat.card G.toSimpleGraph.ConnectedComponent := by
  rw [numComponents_eq_numComponentsB, numComponents_eq_natCard]

/-- A graph without edges has as many components as vertices. -/
theorem numComponents_noEdge [Finite α] [Finite β] (V : Set α) :
    (noEdge V β).numComponents = V.ncard := by
  rw [numComponents_eq_natCard_connectedComponent, natCard_connectedComponent_noEdge]
  exact Nat.card_coe_set_eq V

/-- Three vertices without edges are three components. -/
theorem numComponents_noEdge_univ :
    (noEdge (Set.univ : Set (Fin 3)) (Fin 1)).numComponents = 3 := by
  rw [numComponents_noEdge, Set.ncard_univ, Nat.card_fin]

/-- The graph without vertices has no component. -/
theorem numComponents_noEdge_empty :
    (noEdge (∅ : Set (Fin 1)) (Fin 1)).numComponents = 0 := by
  rw [numComponents_noEdge, Set.ncard_empty]

/-- A finite graph is connected iff it has one component. -/
theorem connected_iff_numComponents_eq_one' [Finite α] [Finite β] (G : Graph α β) :
    G.Connected ↔ G.numComponents = 1 :=
  connected_iff_numComponents_eq_one G

/-- Two vertices joined by an edge are one component. -/
theorem numComponents_bridge :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).numComponents = 1 :=
  (connected_iff_numComponents_eq_one _).1 (connected_banana_iff.2 (Or.inr Set.univ_nonempty))

/-- The graph of two disjoint edges has two components. -/
theorem numComponents_two_disjoint_edges :
    (Code.toGraph (n := 4) [(0, 1), (2, 3)]).numComponents = 2 := by
  rw [numComponents_toGraph]
  decide

/-- There are at most as many components as vertices. -/
theorem numComponents_le_ncard_vertexSet [Finite α] [Finite β] (G : Graph α β) :
    G.numComponents ≤ V(G).ncard := by
  have h := numComponents_restrict_le_ncard (Set.toFinite V(G)) E(G)
  rwa [restrict_self, ← numComponents_eq_numComponentsB] at h

/-! ### The cyclomatic number -/

/-- The cyclomatic number is the nullity `|E| - r(E)` of the edge set. -/
theorem cyclomaticNumber_eq_nullity_edgeSet [Finite α] [Finite β] (G : Graph α β) :
    G.cyclomaticNumber = (G.nullity E(G) : ℤ) :=
  cyclomaticNumber_eq_nullity G

/-- The cyclomatic number is not negative. -/
theorem cyclomaticNumber_nonneg [Finite α] [Finite β] (G : Graph α β) :
    0 ≤ G.cyclomaticNumber := by
  rw [cyclomaticNumber_eq_nullity]
  exact Int.natCast_nonneg _

/-- The graphs of cyclomatic number zero are the acyclic ones. -/
theorem cyclomaticNumber_eq_zero_iff_isAcyclic [Finite α] [Finite β] (G : Graph α β) :
    G.cyclomaticNumber = 0 ↔ G.IsAcyclic :=
  (isAcyclic_iff_cyclomaticNumber_eq_zero G).symm

/-- The cyclomatic number counts the edges outside a spanning tree. -/
theorem cyclomaticNumber_eq_ncard_sdiff [Finite α] [Finite β] {G T : Graph α β}
    (hT : T.IsSpanningTree G) : G.cyclomaticNumber = ((E(G) \ E(T)).ncard : ℤ) :=
  hT.cyclomaticNumber_eq

/-- A graph without edges has cyclomatic number zero. -/
theorem cyclomaticNumber_noEdge [Finite α] [Finite β] (V : Set α) :
    (noEdge V β).cyclomaticNumber = 0 := by
  rw [cyclomaticNumber, numComponents_noEdge, edgeSet_noEdge, vertexSet_noEdge,
    Set.ncard_empty]
  simp

/-- Two vertices without edges: the cyclomatic number is `0 - 2 + 2 = 0`. -/
theorem cyclomaticNumber_two_vertices :
    (noEdge (Set.univ : Set (Fin 2)) (Fin 1)).cyclomaticNumber = 0 :=
  cyclomaticNumber_noEdge _

/-- Two loops at one vertex: the cyclomatic number is `2 - 1 + 1 = 2`. -/
theorem cyclomaticNumber_two_loops :
    (bouquet (0 : Fin 1) (Set.univ : Set (Fin 2))).cyclomaticNumber = 2 := by
  have h : (bouquet (0 : Fin 1) (Set.univ : Set (Fin 2))).numComponents = 1 :=
    (connected_iff_numComponents_eq_one _).1 (connected_banana_iff.2 (Or.inl rfl))
  rw [cyclomaticNumber, h, edgeSet_banana, vertexSet_banana, Set.ncard_univ, Nat.card_fin,
    Set.pair_eq_singleton, Set.ncard_singleton]
  rfl

/-- The triangle has cyclomatic number `3 - 3 + 1 = 1`. -/
theorem cyclomaticNumber_triangle :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).cyclomaticNumber = 1 := by
  rw [cyclomaticNumber_toGraph,
    show edgeListComponents (n := 3) [(0, 1), (1, 2), (2, 0)] Finset.univ = 1 from by decide]
  rfl

/-- A path with two edges has cyclomatic number `2 - 3 + 1 = 0`. -/
theorem cyclomaticNumber_path :
    (Code.toGraph (n := 3) [(0, 1), (1, 2)]).cyclomaticNumber = 0 := by
  rw [cyclomaticNumber_toGraph,
    show edgeListComponents (n := 3) [(0, 1), (1, 2)] Finset.univ = 1 from by decide]
  rfl

/-- The complete graph on four vertices minus an edge has cyclomatic number `5 - 4 + 1 = 2`. -/
theorem cyclomaticNumber_square_diagonal :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).cyclomaticNumber = 2 := by
  rw [cyclomaticNumber_toGraph,
    show edgeListComponents (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] Finset.univ = 1
      from by decide]
  rfl

/-- Two disjoint edges have cyclomatic number `2 - 4 + 2 = 0`. -/
theorem cyclomaticNumber_two_disjoint_edges :
    (Code.toGraph (n := 4) [(0, 1), (2, 3)]).cyclomaticNumber = 0 := by
  rw [cyclomaticNumber_toGraph,
    show edgeListComponents (n := 4) [(0, 1), (2, 3)] Finset.univ = 2 from by decide]
  rfl

/-! ### Spanning trees -/

/-- The two edges `01` and `12` form a spanning tree of the triangle. -/
theorem isSpanningTree_path_in_triangle :
    ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).IsSpanningTree
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]) := by
  rw [isSpanningTree_restrict_toGraph_iff]
  decide

/-- One edge of the triangle does not span a spanning tree: the third vertex is left alone. -/
theorem not_isSpanningTree_edge_in_triangle :
    ¬ ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (({0} : Finset (Fin 3)) : Set (Fin 3))).IsSpanningTree
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]) := by
  rw [isSpanningTree_restrict_toGraph_iff]
  decide

/-- The triangle is not a spanning tree of itself: its three edges form a cycle. -/
theorem not_isSpanningTree_triangle_self :
    ¬ (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).IsSpanningTree
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]) := by
  have h := isSpanningTree_restrict_toGraph_iff (n := 3) [(0, 1), (1, 2), (2, 0)] Finset.univ
  rw [Finset.coe_univ, (restrict_eq_self_iff _ _).2 (Set.subset_univ _)] at h
  rw [h]
  decide

/-- An edge between two distinct vertices is a spanning tree of itself. -/
theorem isSpanningTree_bridge_self :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))) :=
  isSpanningTree_banana_iff.2 ⟨subset_rfl, Or.inr Set.univ_nonempty,
    fun e _ => ⟨by decide, fun f _ => Subsingleton.elim f e⟩⟩

/-- Each of two parallel edges is a spanning tree of the two of them. -/
theorem isSpanningTree_digon_edge (e : Fin 2) :
    (banana (0 : Fin 2) 1 ({e} : Set (Fin 2))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) :=
  isSpanningTree_banana_iff.2 ⟨Set.subset_univ _, Or.inr (Set.singleton_nonempty e),
    fun f hf => ⟨by decide, by rw [Set.mem_singleton_iff.1 hf]⟩⟩

/-- Two parallel edges are not a spanning tree of themselves: they form a cycle. -/
theorem not_isSpanningTree_digon_self :
    ¬ (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))) := by
  intro h
  have h1 := ((isSpanningTree_banana_iff.1 h).2.2 0 (Set.mem_univ 0)).2 (Set.mem_univ 1)
  exact absurd (Set.mem_singleton_iff.1 h1) (by decide)

/-- A loop is not a spanning tree of itself: it is a cycle. -/
theorem not_isSpanningTree_loop_self :
    ¬ (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).IsSpanningTree
      (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))) := by
  intro h
  exact ((isSpanningTree_banana_iff.1 h).2.2 0 (Set.mem_univ 0)).1 rfl

/-- The vertex alone is a spanning tree of a loop. -/
theorem isSpanningTree_vertex_of_loop :
    (bouquet (0 : Fin 1) (∅ : Set (Fin 1))).IsSpanningTree
      (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))) :=
  isSpanningTree_banana_iff.2 ⟨Set.empty_subset _, Or.inl rfl, fun e he => absurd he (by simp)⟩

/-- A spanning tree has a vertex. -/
theorem vertexSet_nonempty_of_isSpanningTree {T : Graph α β} (hT : T.IsSpanningTree G) :
    V(T).Nonempty :=
  hT.2.1.1

/-- The graph without vertices is not a spanning tree of itself. -/
theorem not_isSpanningTree_noEdge_empty :
    ¬ (noEdge (∅ : Set (Fin 1)) (Fin 1)).IsSpanningTree (noEdge (∅ : Set (Fin 1)) (Fin 1)) := by
  intro h
  obtain ⟨x, hx⟩ := vertexSet_nonempty_of_isSpanningTree h
  exact hx

/-- A spanning tree of `G` has all the vertices of `G`. -/
theorem vertexSet_eq_of_isSpanningTree {T : Graph α β} (hT : T.IsSpanningTree G) :
    V(T) = V(G) :=
  hT.1.vertexSet_eq

/-- A spanning tree of `G` is a subgraph of `G`. -/
theorem le_of_isSpanningTree {T : Graph α β} (hT : T.IsSpanningTree G) : T ≤ G :=
  hT.1.le

/-- One of two vertices without edges is a tree, but not a spanning tree of the two. -/
theorem not_isSpanningTree_of_fewer_vertices :
    ¬ (noEdge ({0} : Set (Fin 2)) (Fin 1)).IsSpanningTree (noEdge Set.univ (Fin 1)) := by
  intro h
  have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := by
    rw [show ({0} : Set (Fin 2)) = Set.univ from h.1.vertexSet_eq]
    exact Set.mem_univ 1
  exact absurd (Set.mem_singleton_iff.1 h1) (by decide)

/-- A graph is a tree iff it is connected and has no cycle, a cycle being a closed walk of at
least one step that repeats neither an edge nor a vertex. -/
theorem isTree_iff_connected_and_no_cycle :
    G.IsTree ↔ G.Connected ∧ ∀ x w, ¬ G.IsCycle x w :=
  and_congr_right fun _ => isAcyclic_iff_forall_not_isCycle

/-- A loop is a cycle with one edge. -/
theorem isCycle_loop {v : α} {S : Set β} {e : β} (he : e ∈ S) :
    (bouquet v S).IsCycle v [(e, v)] :=
  ⟨List.cons_ne_nil _ _, isWalk_cons.2 ⟨by simp [he], rfl, by simp⟩, by simp, by simp⟩

/-- Two parallel edges form a cycle with two edges. -/
theorem isCycle_two_parallel {u v : α} (huv : u ≠ v) {S : Set β} {e f : β} (he : e ∈ S)
    (hf : f ∈ S) (hef : e ≠ f) : (banana u v S).IsCycle u [(e, v), (f, u)] :=
  ⟨List.cons_ne_nil _ _,
    isWalk_cons.2 ⟨by simp [he], isWalk_cons.2 ⟨by simp [hf], rfl, by simp⟩⟩,
    by simp [hef], by simp [huv.symm]⟩

/-- One edge walked forth and back is not a cycle. -/
theorem not_isCycle_forth_and_back {x y : α} {e : β} : ¬ G.IsCycle x [(e, y), (e, x)] := by
  rintro ⟨-, -, h, -⟩
  simp at h

/-- A spanning tree of `G` is the subgraph of `G` spanned by its own edges, so that the spanning
trees of `G` are given by sets of edges of `G`. -/
theorem eq_restrict_edgeSet_of_isSpanningTree {T : Graph α β} (hT : T.IsSpanningTree G) :
    T = G.restrict E(T) :=
  hT.eq_restrict

/-- Two spanning trees of `G` with the same edges are equal. -/
theorem eq_of_edgeSet_eq_of_isSpanningTree {T T' : Graph α β} (hT : T.IsSpanningTree G)
    (hT' : T'.IsSpanningTree G) (h : E(T) = E(T')) : T = T' := by
  rw [hT.eq_restrict, hT'.eq_restrict, h]

/-- A spanning tree of a finite graph has one edge less than the graph has vertices. -/
theorem ncard_edgeSet_add_one_of_isSpanningTree [Finite α] [Finite β] {T : Graph α β}
    (hT : T.IsSpanningTree G) : E(T).ncard + 1 = V(G).ncard :=
  hT.ncard_edgeSet_add_one (Set.toFinite _) (Set.toFinite _)

/-- A finite graph has a spanning tree iff it is connected. -/
theorem exists_isSpanningTree_iff [Finite α] [Finite β] :
    (∃ T : Graph α β, T.IsSpanningTree G) ↔ G.Connected :=
  exists_isSpanningTree_iff_connected (Set.toFinite _) (Set.toFinite _)

/-- A loop of `G` lies in no spanning tree of `G`. -/
theorem notMem_edgeSet_of_isLoopAt {T : Graph α β} (hT : T.IsSpanningTree G) {e : β} {x : α}
    (h : G.IsLoopAt e x) : e ∉ E(T) :=
  hT.notMem_of_isLoopAt h

/-- A bridge of `G` lies in every spanning tree of `G`. -/
theorem mem_edgeSet_of_isBridge {T : Graph α β} (hT : T.IsSpanningTree G) {e : β}
    (h : G.IsBridge e) : e ∈ E(T) :=
  hT.mem_of_isBridge h

/-- The triangle has three spanning trees. -/
theorem ncard_spanningTrees_triangle :
    {S : Finset (Fin 3) | ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (S : Set (Fin 3))).IsSpanningTree (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)])}.ncard
      = 3 := by
  have h : {S : Finset (Fin 3) | ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (S : Set (Fin 3))).IsSpanningTree (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)])} =
      ((Finset.univ.filter fun S : Finset (Fin 3) =>
        edgeListComponents (n := 3) [(0, 1), (1, 2), (2, 0)] S = 1 ∧ S.card + 1 = 3 :
          Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := by
    ext S
    rw [Finset.mem_coe, Finset.mem_filter]
    exact (isSpanningTree_restrict_toGraph_iff (n := 3) [(0, 1), (1, 2), (2, 0)] S).trans
      (by simp)
  rw [h, Set.ncard_coe_finset]
  decide

/-- The complete graph on four vertices minus an edge has eight spanning trees. -/
theorem ncard_spanningTrees_square_diagonal :
    {S : Finset (Fin 5) | ((Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).restrict
      (S : Set (Fin 5))).IsSpanningTree
        (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])}.ncard = 8 := by
  have h : {S : Finset (Fin 5) |
      ((Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).restrict
        (S : Set (Fin 5))).IsSpanningTree
          (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])} =
      ((Finset.univ.filter fun S : Finset (Fin 5) =>
        edgeListComponents (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] S = 1 ∧
          S.card + 1 = 4 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
    ext S
    rw [Finset.mem_coe, Finset.mem_filter]
    exact (isSpanningTree_restrict_toGraph_iff (n := 4)
      [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)] S).trans (by simp)
  rw [h, Set.ncard_coe_finset]
  decide

/-! ### Cuts and cycles defined by a spanning tree -/

/-- An edge of a spanning tree lies in the cut that it defines. -/
theorem mem_fundCut_self {T : Graph α β} {e : β} (hT : T.IsSpanningTree G) (he : e ∈ E(T)) :
    e ∈ G.fundCut T e :=
  self_mem_fundCut hT he

/-- The cut defined by an edge `e` of a spanning tree `T` consists of the edges of `G` that join
the two parts into which `T` falls when `e` is deleted. -/
theorem fundCut_eq_separated {T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(T)) :
    G.fundCut T e = {f | ∃ x y, G.IsLink f x y ∧ ¬ (T.deleteEdges {e}).Reachable x y} :=
  fundCut_eq_crossingCut hT he

/-- An edge of `G` outside a spanning tree lies on the cycle that it defines. -/
theorem mem_fundCycle_self {T : Graph α β} {e : β} (hT : T.IsSpanningTree G) (he : e ∈ E(G))
    (heT : e ∉ E(T)) : e ∈ G.fundCycle T e :=
  self_mem_fundCycle hT he heT

/-- For an edge `e` of `G` outside a spanning tree `T`, the graph `T` with `e` added has a
cycle, and the cycle defined by `e` is the set of edges of any cycle of it: there is only one. -/
theorem fundCycle_eq_edges_of_cycle {T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) :
    (∃ x w, (G.restrict (insert e E(T))).IsCycle x w) ∧
      ∀ x w, (G.restrict (insert e E(T))).IsCycle x w →
        G.fundCycle T e = {f | f ∈ w.map Prod.fst} :=
  fundCycle_eq_edges_of_unique_cycle hT he heT

/-- The cycle defined by an edge `e` outside a spanning tree `T` consists of the edges `f` for
which `T` with `e` put in and `f` taken out is again a spanning tree. -/
theorem mem_fundCycle_iff_exchange {T : Graph α β} {e f : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) :
    f ∈ G.fundCycle T e ↔ (G.restrict ((E(T) ∪ {e}) \ {f})).IsSpanningTree G :=
  mem_fundCycle_iff hT he heT

/-- The cycle defined by a loop is the loop alone. -/
theorem fundCycle_of_isLoopAt {T : Graph α β} {e : β} {x : α} (hT : T.IsSpanningTree G)
    (h : G.IsLoopAt e x) : G.fundCycle T e = {e} := by
  have hx : x ∈ V(T) := hT.1.vertexSet_eq ▸ h.left_mem
  rw [fundCycle_eq_insert_path hT h (hT.notMem_of_isLoopAt h) (w := []) ⟨rfl, hx⟩ (by simp)]
  simp

/-- Two parallel edges `0` and `1`: the cut defined by the edge of a spanning tree is both
edges. -/
theorem fundCut_digon (e : Fin 2) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).fundCut (banana 0 1 {e}) e = Set.univ := by
  refine Set.eq_univ_of_forall fun f => ⟨Set.mem_univ f, ?_⟩
  rw [edgeSet_banana, sdiff_self, Set.bot_eq_empty, insert_empty_eq, restrict_banana,
    Set.univ_inter]
  exact isSpanningTree_digon_edge f

/-- Two parallel edges `0` and `1`: the cycle defined by one of them for the spanning tree of the
other one is both edges. -/
theorem fundCycle_digon {e f : Fin 2} (hef : e ≠ f) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).fundCycle (banana 0 1 {e}) f = Set.univ := by
  have hall : ∀ e f x : Fin 2, e ≠ f → x = f ∨ x = e := by decide
  have hS : (Set.univ : Set (Fin 2)) ∩ insert f {e} = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨Set.mem_univ x, hall e f x hef⟩
  refine Set.eq_univ_of_forall fun g => ?_
  rw [fundCycle, Set.mem_ofPred_eq, edgeSet_banana, restrict_banana, hS, edgeSet_banana,
    isBridge_banana_iff]
  refine ⟨Set.mem_univ g, fun h => ?_⟩
  have h0 := Set.mem_singleton_iff.1 (h.2.2 (Set.mem_univ 0))
  have h1 := Set.mem_singleton_iff.1 (h.2.2 (Set.mem_univ 1))
  exact absurd (h0.trans h1.symm) (by decide)

/-! ### Activities -/

section Activities

variable [LinearOrder β]

/-- An edge of a spanning tree is internally active iff it is the least edge of the cut that it
defines. -/
theorem isInternallyActive_iff_isLeast {T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(T)) : G.IsInternallyActive T e ↔ IsLeast (G.fundCut T e) e := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨self_mem_fundCut hT he, fun f hf => ?_⟩
    by_cases hfe : f = e
    · exact hfe ▸ le_rfl
    · exact (h f hf hfe).le
  · rintro ⟨-, h⟩
    exact ⟨he, fun f hf hfe => lt_of_le_of_ne (h hf) (Ne.symm hfe)⟩

/-- An edge of `G` outside a spanning tree is externally active iff it is the least edge of the
cycle that it defines. -/
theorem isExternallyActive_iff_isLeast {T : Graph α β} {e : β} (hT : T.IsSpanningTree G)
    (he : e ∈ E(G)) (heT : e ∉ E(T)) :
    G.IsExternallyActive T e ↔ IsLeast (G.fundCycle T e) e := by
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨self_mem_fundCycle hT he heT, fun f hf => ?_⟩
    by_cases hfe : f = e
    · exact hfe ▸ le_rfl
    · exact (h f hf hfe).le
  · rintro ⟨-, h⟩
    exact ⟨he, heT, fun f hf hfe => lt_of_le_of_ne (h hf) (Ne.symm hfe)⟩

/-- The internally active edges are edges of the tree: the internal activity is at most the
number of edges of the tree. -/
theorem internalActivity_le_ncard_edgeSet [Finite β] {T : Graph α β} (hT : T.IsSpanningTree G) :
    G.internalActivity T hT ≤ E(T).ncard :=
  Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _)

/-- The externally active edges are edges outside the tree: the external activity is at most the
number of edges of the graph outside the tree. -/
theorem externalActivity_le_ncard_sdiff [Finite β] {T : Graph α β} (hT : T.IsSpanningTree G) :
    G.externalActivity T hT ≤ (E(G) \ E(T)).ncard :=
  Set.ncard_le_ncard (fun _ he => ⟨he.1, he.2.1⟩) (Set.toFinite _)

/-- A loop is externally active for every spanning tree. -/
theorem isExternallyActive_of_isLoopAt {T : Graph α β} {e : β} {x : α}
    (hT : T.IsSpanningTree G) (h : G.IsLoopAt e x) : G.IsExternallyActive T e := by
  refine ⟨h.edge_mem, hT.notMem_of_isLoopAt h, fun f hf hfe => ?_⟩
  rw [fundCycle_of_isLoopAt hT h] at hf
  exact absurd (Set.mem_singleton_iff.1 hf) hfe

end Activities

/-- Two parallel edges `0 < 1`, spanning tree of the edge `0`: the edge `0` is the least edge of
its cut, so the internal activity is `1`. -/
theorem internalActivity_digon_zero
    (hT : (banana (0 : Fin 2) 1 ({0} : Set (Fin 2))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2)))) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).internalActivity (banana 0 1 {0}) hT = 1 := by
  have h : {e | (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsInternallyActive
      (banana 0 1 {0}) e} = {0} := by
    ext e
    constructor
    · rintro ⟨he, -⟩
      exact he
    · intro he
      rw [Set.mem_singleton_iff.1 he]
      exact ⟨rfl, fun f _ hf => Fin.pos_iff_ne_zero.2 hf⟩
  rw [internalActivity, h, Set.ncard_singleton]

/-- Two parallel edges `0 < 1`, spanning tree of the edge `1`: the edge `0` comes before `1` in
the cut of `1`, so the internal activity is `0`. -/
theorem internalActivity_digon_one
    (hT : (banana (0 : Fin 2) 1 ({1} : Set (Fin 2))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2)))) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).internalActivity (banana 0 1 {1}) hT = 0 := by
  have h : {e | (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsInternallyActive
      (banana 0 1 {1}) e} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨he1, he2⟩ := he
    have he1' : e = 1 := he1
    subst he1'
    exact absurd (he2 0 (by rw [fundCut_digon]; exact Set.mem_univ 0) (by decide)) (by decide)
  rw [internalActivity, h, Set.ncard_empty]

/-- Two parallel edges `0 < 1`, spanning tree of the edge `0`: the edge `0` comes before `1` on
the cycle of `1`, so the external activity is `0`. -/
theorem externalActivity_digon_zero
    (hT : (banana (0 : Fin 2) 1 ({0} : Set (Fin 2))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2)))) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).externalActivity (banana 0 1 {0}) hT = 0 := by
  have h : {e | (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsExternallyActive
      (banana 0 1 {0}) e} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨-, he1, he2⟩ := he
    have he1' : e = 1 := by
      have he0 : e ≠ 0 := he1
      omega
    subst he1'
    exact absurd (he2 0 (by rw [fundCycle_digon (by decide)]; exact Set.mem_univ 0) (by decide))
      (by decide)
  rw [externalActivity, h, Set.ncard_empty]

/-- Two parallel edges `0 < 1`, spanning tree of the edge `1`: the edge `0` is the least edge of
its cycle, so the external activity is `1`. -/
theorem externalActivity_digon_one
    (hT : (banana (0 : Fin 2) 1 ({1} : Set (Fin 2))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2)))) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).externalActivity (banana 0 1 {1}) hT = 1 := by
  have h : {e | (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).IsExternallyActive
      (banana 0 1 {1}) e} = {0} := by
    ext e
    constructor
    · rintro ⟨-, he1, -⟩
      have he0 : e ≠ 1 := he1
      have : e = 0 := by omega
      exact this
    · intro he
      rw [Set.mem_singleton_iff.1 he]
      exact ⟨Set.mem_univ 0, fun h0 => absurd (Set.mem_singleton_iff.1 h0) (by decide),
        fun f _ hf => Fin.pos_iff_ne_zero.2 hf⟩
  rw [externalActivity, h, Set.ncard_singleton]

/-- A loop, with the vertex alone as spanning tree: no edge is internally active. -/
theorem internalActivity_vertex_of_loop
    (hT : (bouquet (0 : Fin 1) (∅ : Set (Fin 1))).IsSpanningTree
      (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1)))) :
    (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).internalActivity (bouquet 0 ∅) hT = 0 := by
  have h : {e | (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).IsInternallyActive
      (bouquet 0 ∅) e} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he => he.1
  rw [internalActivity, h, Set.ncard_empty]

/-- A loop, with the vertex alone as spanning tree: the loop is externally active. -/
theorem externalActivity_vertex_of_loop
    (hT : (bouquet (0 : Fin 1) (∅ : Set (Fin 1))).IsSpanningTree
      (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1)))) :
    (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).externalActivity (bouquet 0 ∅) hT = 1 := by
  have h : {e | (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).IsExternallyActive
      (bouquet 0 ∅) e} = {0} := by
    ext e
    refine ⟨fun _ => Subsingleton.elim e 0, fun _ => ⟨Set.mem_univ e, fun he => he, ?_⟩⟩
    exact fun f _ hf => absurd (Subsingleton.elim f e) hf
  rw [externalActivity, h, Set.ncard_singleton]

/-- One edge between two vertices, as its own spanning tree: the edge is internally active. -/
theorem internalActivity_bridge_self
    (hT : (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1)))) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).internalActivity (banana 0 1 Set.univ) hT
      = 1 := by
  have h : {e | (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).IsInternallyActive
      (banana 0 1 Set.univ) e} = {0} := by
    ext e
    refine ⟨fun _ => Subsingleton.elim e 0, fun _ => ⟨Set.mem_univ e, ?_⟩⟩
    exact fun f _ hf => absurd (Subsingleton.elim f e) hf
  rw [internalActivity, h, Set.ncard_singleton]

/-- One edge between two vertices, as its own spanning tree: no edge is externally active. -/
theorem externalActivity_bridge_self
    (hT : (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).IsSpanningTree
      (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1)))) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).externalActivity (banana 0 1 Set.univ) hT
      = 0 := by
  have h : {e | (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).IsExternallyActive
      (banana 0 1 Set.univ) e} = ∅ :=
    Set.eq_empty_of_forall_notMem fun e he => he.2.1 (Set.mem_univ e)
  rw [externalActivity, h, Set.ncard_empty]

/-- The triangle with its edges `01 < 12 < 20`, spanning tree `{01, 12}`: both tree edges are
the least edges of their cuts and `20` is not the least edge of the triangle, so the activities
are `2` and `0`. -/
theorem activities_triangle_01
    (hT : ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (({0, 1} : Finset (Fin 3)) : Set (Fin 3))).IsSpanningTree
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)])) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).internalActivity _ hT = 2 ∧
      (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).externalActivity _ hT = 0 := by
  rw [internalActivity_restrict_toGraph, externalActivity_restrict_toGraph]
  decide

/-- The triangle with its edges `01 < 12 < 20`, spanning tree `{01, 20}`: the activities are `1`
and `0`. -/
theorem activities_triangle_02
    (hT : ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).IsSpanningTree
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)])) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).internalActivity _ hT = 1 ∧
      (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).externalActivity _ hT = 0 := by
  rw [internalActivity_restrict_toGraph, externalActivity_restrict_toGraph]
  decide

/-- The triangle with its edges `01 < 12 < 20`, spanning tree `{12, 20}`: the activities are `0`
and `1`. -/
theorem activities_triangle_12
    (hT : ((Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).restrict
      (({1, 2} : Finset (Fin 3)) : Set (Fin 3))).IsSpanningTree
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)])) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).internalActivity _ hT = 0 ∧
      (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).externalActivity _ hT = 1 := by
  rw [internalActivity_restrict_toGraph, externalActivity_restrict_toGraph]
  decide

/-- The complete graph on four vertices minus an edge, with edges `01 < 12 < 23 < 30 < 02`: the
spanning tree `{01, 12, 23}` has activities `3` and `0`. -/
theorem activities_square_diagonal_path
    (hT : ((Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).restrict
      (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5))).IsSpanningTree
        (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])) :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).internalActivity _ hT = 3 ∧
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).externalActivity _ hT = 0 := by
  rw [internalActivity_restrict_toGraph, externalActivity_restrict_toGraph]
  decide

/-- The complete graph on four vertices minus an edge, with edges `01 < 12 < 23 < 30 < 02`: the
spanning tree `{12, 30, 02}` has activities `0` and `2`. -/
theorem activities_square_diagonal_last
    (hT : ((Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).restrict
      (({1, 3, 4} : Finset (Fin 5)) : Set (Fin 5))).IsSpanningTree
        (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])) :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).internalActivity _ hT = 0 ∧
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).externalActivity _ hT = 2 := by
  rw [internalActivity_restrict_toGraph, externalActivity_restrict_toGraph]
  decide

/-- The complete graph on four vertices minus an edge, with edges `01 < 12 < 23 < 30 < 02`: the
spanning tree `{01, 30, 02}` has activities `1` and `1`. -/
theorem activities_square_diagonal_mixed
    (hT : ((Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).restrict
      (({0, 3, 4} : Finset (Fin 5)) : Set (Fin 5))).IsSpanningTree
        (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])) :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).internalActivity _ hT = 1 ∧
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).externalActivity _ hT = 1 := by
  rw [internalActivity_restrict_toGraph, externalActivity_restrict_toGraph]
  decide

/-! ### The Tutte polynomial -/

section Polynomial

open MvPolynomial

/-- Tutte's theorem: the sum over the spanning trees is the rank generating polynomial
`Graph.tuttePolynomialB`. -/
theorem tuttePolynomial_eq_rank_generating [Fintype β] [LinearOrder β] (hG : G.Connected) :
    G.tuttePolynomial hG = G.tuttePolynomialB :=
  tuttePolynomial_eq_tuttePolynomialB hG

/-- The Tutte polynomial does not depend on the total order of the edges. -/
theorem tuttePolynomial_order_independent [Fintype β] (o₁ o₂ : LinearOrder β)
    (hG : G.Connected) :
    @tuttePolynomial α β _ o₁ G hG = @tuttePolynomial α β _ o₂ G hG :=
  (@tuttePolynomial_eq_tuttePolynomialB α β G _ o₁ hG).trans
    (@tuttePolynomial_eq_tuttePolynomialB α β G _ o₂ hG).symm

/-- The sum defining the Tutte polynomial runs over all spanning trees of `G`, each taken
once. -/
theorem tuttePolynomial_eq_finsum_spanningTrees [Fintype β] [LinearOrder β]
    (hG : G.Connected) :
    G.tuttePolynomial hG = ∑ᶠ T : {T : Graph α β // T.IsSpanningTree G},
      X 0 ^ G.internalActivity T.1 T.2 * X 1 ^ G.externalActivity T.1 T.2 := by
  classical
  rw [tuttePolynomial, ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective
    (fun S : {S : Finset β // (S : Set β) ⊆ E(G) ∧ (G.restrict (S : Set β)).IsSpanningTree G} =>
      (⟨G.restrict (S.1 : Set β), S.2.2⟩ : {T : Graph α β // T.IsSpanningTree G}))
    ⟨?_, ?_⟩ fun _ => rfl
  · rintro ⟨S, hS, _⟩ ⟨S', hS', _⟩ h
    have h1 : E(G.restrict (S : Set β)) = E(G.restrict (S' : Set β)) :=
      congrArg (fun T => E(T)) (congrArg Subtype.val h)
    rw [edgeSet_restrict, edgeSet_restrict, Set.inter_eq_self_of_subset_right hS,
      Set.inter_eq_self_of_subset_right hS'] at h1
    exact Subtype.ext (Finset.coe_injective h1)
  · rintro ⟨T, hT⟩
    have hfin : E(T).Finite := Set.toFinite _
    refine ⟨⟨hfin.toFinset, ?_, ?_⟩, Subtype.ext ?_⟩
    · rw [hfin.coe_toFinset]
      exact hT.1.le.edgeSet_mono
    · rw [hfin.coe_toFinset, ← hT.eq_restrict]
      exact hT
    · show G.restrict (hfin.toFinset : Set β) = T
      rw [hfin.coe_toFinset, ← hT.eq_restrict]

/-- The coefficient of `x ^ i * y ^ j` in the Tutte polynomial is the number of spanning trees
of internal activity `i` and external activity `j`. -/
theorem coeff_tuttePolynomial [Fintype β] [LinearOrder β] (hG : G.Connected) (i j : ℕ) :
    coeff (Finsupp.single 0 i + Finsupp.single 1 j) (G.tuttePolynomial hG) =
      (Nat.card {S : {S : Finset β // (S : Set β) ⊆ E(G) ∧
          (G.restrict (S : Set β)).IsSpanningTree G} //
        G.internalActivity (G.restrict (S : Set β)) S.2.2 = i ∧
          G.externalActivity (G.restrict (S : Set β)) S.2.2 = j} : ℤ) := by
  classical
  have key : ∀ a b : ℕ, coeff (Finsupp.single 0 i + Finsupp.single 1 j)
      ((X 0 : MvPolynomial (Fin 2) ℤ) ^ a * X 1 ^ b) = if a = i ∧ b = j then 1 else 0 := by
    intro a b
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial, mul_one]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rw [h.1, h.2]
  rw [tuttePolynomial, coeff_sum]
  simp only [key]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The coefficients of the Tutte polynomial are not negative. -/
theorem coeff_tuttePolynomial_nonneg' [Fintype β] [LinearOrder β] (hG : G.Connected)
    (m : Fin 2 →₀ ℕ) : 0 ≤ coeff m (G.tuttePolynomial hG) := by
  rw [tuttePolynomial_eq_tuttePolynomialB]
  exact coeff_tuttePolynomial_nonneg G m

/-- At `x = y = 1` the Tutte polynomial is the number of spanning trees. -/
theorem eval_one_one_tuttePolynomial' [Fintype β] [LinearOrder β] (hG : G.Connected) :
    eval ![1, 1] (G.tuttePolynomial hG) =
      (Nat.card {S : Finset β // (S : Set β) ⊆ E(G) ∧
        (G.restrict (S : Set β)).IsSpanningTree G} : ℤ) := by
  classical
  rw [tuttePolynomial, map_sum]
  simp

/-- One vertex without edges has Tutte polynomial `1`. -/
theorem tuttePolynomial_single_vertex (hG : (noEdge ({0} : Set (Fin 1)) (Fin 1)).Connected) :
    (noEdge ({0} : Set (Fin 1)) (Fin 1)).tuttePolynomial hG = 1 := by
  rw [tuttePolynomial_eq_tuttePolynomialB, tuttePolynomial_noEdge (Set.toFinite _)]

/-- Two vertices joined by one edge have Tutte polynomial `x`. -/
theorem tuttePolynomial_bridge
    (hG : (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).Connected) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 1))).tuttePolynomial hG = X 0 := by
  rw [tuttePolynomial_eq_tuttePolynomialB,
    tuttePolynomial_banana (by decide) (Set.toFinite _) Set.univ_nonempty, Set.ncard_univ,
    Nat.card_fin]
  simp

/-- One vertex with one loop has Tutte polynomial `y`. -/
theorem tuttePolynomial_loop
    (hG : (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).Connected) :
    (bouquet (0 : Fin 1) (Set.univ : Set (Fin 1))).tuttePolynomial hG = X 1 := by
  rw [tuttePolynomial_eq_tuttePolynomialB, tuttePolynomial_bouquet _ (Set.toFinite _),
    Set.ncard_univ, Nat.card_fin, pow_one]

/-- Two parallel edges have Tutte polynomial `x + y`. -/
theorem tuttePolynomial_digon
    (hG : (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).Connected) :
    (banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))).tuttePolynomial hG = X 0 + X 1 := by
  rw [tuttePolynomial_eq_tuttePolynomialB,
    tuttePolynomial_banana (by decide) (Set.toFinite _) Set.univ_nonempty, Set.ncard_univ,
    Nat.card_fin]
  simp [Finset.sum_range_succ]
  ring

/-- The triangle is connected. -/
theorem connected_triangle : (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).Connected := by
  rw [connected_toGraph_iff]
  decide

/-- The triangle has Tutte polynomial `x ^ 2 + x + y`. -/
theorem tuttePolynomial_triangle
    (hG : (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).Connected) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).tuttePolynomial hG =
      X 0 ^ 2 + X 0 + X 1 := by
  rw [tuttePolynomial_eq_tuttePolynomialB, tuttePolynomial_toGraph_triangle]

/-- The complete graph on four vertices minus an edge is connected. -/
theorem connected_square_diagonal :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).Connected := by
  rw [connected_toGraph_iff]
  decide

/-- The complete graph on four vertices minus an edge has Tutte polynomial
`x ^ 3 + 2 x ^ 2 + x + 2 x y + y + y ^ 2`. -/
theorem tuttePolynomial_square_diagonal
    (hG : (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).Connected) :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).tuttePolynomial hG =
      X 0 ^ 3 + 2 * X 0 ^ 2 + X 0 + 2 * X 0 * X 1 + X 1 + X 1 ^ 2 := by
  rw [tuttePolynomial_eq_tuttePolynomialB, tuttePolynomial_toGraph_square_diagonal]

end Polynomial

end Graph.SpanningTreeSanity
