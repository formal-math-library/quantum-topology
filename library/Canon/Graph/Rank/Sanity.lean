/-
Tests for the components, the rank and the nullity of a multigraph.
-/
import Canon.Graph.Rank
import Canon.Lemmas.Graph.Components
import Canon.Lemmas.Graph.EdgeListComponents
import Canon.Lemmas.Graph.RankDeletionContraction

namespace Graph

variable {α β : Type*}

/-! ### Connected components -/

/-- The components are the connected components, in Mathlib's sense, of the simple graph on the
vertices of `G` in which two distinct vertices are adjacent when some edge of `G` links them. -/
theorem numComponents_eq_natCard_connectedComponent (G : Graph α β) :
    G.numComponentsB = Nat.card G.toSimpleGraph.ConnectedComponent :=
  G.natCard_quotient_isLink

/-- The rank of `A` is the number of vertices minus the number of components of Mathlib's
restriction of `G` to `A`, the graph with the vertices of `G` and the edges of `G` in `A`. -/
theorem rank_eq_ncard_sub_numComponents_restrict (G : Graph α β) (A : Set β) :
    G.rank A = G.vertexSet.ncard - (G.restrict A).numComponentsB :=
  rfl

/-- A graph has exactly one component when its simple graph is connected in Mathlib's sense. -/
theorem numComponents_eq_one_iff (G : Graph α β) :
    G.numComponentsB = 1 ↔ G.toSimpleGraph.Connected := by
  simp only [numComponents_eq_natCard_connectedComponent]
  rw [Nat.card_eq_one_iff_unique, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨h1, ⟨c⟩⟩
    refine ⟨fun u v => ?_, ?_⟩
    · exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
    · induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v => exact ⟨v⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.subsingleton_connectedComponent, inferInstance⟩

/-- A single vertex without edges is one component. -/
theorem numComponents_noEdge_singleton (v : α) : (noEdge {v} β).numComponentsB = 1 := by
  simp only [numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_noEdge, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Two vertices without edges are two components. -/
theorem numComponents_noEdge_pair : (noEdge {0, 1} ℕ : Graph ℕ ℕ).numComponentsB = 2 := by
  simp only [numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_noEdge, Nat.card_coe_set_eq, Set.ncard_pair Nat.zero_ne_one]

/-- Two vertices joined by an edge are one component. -/
theorem numComponents_banana_singleton : (banana 0 1 {0} : Graph ℕ ℕ).numComponentsB = 1 := by
  simp only [numComponents_eq_natCard_connectedComponent]
  rw [← restrict_self (banana 0 1 {0} : Graph ℕ ℕ)]
  exact natCard_connectedComponent_restrict_banana_of_nonempty 0 1 ⟨0, by simp⟩

/-- A vertex with any set of loops is one component. -/
theorem numComponents_bouquet (v : α) (F : Set β) : (bouquet v F).numComponentsB = 1 := by
  simp only [numComponents_eq_natCard_connectedComponent]
  rw [← restrict_self (bouquet v F)]
  exact natCard_connectedComponent_restrict_bouquet v F _

/-- The graph without vertices has no component. -/
theorem numComponents_bot : (⊥ : Graph α β).numComponentsB = 0 := by
  simp only [numComponents_eq_natCard_connectedComponent]
  have : IsEmpty (⊥ : Graph α β).vertexSet := by
    show IsEmpty (∅ : Set α)
    infer_instance
  exact Nat.card_of_isEmpty

/-- Infinitely many isolated vertices: the count is the default value `0`. -/
theorem numComponents_noEdge_univ : (noEdge (Set.univ : Set ℕ) ℕ).numComponentsB = 0 := by
  simp only [numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_noEdge, Nat.card_coe_set_eq, Set.ncard_univ]
  exact Nat.card_eq_zero_of_infinite

/-- A finite graph has at most as many components as vertices. -/
theorem numComponents_le_ncard (G : Graph α β) (h : G.vertexSet.Finite) :
    G.numComponentsB ≤ G.vertexSet.ncard := by
  have := h.to_subtype
  rw [← Nat.card_coe_set_eq, numComponents_eq_natCard_connectedComponent]
  exact G.natCard_connectedComponent_le

/-- Keeping more edges leaves at most as many components. -/
theorem numComponents_restrict_anti (G : Graph α β) (h : G.vertexSet.Finite) {A B : Set β}
    (hAB : A ⊆ B) : (G.restrict B).numComponentsB ≤ (G.restrict A).numComponentsB := by
  have := h.to_subtype
  simp only [numComponents_eq_natCard_connectedComponent]
  exact G.natCard_connectedComponent_restrict_le hAB

/-! ### Rank -/

/-- The graph with one vertex and one loop has rank `0`; so has every set of loops at one
vertex. -/
theorem rank_bouquet (v : α) (F A : Set β) : (bouquet v F).rank A = 0 := by
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_restrict_bouquet]
  simp

/-- The graph with two vertices and one edge between them has rank `1`. -/
theorem rank_banana_singleton : (banana 0 1 {0} : Graph ℕ ℕ).rank {0} = 1 := by
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_restrict_banana_of_nonempty 0 1 ⟨0, by simp⟩]
  show ({0, 1} : Set ℕ).ncard - 1 = 1
  rw [Set.ncard_pair Nat.zero_ne_one]

/-- Two vertices joined by edges: a set containing one of the edges has rank `1`. -/
theorem rank_banana_of_nonempty {u v : α} (huv : u ≠ v) {F A : Set β} (h : (F ∩ A).Nonempty) :
    (banana u v F).rank A = 1 := by
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_restrict_banana_of_nonempty u v h]
  show ({u, v} : Set α).ncard - 1 = 1
  rw [Set.ncard_pair huv]

/-- Two vertices joined by edges: a set containing none of the edges has rank `0`. -/
theorem rank_banana_of_empty {u v : α} (huv : u ≠ v) {F A : Set β} (h : F ∩ A = ∅) :
    (banana u v F).rank A = 0 := by
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_restrict_banana_of_empty huv h]
  show ({u, v} : Set α).ncard - 2 = 0
  rw [Set.ncard_pair huv]

/-- The empty set of edges of the graph with two vertices and one edge has rank `0`. -/
theorem rank_banana_empty : (banana 0 1 {0} : Graph ℕ ℕ).rank ∅ = 0 :=
  rank_banana_of_empty Nat.zero_ne_one (Set.inter_empty _)

/-- Elements that are not edges do not change the rank. -/
theorem rank_inter_edgeSet (G : Graph α β) (A : Set β) :
    G.rank (G.edgeSet ∩ A) = G.rank A := by
  simp only [rank_eq_ncard_sub_numComponents_restrict]
  rw [restrict_edgeSet_inter]

/-- The rank of a set of edges of a finite graph is at most its size. -/
theorem rank_le_ncard (G : Graph α β) (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    (A : Set β) : G.rank A ≤ (G.edgeSet ∩ A).ncard := by
  have := hV.to_subtype
  have : Finite (G.restrict A).vertexSet := hV.to_subtype
  have : Finite (G.restrict A).edgeSet := (hE.subset Set.inter_subset_left).to_subtype
  have h := (G.restrict A).natCard_vertexSet_le
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
  have h' : G.vertexSet.ncard ≤
      Nat.card (G.restrict A).toSimpleGraph.ConnectedComponent + (G.edgeSet ∩ A).ncard := h
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  omega

/-- The rank grows with the set of edges. -/
theorem rank_mono (G : Graph α β) (hV : G.vertexSet.Finite) {A B : Set β} (hAB : A ⊆ B) :
    G.rank A ≤ G.rank B := by
  have h := G.numComponents_restrict_anti hV hAB
  simp only [rank_eq_ncard_sub_numComponents_restrict]
  omega

/-- With infinitely many vertices the rank is the default value `0`. -/
theorem rank_of_infinite (G : Graph α β) (h : G.vertexSet.Infinite) (A : Set β) :
    G.rank A = 0 := by
  simp only [rank_eq_ncard_sub_numComponents_restrict]
  rw [h.ncard]
  exact Nat.zero_sub _

/-! ### Nullity -/

/-- The loop of the graph with one vertex and one loop has nullity `1`. -/
theorem nullity_bouquet_singleton : (bouquet 0 {0} : Graph ℕ ℕ).nullity {0} = 1 := by
  unfold nullity
  rw [rank_bouquet]
  simp

/-- The edge of the graph with two vertices and one edge has nullity `0`. -/
theorem nullity_banana_singleton : (banana 0 1 {0} : Graph ℕ ℕ).nullity {0} = 0 := by
  unfold nullity
  rw [rank_banana_singleton]
  simp

/-- Two parallel edges form a cycle: together they have rank `1` and nullity `1`. -/
theorem nullity_banana_pair : (banana 0 1 {0, 1} : Graph ℕ ℕ).nullity {0, 1} = 1 := by
  unfold nullity
  rw [rank_banana_of_nonempty Nat.zero_ne_one ⟨0, by simp⟩]
  have h : (banana 0 1 {0, 1} : Graph ℕ ℕ).edgeSet ∩ {0, 1} = {0, 1} := Set.inter_self _
  rw [h, Set.ncard_pair Nat.zero_ne_one]

/-- Elements that are not edges are not counted: a set of such elements has nullity `0`. -/
theorem nullity_noEdge : (noEdge {0} ℕ : Graph ℕ ℕ).nullity {5} = 0 := by
  unfold nullity
  have h : (noEdge {0} ℕ : Graph ℕ ℕ).edgeSet ∩ {5} = ∅ := Set.empty_inter _
  rw [h]
  simp

/-- Rank and nullity of a set of edges of a finite graph add up to its size. -/
theorem rank_add_nullity (G : Graph α β) (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite)
    (A : Set β) : G.rank A + G.nullity A = (G.edgeSet ∩ A).ncard := by
  have h := G.rank_le_ncard hV hE A
  unfold nullity
  omega

/-- In a graph without edges every set has rank `0`; in particular the edgeless graph on one
vertex has rank `0`. -/
theorem rank_noEdge (V : Set α) (A : Set β) : (noEdge V β).rank A = 0 := by
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_of_forall_loop, Nat.card_coe_set_eq]
  · exact Nat.sub_self _
  · rintro e x y ⟨-, h⟩
    exact h.elim

/-! ### Graphs given by edge lists -/

/-- In the multigraph of an edge list the rank of a set of edges is the number of vertices minus
the number of labels left after merging the labels of the vertices along these edges. -/
theorem rank_edgeList {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    (Code.toGraph es).rank (A : Set (Fin es.length)) = n - edgeListComponents es A := by
  simp only [rank_eq_ncard_sub_numComponents_restrict, numComponents_eq_natCard_connectedComponent]
  rw [natCard_connectedComponent_restrict_toGraph]
  congr 1
  show (Set.univ : Set (Fin n)).ncard = n
  rw [Set.ncard_univ, Nat.card_fin]

/-- In the multigraph of an edge list the nullity of a set of edges is its size minus its
rank. -/
theorem nullity_edgeList {n : ℕ} (es : List (Fin n × Fin n)) (A : Finset (Fin es.length)) :
    (Code.toGraph es).nullity (A : Set (Fin es.length)) =
      A.card - (n - edgeListComponents es A) := by
  unfold nullity
  rw [rank_edgeList]
  congr 1
  show (Set.univ ∩ (A : Set (Fin es.length))).ncard = A.card
  rw [Set.univ_inter, Set.ncard_coe_finset]

/-- In the triangle a set of edges has rank equal to its size, except that the whole triangle
has rank `2`. -/
theorem rank_triangle (A : Finset (Fin 3)) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).rank (A : Set (Fin 3)) = min A.card 2 := by
  rw [rank_edgeList]
  revert A
  decide

/-- In the triangle the only set of edges with a cycle is the whole triangle: it has nullity
`1`, and every other set of edges has nullity `0`. -/
theorem nullity_triangle (A : Finset (Fin 3)) :
    (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).nullity (A : Set (Fin 3)) =
      if A = Finset.univ then 1 else 0 := by
  rw [nullity_edgeList]
  revert A
  decide

/-- In a path every set of edges has rank equal to its size and nullity `0`. -/
theorem rank_nullity_path (A : Finset (Fin 3)) :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3)]).rank (A : Set (Fin 3)) = A.card ∧
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3)]).nullity (A : Set (Fin 3)) = 0 := by
  rw [rank_edgeList, nullity_edgeList]
  revert A
  decide

/-- The complete graph on four vertices minus an edge, a square with one diagonal, has rank `3`
and nullity `2`. -/
theorem rank_nullity_square_diagonal :
    (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).rank
        ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) = 3 ∧
      (Code.toGraph (n := 4) [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]).nullity
        ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) = 2 := by
  rw [rank_edgeList, nullity_edgeList]
  decide

/-- Two disjoint edges and an isolated vertex: the rank of the whole edge set is `2`, as there
are five vertices in three components. -/
theorem rank_two_disjoint_edges :
    (Code.toGraph (n := 5) [(0, 1), (2, 3)]).rank
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = 2 := by
  rw [rank_edgeList]
  decide

/-- The rank function of a plane dual: the triangle and the graph with two vertices joined by
three parallel edges are dual plane graphs, and the ranks `r` of the triangle and `r'` of its
dual satisfy `r' A = |A| - r E + r (E \ A)` for every set `A` of edges. -/
theorem rank_triangle_dual (A : Finset (Fin 3)) :
    (Code.toGraph (n := 2) [(0, 1), (0, 1), (0, 1)]).rank (A : Set (Fin 3)) +
        (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).rank
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
      A.card + (Code.toGraph (n := 3) [(0, 1), (1, 2), (2, 0)]).rank
        ((Finset.univ \ A : Finset (Fin 3)) : Set (Fin 3)) := by
  rw [rank_edgeList, rank_edgeList, rank_edgeList]
  revert A
  decide

/-- The rank function of a plane dual, for the loop and the bridge: with `r` the rank of the
graph with one bridge and `r'` that of the graph with one loop, `r' A = |A| - r E + r (E \ A)`
for every set `A` of edges. -/
theorem rank_loop_dual (A : Finset (Fin 1)) :
    (Code.toGraph (n := 1) [(0, 0)]).rank (A : Set (Fin 1)) +
        (Code.toGraph (n := 2) [(0, 1)]).rank ((Finset.univ : Finset (Fin 1)) : Set (Fin 1)) =
      A.card + (Code.toGraph (n := 2) [(0, 1)]).rank
        ((Finset.univ \ A : Finset (Fin 1)) : Set (Fin 1)) := by
  rw [rank_edgeList, rank_edgeList, rank_edgeList]
  revert A
  decide

/-! ### Forests and spanning trees -/

/-- Adding an edge to a set of edges leaves the rank unchanged when the two ends of the edge are
joined by a path of edges of the set, and raises it by one otherwise. -/
theorem rank_insert_of_isLink (G : Graph α β) (hV : V(G).Finite) (A : Set β) {e : β} {u v : α}
    (h : G.IsLink e u v) :
    ((G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ →
        G.rank (insert e A) = G.rank A) ∧
      (¬ (G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ →
        G.rank (insert e A) = G.rank A + 1) :=
  ⟨fun hr => rank_insert_of_reachable h hr, fun hr => rank_insert_of_not_reachable hV h hr⟩

/-- Removing an edge from a set of edges of a finite multigraph lowers the nullity by one when
the two ends of the edge are joined by a path of the other edges of the set, that is when the
edge closes a cycle in the set, and leaves it unchanged otherwise. -/
theorem nullity_eq_nullity_sdiff_add (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (A : Set β) {e : β} {u v : α} (heA : e ∈ A) (h : G.IsLink e u v) :
    ((G.restrict (A \ {e})).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ →
        G.nullity A = G.nullity (A \ {e}) + 1) ∧
      (¬ (G.restrict (A \ {e})).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ →
        G.nullity A = G.nullity (A \ {e})) := by
  have hins : insert e (A \ {e}) = A := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heA]
  have hcard : (E(G) ∩ A).ncard = (E(G) ∩ (A \ {e})).ncard + 1 := by
    have h1 : E(G) ∩ A = insert e (E(G) ∩ (A \ {e})) := by
      ext a
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ha, haA⟩
        by_cases hae : a = e
        · exact Or.inl hae
        · exact Or.inr ⟨ha, haA, hae⟩
      · rintro (rfl | ⟨ha, haA, -⟩)
        · exact ⟨h.edge_mem, heA⟩
        · exact ⟨ha, haA⟩
    rw [h1, Set.ncard_insert_of_notMem (fun h2 => h2.2.2 rfl)
      (hE.subset Set.inter_subset_left)]
  have hle := rank_le_ncard_edgeSet_inter hV hE (A \ {e})
  have hr1 := G.rank_insert_of_isLink hV (A \ {e}) h
  rw [hins] at hr1
  unfold nullity
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have := hr1.1 hr
    omega
  · have := hr1.2 hr
    omega

/-- A set of edges of a finite multigraph has nullity `0` exactly when it is a forest: no edge
of the set has its two ends joined by a path of the other edges of the set.  So a set that
contains a loop, two parallel edges or a longer cycle has positive nullity. -/
theorem nullity_eq_zero_iff (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) (A : Set β) :
    G.nullity A = 0 ↔ ∀ e ∈ A, ∀ (u v : α) (h : G.IsLink e u v),
      ¬ (G.restrict (A \ {e})).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ := by
  constructor
  · intro h0 e heA u v h hr
    have := (G.nullity_eq_nullity_sdiff_add hV hE A heA h).1 hr
    omega
  · intro hA
    induction hn : (E(G) ∩ A).ncard using Nat.strong_induction_on generalizing A with
    | _ n ih =>
      by_cases hne : (E(G) ∩ A).Nonempty
      · obtain ⟨e, heE, heA⟩ := hne
        obtain ⟨u, v, h⟩ := G.exists_isLink_of_mem_edgeSet heE
        rw [(G.nullity_eq_nullity_sdiff_add hV hE A heA h).2 (hA e heA u v h)]
        refine ih _ ?_ (A \ {e}) ?_ rfl
        · rw [← hn]
          refine Set.ncard_lt_ncard ⟨fun a ha => ⟨ha.1, ha.2.1⟩, fun hsub => ?_⟩
            (hE.subset Set.inter_subset_left)
          exact (hsub ⟨heE, heA⟩).2.2 rfl
        · intro e' he' u' v' h' hr
          refine hA e' he'.1 u' v' h' ?_
          refine reachable_toSimpleGraph_of_isLink_imp (fun f x y hf => ?_) _ _ _ _ hr
          rw [restrict_isLink] at hf ⊢
          exact ⟨⟨hf.1.1.1, hf.1.2⟩, hf.2⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        unfold nullity
        rw [hne, Set.ncard_empty, Nat.zero_sub]

/-- In a connected finite multigraph the sets of edges `A` with `r(A) = r(E)` and `n(A) = 0`,
which give the terms of the rank and nullity expansion of the Tutte polynomial that survive at
`x = y = 1`, are the spanning trees: the graph with all the vertices and the edges in `A` is
connected, and no edge of `A` closes a cycle in `A`. -/
theorem rank_eq_rank_edgeSet_and_nullity_eq_zero_iff (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) (hc : G.numComponentsB = 1) (A : Set β) :
    G.rank A = G.rank E(G) ∧ G.nullity A = 0 ↔
      (G.restrict A).numComponentsB = 1 ∧ ∀ e ∈ A, ∀ (u v : α) (h : G.IsLink e u v),
        ¬ (G.restrict (A \ {e})).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ := by
  rw [G.nullity_eq_zero_iff hV hE A]
  refine and_congr_left fun _ => ?_
  have h1 := numComponents_restrict_le_ncard hV A
  have h5 := numComponents_restrict_le_ncard hV E(G)
  rw [restrict_self] at h5
  rw [rank_edgeSet, rank_eq_sub_numComponents]
  omega

/-- A spanning tree of a finite multigraph has one edge less than the graph has vertices. -/
theorem ncard_add_one_eq_of_nullity_eq_zero (G : Graph α β) (hV : V(G).Finite)
    (hE : E(G).Finite) (A : Set β) (h1 : (G.restrict A).numComponentsB = 1)
    (h2 : G.nullity A = 0) : (E(G) ∩ A).ncard + 1 = V(G).ncard := by
  have h3 := numComponents_restrict_le_ncard hV A
  have h4 := rank_le_ncard_edgeSet_inter hV hE A
  have h5 := rank_eq_sub_numComponents G A
  unfold nullity at h2
  omega

end Graph
