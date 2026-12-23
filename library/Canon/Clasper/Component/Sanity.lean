/-
Tests of the definitions of the components of a clasper and of their constituents and edges.
-/
import Canon.Clasper.Component
import Canon.Clasper.Adjacent.Sanity
import Canon.Lemmas.Clasper.PieceComponents

/-!
# Tests for the components of a clasper

* A component is a connected subset of the surface, and a maximal one; it is determined by
  its surface; two components with a common point are equal, and every point of the surface
  lies in exactly one component.
* The decomposition: a constituent or an edge that meets a component lies in it; every
  constituent and every edge belongs to exactly one component; an edge belongs to a component
  exactly when a constituent at its end does, so adjacent constituents belong to the same
  components; a component is the union of its constituents and its edges, and it has a
  constituent.
* The surface and the pieces of a clasper form an admissible graph clasper exactly when every
  component has a disk-leaf.  A connected clasper has exactly one component, which is the
  whole clasper; a clasper has a component exactly when its surface is not empty, and the
  empty graph clasper has none.
* The components agree with those of claspers given by parametrised pieces with the same
  surface, and so do their constituents and edges.
* Examples in `ℝ × ℂ`: the strict tree clasper of degree one and the Y-tree have one component
  each, with all constituents and edges, and so has the Y-tree with its disc read as a box; the
  split pair has exactly two components, the disk-leaf with the first leaf and the first edge,
  and the other two leaves with the second edge.
-/

namespace Clasper

open scoped Manifold ContDiff

namespace BoxedClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {G : BoxedClasper o γ}

/-! ### Components as subsets of the surface -/

/-- A component lies in the surface of the clasper. -/
theorem Component.carrier_subset (K : G.Component) : K.carrier ⊆ G.carrier := by
  obtain ⟨x, -, h⟩ := K.exists_eq_connectedComponentIn
  rw [h]
  exact connectedComponentIn_subset _ _

/-- A component is connected, and in particular not empty. -/
theorem Component.isConnected (K : G.Component) : IsConnected K.carrier := by
  obtain ⟨x, hx, h⟩ := K.exists_eq_connectedComponentIn
  rw [h]
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A component is the connected component in the surface of each of its points. -/
theorem Component.eq_connectedComponentIn (K : G.Component) {y : M} (hy : y ∈ K.carrier) :
    K.carrier = connectedComponentIn G.carrier y := by
  obtain ⟨x, -, h⟩ := K.exists_eq_connectedComponentIn
  rw [h] at hy ⊢
  exact connectedComponentIn_eq hy

/-- A component is determined by its underlying surface: two components with the same surface
have the same constituents and the same edges. -/
theorem Component.eq_of_carrier_eq {K K' : G.Component} (h : K.carrier = K'.carrier) :
    K = K' := by
  obtain ⟨s, C, F, hs, hC, hF⟩ := K
  obtain ⟨s', C', F', hs', hC', hF'⟩ := K'
  obtain rfl : s = s' := h
  obtain rfl : C = C' := Set.ext fun c => (hC c).trans (hC' c).symm
  obtain rfl : F = F' := Set.ext fun e => (hF e).trans (hF' e).symm
  rfl

/-- Two components with a common point are equal. -/
theorem Component.eq_of_mem {K K' : G.Component} {y : M} (hy : y ∈ K.carrier)
    (hy' : y ∈ K'.carrier) : K = K' :=
  Component.eq_of_carrier_eq
    ((K.eq_connectedComponentIn hy).trans (K'.eq_connectedComponentIn hy').symm)

/-- A component is a maximal connected subset of the surface: a connected subset of the surface
that meets a component lies in it. -/
theorem Component.subset_of_isPreconnected (K : G.Component) {s : Set M}
    (hs : IsPreconnected s) (hsub : s ⊆ G.carrier) (hne : (s ∩ K.carrier).Nonempty) :
    s ⊆ K.carrier := by
  obtain ⟨y, hys, hyK⟩ := hne
  rw [K.eq_connectedComponentIn hyK]
  exact hs.subset_connectedComponentIn hys hsub

/-- The connected component of a point of the surface underlies a component. -/
theorem exists_component_carrier_eq {s : Set M}
    (h : ∃ x ∈ G.carrier, s = connectedComponentIn G.carrier x) :
    ∃ K : G.Component, K.carrier = s :=
  ⟨⟨s, {c | G.constituent c ⊆ s}, {e | G.edge e ⊆ s}, h, fun _ => Iff.rfl, fun _ => Iff.rfl⟩,
    rfl⟩

/-- Every point of the surface lies in exactly one component. -/
theorem existsUnique_component_mem {x : M} (hx : x ∈ G.carrier) :
    ∃! K : G.Component, x ∈ K.carrier := by
  obtain ⟨K, hK⟩ := exists_component_carrier_eq (G := G) ⟨x, hx, rfl⟩
  have hxK : x ∈ K.carrier := hK ▸ mem_connectedComponentIn hx
  exact ⟨K, hxK, fun _ hK' => Component.eq_of_mem hK' hxK⟩

/-- The subsets of the surface that underlie components are the connected components of its
points. -/
theorem exists_component_carrier_eq_iff (G : BoxedClasper o γ) (s : Set M) :
    (∃ K : G.Component, K.carrier = s) ↔ ∃ x ∈ G.carrier, s = connectedComponentIn G.carrier x :=
  ⟨fun ⟨K, hK⟩ => hK ▸ K.exists_eq_connectedComponentIn, exists_component_carrier_eq⟩

/-! ### The decomposition of a component -/

/-- The constituents of a clasper are connected. -/
theorem isPreconnected_constituent (G : BoxedClasper o γ)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    IsPreconnected (G.constituent c) := by
  rcases c with l | d | v
  · exact G.isPreconnected_leaf l
  · exact G.isPreconnected_diskLeaf d
  · exact G.isPreconnected_node v

/-- The constituents of a clasper lie on its surface. -/
theorem constituent_subset_carrier (G : BoxedClasper o γ)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    G.constituent c ⊆ G.carrier := by
  rcases c with l | d | v
  · exact G.leaf_subset_carrier l
  · exact G.diskLeaf_subset_carrier d
  · exact G.node_subset_carrier v

/-- The constituents of a clasper are not empty. -/
theorem constituent_nonempty (G : BoxedClasper o γ)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    (G.constituent c).Nonempty := by
  rcases c with l | d | v
  · exact G.leaf_nonempty l
  · exact G.diskLeaf_nonempty d
  · exact G.node_nonempty v

/-- Every edge of a clasper is incident to a constituent. -/
theorem exists_edge_inter_constituent_nonempty (G : BoxedClasper o γ) (e : Fin G.numEdges) :
    ∃ c, (G.edge e ∩ G.constituent c).Nonempty := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  exact ⟨_, (h.edge_inter_nonempty_iff_exists e _).2 ⟨false, rfl⟩⟩

/-- A constituent belongs to a component as soon as it meets it. -/
theorem Component.mem_constituents_iff (K : G.Component)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    c ∈ K.constituents ↔ (G.constituent c ∩ K.carrier).Nonempty := by
  rw [K.mem_constituents c]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := G.constituent_nonempty c
    exact ⟨x, hx, h hx⟩
  · exact K.subset_of_isPreconnected (G.isPreconnected_constituent c)
      (G.constituent_subset_carrier c)

/-- An edge belongs to a component as soon as it meets it. -/
theorem Component.mem_edges_iff (K : G.Component) (e : Fin G.numEdges) :
    e ∈ K.edges ↔ (G.edge e ∩ K.carrier).Nonempty := by
  rw [K.mem_edges e]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := G.edge_nonempty e
    exact ⟨x, hx, h hx⟩
  · exact K.subset_of_isPreconnected (G.isPreconnected_edge e) (G.edge_subset_carrier e)

/-- The leaves, the disk-leaves and the nodes of a component are those that lie in it. -/
theorem Component.mem_constituents_apply (K : G.Component) (l : Fin G.numLeaves)
    (d : Fin G.numDiskLeaves) (v : Fin G.numNodes) :
    (Sum.inl l ∈ K.constituents ↔ G.leaf l ⊆ K.carrier) ∧
      (Sum.inr (Sum.inl d) ∈ K.constituents ↔ G.diskLeaf d ⊆ K.carrier) ∧
        (Sum.inr (Sum.inr v) ∈ K.constituents ↔ G.node v ⊆ K.carrier) :=
  ⟨K.mem_constituents _, K.mem_constituents _, K.mem_constituents _⟩

/-- Every constituent belongs to exactly one component. -/
theorem existsUnique_component_constituent (G : BoxedClasper o γ)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :
    ∃! K : G.Component, c ∈ K.constituents := by
  obtain ⟨x, hx⟩ := G.constituent_nonempty c
  obtain ⟨K, hK, hu⟩ := existsUnique_component_mem (G.constituent_subset_carrier c hx)
  exact ⟨K, (K.mem_constituents_iff c).2 ⟨x, hx, hK⟩,
    fun K' hK' => hu K' ((K'.mem_constituents c).1 hK' hx)⟩

/-- Every edge belongs to exactly one component. -/
theorem existsUnique_component_edge (G : BoxedClasper o γ) (e : Fin G.numEdges) :
    ∃! K : G.Component, e ∈ K.edges := by
  obtain ⟨x, hx⟩ := G.edge_nonempty e
  obtain ⟨K, hK, hu⟩ := existsUnique_component_mem (G.edge_subset_carrier e hx)
  exact ⟨K, (K.mem_edges_iff e).2 ⟨x, hx, hK⟩,
    fun K' hK' => hu K' ((K'.mem_edges e).1 hK' hx)⟩

/-- An edge belongs to a component exactly when a constituent to which it is incident does. -/
theorem Component.mem_edges_iff_of_inter (K : G.Component) {e : Fin G.numEdges}
    {c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes}
    (h : (G.edge e ∩ G.constituent c).Nonempty) : e ∈ K.edges ↔ c ∈ K.constituents := by
  obtain ⟨x, hxe, hxc⟩ := h
  exact ⟨fun he => (K.mem_constituents_iff c).2 ⟨x, hxc, (K.mem_edges e).1 he hxe⟩,
    fun hc => (K.mem_edges_iff e).2 ⟨x, hxe, (K.mem_constituents c).1 hc hxc⟩⟩

/-- Adjacent constituents belong to the same components. -/
theorem Component.mem_constituents_iff_of_adjacent (K : G.Component)
    {P Q : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} (h : G.Adjacent P Q) :
    P ∈ K.constituents ↔ Q ∈ K.constituents := by
  obtain ⟨e, hP, hQ⟩ := h
  exact (K.mem_edges_iff_of_inter hP).symm.trans (K.mem_edges_iff_of_inter hQ)

/-- A component is the union of its constituents and its edges. -/
theorem Component.carrier_eq_union (K : G.Component) :
    K.carrier = (⋃ c ∈ K.constituents, G.constituent c) ∪ ⋃ e ∈ K.edges, G.edge e := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases K.carrier_subset hx with ((h | h) | h) | h
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 h
      exact Or.inl (Set.mem_biUnion (x := Sum.inl l)
        ((K.mem_constituents_iff _).2 ⟨x, hl, hx⟩) hl)
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.1 h
      exact Or.inl (Set.mem_biUnion (x := Sum.inr (Sum.inl d))
        ((K.mem_constituents_iff _).2 ⟨x, hd, hx⟩) hd)
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.1 h
      exact Or.inl (Set.mem_biUnion (x := Sum.inr (Sum.inr v))
        ((K.mem_constituents_iff _).2 ⟨x, hv, hx⟩) hv)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.1 h
      exact Or.inr (Set.mem_biUnion ((K.mem_edges_iff e).2 ⟨x, he, hx⟩) he)
  · rintro x (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      exact (K.mem_constituents c).1 hc hxc
    · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hx
      exact (K.mem_edges e).1 he hxe

/-- Every component has a constituent. -/
theorem Component.exists_mem_constituents (K : G.Component) : ∃ c, c ∈ K.constituents := by
  obtain ⟨x, hx⟩ := K.isConnected.nonempty
  rw [K.carrier_eq_union] at hx
  rcases hx with hx | hx
  · obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨c, hc⟩
  · obtain ⟨e, he, -⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨c, hc⟩ := G.exists_edge_inter_constituent_nonempty e
    exact ⟨c, (K.mem_edges_iff_of_inter hc).1 he⟩

/-! ### Admissible, connected and empty claspers -/

/-- The surface and the pieces of a clasper form an admissible graph clasper exactly when every
component of the clasper has a disk-leaf. -/
theorem isAdmissible_iff_forall_component (G : BoxedClasper o γ) :
    G.IsAdmissible ↔ ∀ K : G.Component, ∃ d, Sum.inr (Sum.inl d) ∈ K.constituents := by
  constructor
  · intro h K
    obtain ⟨x, hx, hK⟩ := K.exists_eq_connectedComponentIn
    obtain ⟨d, hd⟩ := h x hx
    refine ⟨d, (K.mem_constituents _).2 ?_⟩
    rw [hK]
    exact hd
  · intro h x hx
    obtain ⟨K, hK⟩ := exists_component_carrier_eq (G := G) ⟨x, hx, rfl⟩
    obtain ⟨d, hd⟩ := h K
    exact ⟨d, hK ▸ (K.mem_constituents _).1 hd⟩

/-- The one component of a connected clasper is the whole clasper: its surface is the
whole surface, and it has all the constituents and all the edges. -/
theorem Component.eq_of_isConnected (hc : IsConnected G.carrier) (K : G.Component) :
    K.carrier = G.carrier ∧ K.constituents = Set.univ ∧ K.edges = Set.univ := by
  obtain ⟨x, hx, hK⟩ := K.exists_eq_connectedComponentIn
  have h1 : K.carrier = G.carrier := by
    rw [hK, hc.isPreconnected.connectedComponentIn hx]
  refine ⟨h1, Set.eq_univ_of_forall fun c => ?_, Set.eq_univ_of_forall fun e => ?_⟩
  · rw [K.mem_constituents c, h1]
    exact G.constituent_subset_carrier c
  · rw [K.mem_edges e, h1]
    exact G.edge_subset_carrier e

/-- A clasper has a component exactly when its surface is not empty. -/
theorem nonempty_component_iff (G : BoxedClasper o γ) :
    Nonempty G.Component ↔ G.carrier.Nonempty :=
  ⟨fun ⟨K⟩ => K.isConnected.nonempty.mono K.carrier_subset,
    fun ⟨x, hx⟩ => (exists_component_carrier_eq (G := G) ⟨x, hx, rfl⟩).nonempty⟩

/-- A connected clasper has exactly one component. -/
theorem nonempty_unique_component_of_isConnected (hc : IsConnected G.carrier) :
    Nonempty (Unique G.Component) := by
  obtain ⟨K⟩ := (nonempty_component_iff G).2 hc.nonempty
  exact ⟨⟨⟨K⟩, fun K' => Component.eq_of_carrier_eq
    ((K'.eq_of_isConnected hc).1.trans (K.eq_of_isConnected hc).1.symm)⟩⟩

/-- The graph clasper without constituents has no component. -/
theorem isEmpty_component_emptyClasper :
    IsEmpty (GraphClasper.emptyClasper o γ).toBoxedClasper.Component :=
  ⟨fun K => by
    have h : (GraphClasper.emptyClasper o γ).carrier.Nonempty :=
      (nonempty_component_iff (GraphClasper.emptyClasper o γ).toBoxedClasper).1 ⟨K⟩
    rw [GraphClasper.carrier_emptyClasper] at h
    exact Set.not_nonempty_empty h⟩

/-! ### Link with the claspers given by parametrised pieces -/

/-- Link with the components of claspers given by parametrised pieces, boxes allowed: when the
surfaces are the same set, the components have the same underlying sets. -/
theorem exists_component_carrier_eq_iff_clasper [IsManifold I ∞ M] {L : LinkPattern I M}
    {γ' : L.Link} (G' : Clasper γ') (G : BoxedClasper o (Set.range γ'.toFun))
    (h : G.carrier = G'.surface) (s : Set M) :
    (∃ K : G.Component, K.carrier = s) ↔ ∃ K' : G'.Component, K'.carrier = s := by
  rw [exists_component_carrier_eq_iff, h]
  exact ⟨fun hs => ⟨⟨s, hs⟩, rfl⟩, fun ⟨K', hK'⟩ => hK' ▸ K'.exists_eq⟩

/-- Link with the constituents and the edges of the components of claspers given by
parametrised pieces: for components with the same underlying set, a constituent or an edge of
the clasper that is, as a set, a constituent or an edge of the other clasper belongs to
the one component exactly when it belongs to the other. -/
theorem Component.mem_iff_clasper [IsManifold I ∞ M] {L : LinkPattern I M} {γ' : L.Link}
    {G' : Clasper γ'} {G : BoxedClasper o (Set.range γ'.toFun)} (K : G.Component)
    (K' : G'.Component) (hK : K.carrier = K'.carrier) :
    (∀ c c', G.constituent c = Set.range (G'.piece c') →
        (c ∈ K.constituents ↔ c' ∈ K'.constituents)) ∧
      ∀ e e', G.edge e = Set.range (G'.band e').toFun → (e ∈ K.edges ↔ e' ∈ K'.edges) := by
  refine ⟨fun c c' hc => ?_, fun e e' he => ?_⟩
  · rw [K.mem_constituents c, hc, hK]
    exact Iff.rfl
  · rw [K.mem_edges e, he, hK]
    exact Iff.rfl

end General

/-! ### Examples in `ℝ × ℂ` -/

/-- The strict tree clasper of degree one has a component. -/
theorem nonempty_component_stdTree : Nonempty stdTree.toBoxedClasper.Component :=
  (nonempty_component_iff stdTree.toBoxedClasper).2 isConnected_stdTree_carrier.nonempty

/-- The surface of a component of the strict tree clasper of degree one is the whole surface:
the clasper is its own component. -/
theorem component_stdTree_carrier (K : stdTree.toBoxedClasper.Component) :
    K.carrier = stdTree.carrier :=
  (K.eq_of_isConnected (G := stdTree.toBoxedClasper) isConnected_stdTree_carrier).1

/-- A component of the strict tree clasper of degree one has both disk-leaves. -/
theorem component_stdTree_constituents (K : stdTree.toBoxedClasper.Component) :
    K.constituents = Set.univ :=
  (K.eq_of_isConnected (G := stdTree.toBoxedClasper) isConnected_stdTree_carrier).2.1

/-- A component of the strict tree clasper of degree one has the edge. -/
theorem component_stdTree_edges (K : stdTree.toBoxedClasper.Component) : K.edges = Set.univ :=
  (K.eq_of_isConnected (G := stdTree.toBoxedClasper) isConnected_stdTree_carrier).2.2

/-- The Y-tree, a strict tree clasper, has exactly one component, with the node, the three
disk-leaves and the three edges. -/
theorem component_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    Nonempty (Unique (yTree γ hn hd).toBoxedClasper.Component) ∧
      ∀ K : (yTree γ hn hd).toBoxedClasper.Component,
        K.carrier = (yTree γ hn hd).carrier ∧ K.constituents = Set.univ ∧ K.edges = Set.univ :=
  ⟨nonempty_unique_component_of_isConnected (G := (yTree γ hn hd).toBoxedClasper)
      (isConnected_yTree_carrier (hn := hn) (hd := hd)),
    fun K => K.eq_of_isConnected (G := (yTree γ hn hd).toBoxedClasper)
      (isConnected_yTree_carrier (hn := hn) (hd := hd))⟩

/-- The Y-tree with its disc read as a box has exactly one component, with the box, the three
disk-leaves and the three edges. -/
theorem component_yBox (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (k : Fin 3) :
    Nonempty (Unique (yBox γ hn hd k).Component) ∧
      ∀ K : (yBox γ hn hd k).Component,
        K.carrier = (yTree γ hn hd).carrier ∧ K.constituents = Set.univ ∧ K.edges = Set.univ :=
  ⟨nonempty_unique_component_of_isConnected (G := yBox γ hn hd k)
      (isConnected_yTree_carrier (hn := hn) (hd := hd)),
    fun K => K.eq_of_isConnected (G := yBox γ hn hd k)
      (isConnected_yTree_carrier (hn := hn) (hd := hd))⟩

/-- The split pair has exactly two components: the disk-leaf with the leaf at the other end of
its edge and that edge, and the other two leaves with the edge between them. -/
theorem component_splitPair :
    ∃ K K' : splitPair.toBoxedClasper.Component, K ≠ K' ∧
      (∀ K'' : splitPair.toBoxedClasper.Component, K'' = K ∨ K'' = K') ∧
      K.constituents = {Sum.inr (Sum.inl (0 : Fin 1)), Sum.inl (0 : Fin 3)} ∧
      K.edges = {(0 : Fin 2)} ∧
      K'.constituents = {Sum.inl (1 : Fin 3), Sum.inl (2 : Fin 3)} ∧
      K'.edges = {(1 : Fin 2)} := by
  -- the incidences of the two edges
  have key0 : (∃ b, endConstituent (splitEnds.symm ((0 : Fin 2), b)) =
      (Sum.inr (Sum.inl (0 : Fin 1)) : Fin 3 ⊕ Fin 1 ⊕ Fin 0)) ∧
        ∃ b, endConstituent (splitEnds.symm ((0 : Fin 2), b)) =
          (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 1 ⊕ Fin 0) := by
    decide
  have key1 : (∃ b, endConstituent (splitEnds.symm ((1 : Fin 2), b)) =
      (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 1 ⊕ Fin 0)) ∧
        ∃ b, endConstituent (splitEnds.symm ((1 : Fin 2), b)) =
          (Sum.inl (2 : Fin 3) : Fin 3 ⊕ Fin 1 ⊕ Fin 0) := by
    decide
  have hA0 : splitPair.toBoxedClasper.ConnectedBy (0 : Fin 2) (Sum.inr (Sum.inl (0 : Fin 1)))
      (Sum.inl (0 : Fin 3)) := (connectedBy_hexLatticeClasper_iff _ _ _).2 key0
  have hA1 : splitPair.toBoxedClasper.ConnectedBy (1 : Fin 2) (Sum.inl (1 : Fin 3))
      (Sum.inl (2 : Fin 3)) := (connectedBy_hexLatticeClasper_iff _ _ _).2 key1
  have all : ∀ c : Fin 3 ⊕ Fin 1 ⊕ Fin 0, c = Sum.inr (Sum.inl 0) ∨ c = Sum.inl 0 ∨
      c = Sum.inl 1 ∨ c = Sum.inl 2 := by
    decide
  have alle : ∀ e : Fin 2, e = 0 ∨ e = 1 := by decide
  have hc1 : ∀ c : Fin 3 ⊕ Fin 1 ⊕ Fin 0, c = Sum.inl 1 ∨ c = Sum.inl 2 →
      ¬ (c = Sum.inr (Sum.inl 0) ∨ c = Sum.inl 0) := by
    decide
  have hc2 : ∀ c : Fin 3 ⊕ Fin 1 ⊕ Fin 0, c = Sum.inr (Sum.inl 0) ∨ c = Sum.inl 0 →
      ¬ (c = Sum.inl 1 ∨ c = Sum.inl 2) := by
    decide
  have he01 : (0 : Fin 2) ≠ 1 := by decide
  have uniq : ∀ {K₁ K₂ : splitPair.toBoxedClasper.Component} {c}, c ∈ K₁.constituents →
      c ∈ K₂.constituents → K₁ = K₂ :=
    fun h1 h2 => (existsUnique_component_constituent splitPair.toBoxedClasper _).unique h1 h2
  -- a component without a disk-leaf, and the component of the disk-leaf
  obtain ⟨K', hK'⟩ := not_forall.1
    (mt (isAdmissible_iff_forall_component splitPair.toBoxedClasper).2
      not_isAdmissible_splitPair)
  obtain ⟨K, hK, -⟩ :=
    existsUnique_component_constituent splitPair.toBoxedClasper (Sum.inr (Sum.inl (0 : Fin 1)))
  have hD' : Sum.inr (Sum.inl (0 : Fin 1)) ∉ K'.constituents := fun h => hK' ⟨(0 : Fin 1), h⟩
  have hL0 : Sum.inl (0 : Fin 3) ∈ K.constituents :=
    (K.mem_constituents_iff_of_adjacent ⟨_, hA0⟩).1 hK
  have hL0' : Sum.inl (0 : Fin 3) ∉ K'.constituents := fun h =>
    hD' ((K'.mem_constituents_iff_of_adjacent ⟨_, hA0⟩).2 h)
  have h12 : Sum.inl (1 : Fin 3) ∈ K'.constituents ∧ Sum.inl (2 : Fin 3) ∈ K'.constituents := by
    obtain ⟨c, hc⟩ := K'.exists_mem_constituents
    rcases all c with rfl | rfl | rfl | rfl
    · exact absurd hc hD'
    · exact absurd hc hL0'
    · exact ⟨hc, (K'.mem_constituents_iff_of_adjacent ⟨_, hA1⟩).1 hc⟩
    · exact ⟨(K'.mem_constituents_iff_of_adjacent ⟨_, hA1⟩).2 hc, hc⟩
  have hne : K ≠ K' := fun h => hD' (h ▸ hK)
  have hL1 : Sum.inl (1 : Fin 3) ∉ K.constituents := fun h => hne (uniq h h12.1)
  have hL2 : Sum.inl (2 : Fin 3) ∉ K.constituents := fun h => hne (uniq h h12.2)
  refine ⟨K, K', hne, fun K'' => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := K''.exists_mem_constituents
    rcases all c with rfl | rfl | rfl | rfl
    · exact Or.inl (uniq hc hK)
    · exact Or.inl (uniq hc hL0)
    · exact Or.inr (uniq hc h12.1)
    · exact Or.inr (uniq hc h12.2)
  · ext c
    rcases all c with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun _ => hK⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => hL0⟩
    · exact ⟨fun h => absurd h hL1, fun h => absurd h (hc1 _ (Or.inl rfl))⟩
    · exact ⟨fun h => absurd h hL2, fun h => absurd h (hc1 _ (Or.inr rfl))⟩
  · ext e
    rcases alle e with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => (K.mem_edges_iff_of_inter hA0.1).2 hK⟩
    · exact ⟨fun h => absurd ((K.mem_edges_iff_of_inter hA1.1).1 h) hL1,
        fun h => absurd h he01.symm⟩
  · ext c
    rcases all c with rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h hD', fun h => absurd h (hc2 _ (Or.inl rfl))⟩
    · exact ⟨fun h => absurd h hL0', fun h => absurd h (hc2 _ (Or.inr rfl))⟩
    · exact ⟨fun _ => Or.inl rfl, fun _ => h12.1⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => h12.2⟩
  · ext e
    rcases alle e with rfl | rfl
    · exact ⟨fun h => absurd ((K'.mem_edges_iff_of_inter hA0.1).1 h) hD',
        fun h => absurd h he01⟩
    · exact ⟨fun _ => rfl, fun _ => (K'.mem_edges_iff_of_inter hA1.1).2 h12.1⟩

end BoxedClasper

end Clasper
