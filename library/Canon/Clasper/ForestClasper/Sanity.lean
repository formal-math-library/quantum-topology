/-
Tests for forest claspers, for their degree, and for the sets of simple strict forest claspers of
a given degree.
-/
import Canon.Clasper.ForestClasper
import Canon.Lemmas.Clasper.Forest
import Canon.Lemmas.Clasper.PieceComponents
import Canon.Clasper.TreeClasper.Sanity

/-!
# Tests for forest claspers

* The type `Clasper.ForestClasper`: the surface of a forest clasper is the union of the surfaces
  of its components, which, in a Hausdorff manifold, are the connected components of the surface;
  so the graph clasper determines the components up to their numbering and that of their pieces,
  and it is a tree clasper exactly when there is one component.  The pieces of a graph clasper
  are distinct sets, and a forest clasper has as many leaves, disk-leaves, nodes and edges as
  its components have together.  Examples: the forest clasper without components, the forest
  clasper of a tree clasper, two stacked edges.  The hexagonal ring underlies no forest clasper.
* Admissible, strict and simple forest claspers: agreement with the properties of the underlying
  graph clasper; forest claspers with two components of which only one is admissible, strict or
  simple; a simple forest clasper made of an edge and a Y-tree.
* The degree: the degree of a tree clasper is that of `Clasper.GraphClasper.degree`, which
  `C_k`-moves use, and a strict tree clasper of degree `k` has `k + 1` disk-leaves; the degree of
  a forest clasper is the least degree of a component, it is `⊤` exactly when there is no
  component, and an edge under a Y-tree has degree `1`.  The degrees do not depend on the
  numbering of the components and of their pieces.
* The sets `F_k`: they contain the forest clasper without components, the forest clasper of a
  tree clasper exactly when it is simple of degree `k`, and two stacked edges for `k = 1` only;
  a forest clasper with a component lies in at most one of them and has that degree; a member
  with `p` components has `(k + 1) p` disk-leaves, `(k - 1) p` nodes and no leaves; a simple
  edge under a simple Y-tree lies in none of them; membership does not depend on the numbering;
  simple `C_k`-moves are surgeries on the one-component members of `F_k`.
-/

namespace Clasper

open Set
open scoped Manifold ContDiff

/-! ### The pieces of a graph clasper are distinct -/

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Different leaves of a graph clasper are different sets. -/
theorem injective_leaf (G : GraphClasper o γ) : Function.Injective G.leaf := by
  intro l l' h
  by_contra hne
  obtain ⟨x, hx⟩ := G.leaf_nonempty l
  exact Set.disjoint_left.1 (G.disjoint_constituents.1 l l' hne) hx (h ▸ hx)

/-- Different disk-leaves of a graph clasper are different sets. -/
theorem injective_diskLeaf (G : GraphClasper o γ) : Function.Injective G.diskLeaf := by
  intro d d' h
  by_contra hne
  obtain ⟨x, hx⟩ := G.diskLeaf_nonempty d
  exact Set.disjoint_left.1 (G.disjoint_constituents.2.1 d d' hne) hx (h ▸ hx)

/-- Different nodes of a graph clasper are different sets. -/
theorem injective_node (G : GraphClasper o γ) : Function.Injective G.node := by
  intro v v' h
  by_contra hne
  obtain ⟨x, hx⟩ := G.node_nonempty v
  exact Set.disjoint_left.1 (G.disjoint_constituents.2.2.1 v v' hne) hx (h ▸ hx)

/-- Different edges of a graph clasper are disjoint. -/
theorem disjoint_edge (G : GraphClasper o γ) {e e' : Fin G.numEdges} (h : e ≠ e') :
    Disjoint (G.edge e) (G.edge e') := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  rw [Set.disjoint_left]
  intro y hy hy'
  have h6 := hA.2.2.2.2.2.1 (ends.symm (e, false))
  rw [Equiv.apply_symm_apply] at h6
  rw [h6] at hy
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hy
  exact hA.band_notMem_edge (ends.symm (e, false)) hq
    (by rw [Equiv.apply_symm_apply]; exact fun h' => h h'.symm) hy'

/-- Different edges of a graph clasper are different sets. -/
theorem injective_edge (G : GraphClasper o γ) : Function.Injective G.edge := by
  intro e e' h
  by_contra hne
  obtain ⟨x, hx⟩ := G.edge_nonempty e
  exact Set.disjoint_left.1 (G.disjoint_edge hne) hx (h ▸ hx)

end GraphClasper

/-! ### The type of forest claspers -/

namespace ForestClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The surface of a forest clasper is the union of the surfaces of its components. -/
theorem carrier_eq_iUnion (F : ForestClasper o γ) : F.carrier = ⋃ i, (F.tree i).carrier := by
  simp only [GraphClasper.carrier]
  rw [iUnion_eq_of_range_eq F.range_leaf, iUnion_eq_of_range_eq F.range_diskLeaf,
    iUnion_eq_of_range_eq F.range_node, iUnion_eq_of_range_eq F.range_edge]
  simp only [iUnion_union_distrib]

/-- The surface of a component of a forest clasper lies in the surface of the forest clasper. -/
theorem carrier_tree_subset (F : ForestClasper o γ) (i : Fin F.numTrees) :
    (F.tree i).carrier ⊆ F.carrier := by
  rw [F.carrier_eq_iUnion]
  exact subset_iUnion (fun i => (F.tree i).carrier) i

/-- Different components of a forest clasper have different surfaces. -/
theorem carrier_tree_injective (F : ForestClasper o γ) :
    Function.Injective fun i => (F.tree i).carrier := by
  intro i j hij
  by_contra hne
  have hd : Disjoint (F.tree i).carrier (F.tree j).carrier := F.pairwise_disjoint hne
  rw [show (F.tree i).carrier = (F.tree j).carrier from hij] at hd
  exact (F.tree j).isTree.1.nonempty.ne_empty (disjoint_self.1 hd)

/-- The components of a forest clasper are the connected components of its surface: in a
Hausdorff manifold, the connected component of the surface through a point of a component is the
surface of that component. -/
theorem connectedComponentIn_eq [T2Space M] (F : ForestClasper o γ) (i : Fin F.numTrees) {x : M}
    (hx : x ∈ (F.tree i).carrier) :
    connectedComponentIn F.carrier x = (F.tree i).carrier := by
  apply Subset.antisymm
  · have hA : IsClosed (F.tree i).carrier := (F.tree i).toGraphClasper.isCompact_carrier.isClosed
    have hB : IsClosed (⋃ j, ⋃ (_ : j ≠ i), (F.tree j).carrier) :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
        (F.tree j).toGraphClasper.isCompact_carrier.isClosed
    have hcov : connectedComponentIn F.carrier x ⊆
        (F.tree i).carrier ∪ ⋃ j, ⋃ (_ : j ≠ i), (F.tree j).carrier := by
      intro y hy
      have hy' := connectedComponentIn_subset _ _ hy
      rw [F.carrier_eq_iUnion] at hy'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    intro y hy
    by_contra hyA
    have hyB := (hcov hy).resolve_left hyA
    obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
      hA hB hcov ⟨x, mem_connectedComponentIn (F.carrier_tree_subset i hx), hx⟩ ⟨y, hy, hyB⟩
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hzB
    exact disjoint_left.1 (F.pairwise_disjoint hji) hj hzA
  · exact (F.tree i).isTree.1.isPreconnected.subset_connectedComponentIn hx
      (F.carrier_tree_subset i)

/-- In a Hausdorff manifold, the surfaces of the components of a forest clasper are exactly the
connected components of its surface. -/
theorem range_carrier_tree [T2Space M] (F : ForestClasper o γ) :
    range (fun i => (F.tree i).carrier) = connectedComponentIn F.carrier '' F.carrier := by
  ext s
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := (F.tree i).isTree.1.nonempty
    exact ⟨x, F.carrier_tree_subset i hx, F.connectedComponentIn_eq i hx⟩
  · rintro ⟨x, hx, rfl⟩
    rw [F.carrier_eq_iUnion] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (F.connectedComponentIn_eq i hi).symm⟩

/-- In a Hausdorff manifold the graph clasper determines the components of a forest clasper up
to their numbering: two forest claspers on the same graph clasper have the same number of
components, with the same surfaces. -/
theorem numTrees_eq_of_toGraphClasper_eq [T2Space M] {F F' : ForestClasper o γ}
    (h : F.toGraphClasper = F'.toGraphClasper) :
    F.numTrees = F'.numTrees ∧
      range (fun i => (F.tree i).carrier) = range fun i => (F'.tree i).carrier := by
  have h1 := F.range_carrier_tree
  rw [h, ← F'.range_carrier_tree] at h1
  refine ⟨?_, h1⟩
  have h2 := congrArg Set.ncard h1
  rwa [← image_univ, ← image_univ, ncard_image_of_injective _ F.carrier_tree_injective,
    ncard_image_of_injective _ F'.carrier_tree_injective, ncard_univ, ncard_univ, Nat.card_fin,
    Nat.card_fin] at h2

/-- The constituents and the edges of a component of a forest clasper are those of the forest
clasper that lie in the surface of the component. -/
theorem range_tree_eq (F : ForestClasper o γ) (i : Fin F.numTrees) :
    range (F.tree i).leaf = {s | s ∈ range F.leaf ∧ s ⊆ (F.tree i).carrier} ∧
      range (F.tree i).diskLeaf = {s | s ∈ range F.diskLeaf ∧ s ⊆ (F.tree i).carrier} ∧
      range (F.tree i).node = {s | s ∈ range F.node ∧ s ⊆ (F.tree i).carrier} ∧
      range (F.tree i).edge = {s | s ∈ range F.edge ∧ s ⊆ (F.tree i).carrier} := by
  have key : ∀ {n : ℕ} {m : Fin F.numTrees → ℕ} {f : Fin n → Set M}
      {g : ∀ j, Fin (m j) → Set M}, range f = ⋃ j, range (g j) →
      (∀ j l, g j l ⊆ (F.tree j).carrier) → (∀ j l, (g j l).Nonempty) →
      range (g i) = {s | s ∈ range f ∧ s ⊆ (F.tree i).carrier} := by
    intro n m f g h hsub hne
    ext s
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨h ▸ mem_iUnion.2 ⟨i, mem_range_self l⟩, hsub i l⟩
    · rintro ⟨hs, hsi⟩
      rw [h] at hs
      obtain ⟨j, l, rfl⟩ := mem_iUnion.1 hs
      obtain ⟨x, hx⟩ := hne j l
      have hji : j = i := by
        by_contra hji
        exact disjoint_left.1 (F.pairwise_disjoint hji) (hsub j l hx) (hsi hx)
      subst hji
      exact mem_range_self l
  exact ⟨key F.range_leaf (fun j l => (F.tree j).toGraphClasper.leaf_subset_carrier l)
      fun j l => (F.tree j).toGraphClasper.leaf_nonempty l,
    key F.range_diskLeaf (fun j l => (F.tree j).toGraphClasper.diskLeaf_subset_carrier l)
      fun j l => (F.tree j).toGraphClasper.diskLeaf_nonempty l,
    key F.range_node (fun j l => (F.tree j).toGraphClasper.node_subset_carrier l)
      fun j l => (F.tree j).toGraphClasper.node_nonempty l,
    key F.range_edge (fun j l => (F.tree j).toGraphClasper.edge_subset_carrier l)
      fun j l => (F.tree j).toGraphClasper.edge_nonempty l⟩

/-- In a Hausdorff manifold the graph clasper determines the components of a forest clasper up
to their numbering and the numbering of their pieces: two forest claspers on the same graph
clasper have their components in a bijection under which a component and its image have the
same surface and the same leaves, disk-leaves, nodes and edges. -/
theorem exists_equiv_of_toGraphClasper_eq [T2Space M] {F F' : ForestClasper o γ}
    (h : F.toGraphClasper = F'.toGraphClasper) :
    ∃ σ : Fin F.numTrees ≃ Fin F'.numTrees, ∀ i,
      (F'.tree (σ i)).carrier = (F.tree i).carrier ∧
        range (F'.tree (σ i)).leaf = range (F.tree i).leaf ∧
        range (F'.tree (σ i)).diskLeaf = range (F.tree i).diskLeaf ∧
        range (F'.tree (σ i)).node = range (F.tree i).node ∧
        range (F'.tree (σ i)).edge = range (F.tree i).edge := by
  have h1 := (numTrees_eq_of_toGraphClasper_eq h).2
  refine ⟨(Equiv.ofInjective _ F.carrier_tree_injective).trans ((Equiv.setCongr h1).trans
    (Equiv.ofInjective _ F'.carrier_tree_injective).symm), fun i => ?_⟩
  have he : (F'.tree ((Equiv.ofInjective _ F'.carrier_tree_injective).symm
      (Equiv.setCongr h1 (Equiv.ofInjective _ F.carrier_tree_injective i)))).carrier =
      (F.tree i).carrier :=
    Equiv.apply_ofInjective_symm F'.carrier_tree_injective _
  have h2 := F'.range_tree_eq ((Equiv.ofInjective _ F'.carrier_tree_injective).symm
      (Equiv.setCongr h1 (Equiv.ofInjective _ F.carrier_tree_injective i)))
  have h3 := F.range_tree_eq i
  rw [he, ← h] at h2
  exact ⟨he, h2.1.trans h3.1.symm, h2.2.1.trans h3.2.1.symm, h2.2.2.1.trans h3.2.2.1.symm,
    h2.2.2.2.trans h3.2.2.2.symm⟩

/-- A forest clasper with a connected surface, in a Hausdorff manifold, has exactly one
component. -/
theorem numTrees_eq_one_of_isConnected [T2Space M] (F : ForestClasper o γ)
    (h : IsConnected F.carrier) : F.numTrees = 1 := by
  have hall : ∀ j, (F.tree j).carrier = F.carrier := fun j => by
    obtain ⟨y, hy⟩ := (F.tree j).isTree.1.nonempty
    rw [← F.connectedComponentIn_eq j hy,
      h.isPreconnected.connectedComponentIn (F.carrier_tree_subset j hy)]
  obtain ⟨x, hx⟩ := h.nonempty
  rw [F.carrier_eq_iUnion] at hx
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  have hsub : Subsingleton (Fin F.numTrees) :=
    ⟨fun a b => F.carrier_tree_injective ((hall a).trans (hall b).symm)⟩
  have h1 := Fin.subsingleton_iff_le_one.1 hsub
  have h2 := i.pos
  omega

/-- The graph clasper of a forest clasper with one component is a tree clasper. -/
theorem isTree_of_numTrees_eq_one (F : ForestClasper o γ) (h : F.numTrees = 1) :
    F.toGraphClasper.IsTree := by
  have hU : ∀ (i : Fin F.numTrees) (s : Fin F.numTrees → Set M), (⋃ j, s j) = s i := by
    intro i s
    refine Subset.antisymm (iUnion_subset fun j => ?_) (subset_iUnion s i)
    have hji : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
    rw [hji]
  have i : Fin F.numTrees := ⟨0, by omega⟩
  have hc : F.carrier = (F.tree i).carrier := F.carrier_eq_iUnion.trans (hU i _)
  have hne : (⋃ v, F.node v) ∪ ⋃ e, F.edge e =
      (⋃ v, (F.tree i).node v) ∪ ⋃ e, (F.tree i).edge e := by
    rw [iUnion_eq_of_range_eq F.range_node, iUnion_eq_of_range_eq F.range_edge,
      hU i fun j => ⋃ v, (F.tree j).node v, hU i fun j => ⋃ e, (F.tree j).edge e]
  refine ⟨hc ▸ (F.tree i).isTree.1, ?_⟩
  rw [hne]
  exact (F.tree i).isTree.2

/-- In a Hausdorff manifold the graph clasper of a forest clasper is a tree clasper exactly when
the forest clasper has one component. -/
theorem isTree_toGraphClasper_iff [T2Space M] (F : ForestClasper o γ) :
    F.toGraphClasper.IsTree ↔ F.numTrees = 1 :=
  ⟨fun h => F.numTrees_eq_one_of_isConnected h.1, F.isTree_of_numTrees_eq_one⟩

/-- A forest clasper has no component exactly when its surface is empty. -/
theorem numTrees_eq_zero_iff (F : ForestClasper o γ) : F.numTrees = 0 ↔ F.carrier = ∅ := by
  constructor
  · intro h
    have : IsEmpty (Fin F.numTrees) := ⟨fun i => by have := i.pos; omega⟩
    rw [F.carrier_eq_iUnion]
    exact iUnion_of_empty _
  · intro h
    by_contra h0
    obtain ⟨x, hx⟩ := (F.tree ⟨0, Nat.pos_of_ne_zero h0⟩).isTree.1.nonempty
    have := F.carrier_tree_subset _ hx
    rw [h] at this
    exact this

/-- A forest clasper has no leaves exactly when none of its components has. -/
theorem numLeaves_eq_zero_iff (F : ForestClasper o γ) :
    F.numLeaves = 0 ↔ ∀ i, (F.tree i).numLeaves = 0 := by
  rw [← range_fin_eq_empty_iff F.leaf, F.range_leaf, iUnion_eq_empty]
  exact forall_congr' fun i => range_fin_eq_empty_iff _

/-- The number of leaves of a forest clasper is the sum of the numbers of leaves of its
components. -/
theorem numLeaves_eq_sum (F : ForestClasper o γ) : F.numLeaves = ∑ i, (F.tree i).numLeaves :=
  card_eq_sum_of_range_eq F.toGraphClasper.injective_leaf
    (fun i => (F.tree i).toGraphClasper.injective_leaf)
    (fun i j hij => by
      rw [Set.disjoint_left]
      rintro S ⟨l, rfl⟩ ⟨l', hl'⟩
      obtain ⟨x, hx⟩ := (F.tree i).toGraphClasper.leaf_nonempty l
      exact Set.disjoint_left.1 (F.pairwise_disjoint hij)
        ((F.tree i).toGraphClasper.leaf_subset_carrier l hx)
        ((F.tree j).toGraphClasper.leaf_subset_carrier l' (hl' ▸ hx)))
    F.range_leaf

/-- The number of disk-leaves of a forest clasper is the sum of the numbers of disk-leaves of
its components. -/
theorem numDiskLeaves_eq_sum (F : ForestClasper o γ) :
    F.numDiskLeaves = ∑ i, (F.tree i).numDiskLeaves :=
  card_eq_sum_of_range_eq F.toGraphClasper.injective_diskLeaf
    (fun i => (F.tree i).toGraphClasper.injective_diskLeaf)
    (fun i j hij => by
      rw [Set.disjoint_left]
      rintro S ⟨d, rfl⟩ ⟨d', hd'⟩
      obtain ⟨x, hx⟩ := (F.tree i).toGraphClasper.diskLeaf_nonempty d
      exact Set.disjoint_left.1 (F.pairwise_disjoint hij)
        ((F.tree i).toGraphClasper.diskLeaf_subset_carrier d hx)
        ((F.tree j).toGraphClasper.diskLeaf_subset_carrier d' (hd' ▸ hx)))
    F.range_diskLeaf

/-- The number of nodes of a forest clasper is the sum of the numbers of nodes of its
components. -/
theorem numNodes_eq_sum (F : ForestClasper o γ) : F.numNodes = ∑ i, (F.tree i).numNodes :=
  card_eq_sum_of_range_eq F.toGraphClasper.injective_node
    (fun i => (F.tree i).toGraphClasper.injective_node)
    (fun i j hij => by
      rw [Set.disjoint_left]
      rintro S ⟨v, rfl⟩ ⟨v', hv'⟩
      obtain ⟨x, hx⟩ := (F.tree i).toGraphClasper.node_nonempty v
      exact Set.disjoint_left.1 (F.pairwise_disjoint hij)
        ((F.tree i).toGraphClasper.node_subset_carrier v hx)
        ((F.tree j).toGraphClasper.node_subset_carrier v' (hv' ▸ hx)))
    F.range_node

/-- The number of edges of a forest clasper is the sum of the numbers of edges of its
components. -/
theorem numEdges_eq_sum (F : ForestClasper o γ) : F.numEdges = ∑ i, (F.tree i).numEdges :=
  card_eq_sum_of_range_eq F.toGraphClasper.injective_edge
    (fun i => (F.tree i).toGraphClasper.injective_edge)
    (fun i j hij => by
      rw [Set.disjoint_left]
      rintro S ⟨e, rfl⟩ ⟨e', he'⟩
      obtain ⟨x, hx⟩ := (F.tree i).toGraphClasper.edge_nonempty e
      exact Set.disjoint_left.1 (F.pairwise_disjoint hij)
        ((F.tree i).toGraphClasper.edge_subset_carrier e hx)
        ((F.tree j).toGraphClasper.edge_subset_carrier e' (he' ▸ hx)))
    F.range_edge

/-- Every disk-leaf of a forest clasper has a property exactly when every disk-leaf of every
component has it. -/
theorem forall_diskLeaf_iff (F : ForestClasper o γ) (P : Set M → Prop) :
    (∀ d, P (F.diskLeaf d)) ↔ ∀ i d, P ((F.tree i).diskLeaf d) := by
  have h1 : (∀ d, P (F.diskLeaf d)) ↔ ∀ s ∈ range F.diskLeaf, P s := forall_mem_range.symm
  rw [h1, F.range_diskLeaf]
  constructor
  · exact fun h i d => h _ (mem_iUnion.2 ⟨i, mem_range_self d⟩)
  · intro h s hs
    obtain ⟨i, d, rfl⟩ := mem_iUnion.1 hs
    exact h i d

/-- There is a forest clasper without components, for any set in any oriented manifold. -/
theorem exists_numTrees_eq_zero (o : Manifold.Orientation I M) (γ : Set M) :
    ∃ F : ForestClasper o γ, F.numTrees = 0 :=
  ⟨empty o γ, rfl⟩

/-- The forest clasper without components is the clasper without constituents, and its surface
is empty. -/
theorem toGraphClasper_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).toGraphClasper = GraphClasper.empty o γ ∧ (empty o γ).carrier = ∅ :=
  ⟨rfl, (numTrees_eq_zero_iff _).1 rfl⟩

/-- Every tree clasper is a forest clasper with one component: the forest clasper of a tree
clasper has the graph clasper of the tree clasper. -/
theorem toGraphClasper_ofTree (T : TreeClasper o γ) :
    (ofTree T).toGraphClasper = T.toGraphClasper ∧ (ofTree T).numTrees = 1 :=
  ⟨rfl, rfl⟩

/-- The surface of the forest clasper of two tree claspers that are apart is the union of the
surfaces of the two. -/
theorem carrier_pair (T₁ T₂ : TreeClasper o γ) (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    (pair T₁ T₂ h).carrier = T₁.carrier ∪ T₂.carrier :=
  GraphClasper.carrier_sum h

end General

/-- A forest clasper on the standard edge, whose surface is connected, has one component. -/
theorem numTrees_eq_one_of_toGraphClasper_eq_stdTree (F : ForestClasper stdOr stdLines)
    (h : F.toGraphClasper = stdTree) : F.numTrees = 1 :=
  F.numTrees_eq_one_of_isConnected (by rw [h]; exact isTree_stdTree.1)

/-- The surface of the hexagonal ring is connected, but its six nodes are joined in a ring: it
underlies no forest clasper. -/
theorem not_exists_toGraphClasper_eq_hexRing :
    ¬ ∃ F : ForestClasper stdOr (∅ : Set (ℝ × ℂ)), F.toGraphClasper = hexRing := by
  rintro ⟨F, hF⟩
  have hc : IsConnected F.carrier := by rw [hF]; exact isConnected_carrier_hexRing
  have ht := F.isTree_of_numTrees_eq_one (F.numTrees_eq_one_of_isConnected hc)
  rw [hF] at ht
  exact not_simplyConnectedSpace_hexRing ht.2

/-- Two stacked edges form a forest clasper with two components, whose surface is not
connected. -/
theorem numTrees_stackedEdges : stackedEdges.numTrees = 2 ∧ ¬ IsConnected stackedEdges.carrier :=
  ⟨rfl, fun h => absurd (stackedEdges.numTrees_eq_one_of_isConnected h) (by decide)⟩

/-! ### Admissible forest claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- In a Hausdorff manifold a forest clasper is admissible exactly when its graph clasper has the
property `Clasper.GraphClasper.IsAdmissible`: every connected component of the surface contains
a disk-leaf. -/
theorem isAdmissible_iff [T2Space M] (F : ForestClasper o γ) :
    F.IsAdmissible ↔ F.toGraphClasper.IsAdmissible := by
  constructor
  · intro h x hx
    have hx' := hx
    rw [F.carrier_eq_iUnion] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    have hmem : (F.tree i).diskLeaf ⟨0, h i⟩ ∈ range F.diskLeaf := by
      rw [F.range_diskLeaf]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
    obtain ⟨d, hd⟩ := hmem
    refine ⟨d, ?_⟩
    rw [hd, F.connectedComponentIn_eq i hi]
    exact (F.tree i).toGraphClasper.diskLeaf_subset_carrier _
  · intro h i
    obtain ⟨x, hx⟩ := (F.tree i).isTree.1.nonempty
    obtain ⟨d, hd⟩ := h x (F.carrier_tree_subset i hx)
    rw [F.connectedComponentIn_eq i hx] at hd
    have hmem : F.diskLeaf d ∈ range F.diskLeaf := mem_range_self d
    rw [F.range_diskLeaf] at hmem
    obtain ⟨j, d', hd'⟩ := mem_iUnion.1 hmem
    by_cases hji : j = i
    · subst hji
      exact d'.pos
    · exfalso
      obtain ⟨y, hy⟩ := (F.tree j).toGraphClasper.diskLeaf_nonempty d'
      exact disjoint_left.1 (F.pairwise_disjoint hji)
        ((F.tree j).toGraphClasper.diskLeaf_subset_carrier d' hy) (hd (hd' ▸ hy))

/-- The forest clasper without components is admissible. -/
theorem isAdmissible_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).IsAdmissible :=
  fun i => i.elim0

/-- The forest clasper of a tree clasper is admissible exactly when the tree clasper is. -/
theorem isAdmissible_ofTree (T : TreeClasper o γ) : (ofTree T).IsAdmissible ↔ T.IsAdmissible :=
  ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The forest clasper of two tree claspers is admissible exactly when both are. -/
theorem isAdmissible_pair (T₁ T₂ : TreeClasper o γ)
    (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    (pair T₁ T₂ h).IsAdmissible ↔ T₁.IsAdmissible ∧ T₂.IsAdmissible :=
  forall_tree_pair T₁ T₂ h TreeClasper.IsAdmissible

end General

/-- The edge between two disk-leaves under the edge between two leaves is a forest clasper which
is not admissible: its second component has no disk-leaf. -/
theorem not_isAdmissible_edgeUnderPants : ¬ edgeUnderPants.IsAdmissible :=
  fun h => Nat.lt_irrefl 0 ((isAdmissible_pair _ _ _).1 h).2

/-- The edge between two disk-leaves under the edge from a leaf to a disk-leaf is an admissible
forest clasper. -/
theorem isAdmissible_edgeUnderLeafEdge : edgeUnderLeafEdge.IsAdmissible :=
  (isAdmissible_pair _ _ _).2 ⟨Nat.two_pos, Nat.one_pos⟩

/-! ### Strict forest claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- In a Hausdorff manifold a forest clasper is strict exactly when its graph clasper has the
property `Clasper.GraphClasper.IsStrict`: every connected component of the surface contains a
disk-leaf, and there are no leaves. -/
theorem isStrict_iff [T2Space M] (F : ForestClasper o γ) :
    F.IsStrict ↔ F.toGraphClasper.IsStrict := by
  show (∀ i, (F.tree i).IsAdmissible ∧ (F.tree i).numLeaves = 0) ↔
    F.toGraphClasper.IsAdmissible ∧ F.numLeaves = 0
  rw [forall_and, ← F.isAdmissible_iff, F.numLeaves_eq_zero_iff]
  rfl

/-- A strict forest clasper is admissible. -/
theorem IsStrict.isAdmissible {F : ForestClasper o γ} (h : F.IsStrict) : F.IsAdmissible :=
  fun i => (h i).1

/-- The forest clasper without components is strict. -/
theorem isStrict_empty (o : Manifold.Orientation I M) (γ : Set M) : (empty o γ).IsStrict :=
  fun i => i.elim0

/-- The forest clasper of a tree clasper is strict exactly when the tree clasper is. -/
theorem isStrict_ofTree (T : TreeClasper o γ) : (ofTree T).IsStrict ↔ T.IsStrict :=
  ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The forest clasper of two tree claspers is strict exactly when both are. -/
theorem isStrict_pair (T₁ T₂ : TreeClasper o γ) (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    (pair T₁ T₂ h).IsStrict ↔ T₁.IsStrict ∧ T₂.IsStrict :=
  forall_tree_pair T₁ T₂ h TreeClasper.IsStrict

end General

/-- Two stacked edges form a strict forest clasper with two components. -/
theorem isStrict_stackedEdges : stackedEdges.IsStrict :=
  (isStrict_pair _ _ _).2 ⟨⟨Nat.two_pos, rfl⟩, ⟨Nat.two_pos, rfl⟩⟩

/-- The edge between two disk-leaves under the Y-tree, for the empty set, is a strict forest
clasper with two components; none of its five disk-leaves meets the set. -/
theorem isStrict_edgeUnderY : edgeUnderY.IsStrict :=
  (isStrict_pair _ _ _).2 ⟨⟨Nat.two_pos, rfl⟩, ⟨Nat.succ_pos 2, rfl⟩⟩

/-- The edge between two disk-leaves under the edge from a leaf to a disk-leaf is admissible but
not strict: its second component has a leaf. -/
theorem not_isStrict_edgeUnderLeafEdge : ¬ edgeUnderLeafEdge.IsStrict :=
  fun h => absurd ((isStrict_pair _ _ _).1 h).2.2 Nat.one_ne_zero

/-! ### Simple forest claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- In a Hausdorff manifold a forest clasper for `γ` is simple exactly when it is strict and its
graph clasper has the property `Clasper.GraphClasper.IsSimple`: each disk-leaf meets `γ` in
exactly one point. -/
theorem isSimple_iff [T2Space M] (F : ForestClasper o γ) :
    F.IsSimple ↔ F.IsStrict ∧ F.toGraphClasper.IsSimple := by
  show (∀ i, (F.tree i).IsStrict ∧ ∀ d, ∃ x, (F.tree i).diskLeaf d ∩ γ = {x}) ↔
    (∀ i, (F.tree i).IsStrict) ∧ ∀ d, ∃ x, F.diskLeaf d ∩ γ = {x}
  rw [forall_and, F.forall_diskLeaf_iff fun s => ∃ x, s ∩ γ = {x}]

/-- A simple forest clasper is strict. -/
theorem IsSimple.isStrict {F : ForestClasper o γ} (h : F.IsSimple) : F.IsStrict :=
  fun i => (h i).1

/-- The forest clasper without components is simple. -/
theorem isSimple_empty (o : Manifold.Orientation I M) (γ : Set M) : (empty o γ).IsSimple :=
  fun i => i.elim0

/-- The forest clasper of a tree clasper is simple exactly when the tree clasper is. -/
theorem isSimple_ofTree (T : TreeClasper o γ) : (ofTree T).IsSimple ↔ T.IsSimple :=
  ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The forest clasper of two tree claspers is simple exactly when both are. -/
theorem isSimple_pair (T₁ T₂ : TreeClasper o γ) (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    (pair T₁ T₂ h).IsSimple ↔ T₁.IsSimple ∧ T₂.IsSimple :=
  forall_tree_pair T₁ T₂ h TreeClasper.IsSimple

/-- A simple forest clasper for the empty set has no components. -/
theorem IsSimple.numTrees_eq_zero {F : ForestClasper o (∅ : Set M)} (h : F.IsSimple) :
    F.numTrees = 0 := by
  by_contra h0
  exact TreeClasper.not_isSimple_of_link_empty _ (h ⟨0, Nat.pos_of_ne_zero h0⟩)

end General

/-- Two stacked edges form a simple forest clasper for the two lines: each line crosses one
disk-leaf of each component. -/
theorem isSimple_stackedEdges : stackedEdges.IsSimple :=
  (isSimple_pair _ _ _).2 ⟨TreeClasper.isSimple_stdEdge, TreeClasper.isSimple_stdEdge.raise _⟩

/-- The edge between two disk-leaves under the Y-tree is a simple forest clasper for the set
`brokenLines`, which runs once through each of its five disk-leaves. -/
theorem isSimple_edgeUnderSimpleY : edgeUnderSimpleY.IsSimple :=
  (isSimple_pair _ _ _).2 ⟨TreeClasper.isSimple_brokenEdge, TreeClasper.isSimple_brokenY.raise _⟩

/-- The edge between two disk-leaves under the edge from a leaf to a disk-leaf is not simple,
although each line crosses a disk-leaf of each component once: its second component is not
strict. -/
theorem not_isSimple_edgeUnderLeafEdge : ¬ edgeUnderLeafEdge.IsSimple :=
  fun h => not_isStrict_edgeUnderLeafEdge h.isStrict

/-- The edge between two disk-leaves under the Y-tree, for the empty set, is strict but not
simple: its disk-leaves do not meet the set. -/
theorem not_isSimple_edgeUnderY : ¬ edgeUnderY.IsSimple :=
  fun h => absurd h.numTrees_eq_zero (by decide)

end ForestClasper

/-! ### The degree of a tree clasper -/

namespace TreeClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The degree of a tree clasper is the degree `Clasper.GraphClasper.degree` of its graph
clasper, by which the `C_k`-moves are defined. -/
theorem degree_eq (T : TreeClasper o γ) : T.degree = T.toGraphClasper.degree :=
  rfl

/-- The degree of a tree clasper does not depend on the numbering of its nodes: it is the number
of the sets that are its nodes, plus one. -/
theorem ncard_range_node_add_one (T : TreeClasper o γ) :
    (range T.node).ncard + 1 = T.degree := by
  have hinj : Function.Injective T.node := by
    intro v v' hvv
    by_contra hne
    have hd := T.toGraphClasper.disjoint_constituents.2.2.1 v v' hne
    rw [hvv] at hd
    exact (T.toGraphClasper.node_nonempty v').ne_empty (disjoint_self.1 hd)
  rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]
  rfl

/-- The degree of a tree clasper is at least one. -/
theorem one_le_degree (T : TreeClasper o γ) : 1 ≤ T.degree :=
  Nat.le_add_left 1 _

/-- A strict tree clasper of degree `k`, in a Hausdorff manifold, has `k + 1` disk-leaves and
`2 k - 1` edges. -/
theorem IsStrict.numDiskLeaves_eq [T2Space M] {T : TreeClasper o γ} (h : T.IsStrict) :
    T.numDiskLeaves = T.degree + 1 ∧ T.numEdges + 1 = 2 * T.degree := by
  have h1 := h.counts
  have h2 : T.degree = T.numNodes + 1 := rfl
  omega

end General

/-- The edge between two disk-leaves has degree `1`. -/
theorem degree_stdEdge : stdEdge.degree = 1 :=
  rfl

/-- The Y-tree, with its node, has degree `2`. -/
theorem degree_freeY : freeY.degree = 2 :=
  rfl

/-- The Y-tree for the link of three loops is a simple tree clasper of degree `2`. -/
theorem degree_yLinkTree :
    (⟨Link.yLinkTree, Link.yLinkTree_spec.1⟩ : TreeClasper stdOr Link.yLink.carrier).degree = 2 :=
  rfl

/-- The edge in the 3-sphere, for the link of two loops, has degree `1`. -/
theorem degree_sphereEdge :
    (⟨sphereEdge, sphereEdge_spec.1⟩ :
      TreeClasper (Manifold.sphereOrientation 3) sphereLoops.carrier).degree = 1 :=
  rfl

end TreeClasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

/-- Two links are related by a `C_k`-move exactly when surgery on a strict tree clasper of degree
`k` for the first gives a link equivalent to the second. -/
theorem isCMove_iff_exists_degree_eq (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    γ.IsCMove o k γ' ↔ ∃ (T : TreeClasper o γ.carrier) (γ₁ : Link I M P c),
      T.IsStrict ∧ T.degree = k ∧ γ.IsSurgery T.toGraphClasper γ₁ ∧ γ₁.Equivalent γ' :=
  isCMove_iff_exists_treeClasper o k γ γ'

end Link

/-! ### The degree of a forest clasper -/

namespace ForestClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The forest clasper of a tree clasper has the degree of the tree clasper. -/
theorem degree_ofTree (T : TreeClasper o γ) : (ofTree T).degree = T.degree :=
  iInf_const (ι := Fin 1) (a := (T.degree : ℕ∞))

/-- The degree of a forest clasper is at most the degree of each component. -/
theorem degree_le (F : ForestClasper o γ) (i : Fin F.numTrees) :
    F.degree ≤ (F.tree i).degree :=
  iInf_le _ i

/-- A bound from below for the degree of a forest clasper is a bound from below for the degrees
of all its components. -/
theorem le_degree_iff (F : ForestClasper o γ) (a : ℕ∞) :
    a ≤ F.degree ↔ ∀ i, a ≤ (F.tree i).degree :=
  le_iInf_iff

/-- The degree of a forest clasper with a component is the degree of one of its components: the
least degree is attained. -/
theorem exists_degree_eq (F : ForestClasper o γ) (h : F.numTrees ≠ 0) :
    ∃ i, F.degree = (F.tree i).degree := by
  have : Nonempty (Fin F.numTrees) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => ((F.tree i).degree : ℕ∞)
  exact ⟨i, le_antisymm (F.degree_le i) (le_iInf hi)⟩

/-- The degree of a forest clasper is `⊤` exactly when it has no components. -/
theorem degree_eq_top_iff (F : ForestClasper o γ) : F.degree = ⊤ ↔ F.numTrees = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨i, hi⟩ := F.exists_degree_eq h0
    exact ENat.natCast_ne_top _ (hi.symm.trans h)
  · intro h
    have : IsEmpty (Fin F.numTrees) := ⟨fun i => by have := i.pos; omega⟩
    exact iInf_of_empty _

/-- The forest clasper without components has degree `⊤`. -/
theorem degree_empty (o : Manifold.Orientation I M) (γ : Set M) : (empty o γ).degree = ⊤ :=
  (degree_eq_top_iff _).2 rfl

/-- The degree of a forest clasper is at least one. -/
theorem one_le_degree (F : ForestClasper o γ) : 1 ≤ F.degree :=
  le_iInf fun i => Nat.one_le_cast.2 (F.tree i).one_le_degree

/-- In a Hausdorff manifold the degree of a forest clasper does not depend on the numbering of
its components and of their pieces: two forest claspers on the same graph clasper have the same
degree. -/
theorem degree_eq_of_toGraphClasper_eq [T2Space M] {F F' : ForestClasper o γ}
    (h : F.toGraphClasper = F'.toGraphClasper) : F.degree = F'.degree := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_toGraphClasper_eq h
  refine Equiv.iInf_congr σ fun i => ?_
  rw [← (F'.tree (σ i)).ncard_range_node_add_one, ← (F.tree i).ncard_range_node_add_one,
    (hσ i).2.2.2.1]

/-- The forest clasper of two tree claspers has the smaller of their degrees. -/
theorem degree_pair (T₁ T₂ : TreeClasper o γ) (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    (pair T₁ T₂ h).degree = min (T₁.degree : ℕ∞) T₂.degree := by
  refine le_antisymm (le_min (iInf_le _ (0 : Fin 2)) (iInf_le _ (1 : Fin 2))) (le_iInf fun i => ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

end General

/-- Two stacked edges form a forest clasper of degree `1`. -/
theorem degree_stackedEdges : stackedEdges.degree = 1 :=
  (degree_pair _ _ _).trans (min_self _)

/-- The edge between two disk-leaves under the Y-tree is a strict forest clasper of degree `1`,
the smaller of the degrees `1` and `2` of its components. -/
theorem degree_edgeUnderY :
    edgeUnderY.degree = 1 ∧ (edgeUnderY.tree (0 : Fin 2)).degree = 1 ∧
      (edgeUnderY.tree (1 : Fin 2)).degree = 2 :=
  ⟨(degree_pair _ _ _).trans (min_eq_left (by decide)), rfl, rfl⟩

/-- The simple edge under the simple Y-tree is a simple strict forest clasper of degree `1`, the
smaller of the degrees `1` and `2` of its components. -/
theorem degree_edgeUnderSimpleY : edgeUnderSimpleY.degree = 1 :=
  (degree_pair _ _ _).trans (min_eq_left (by decide))

/-! ### The sets of simple strict forest claspers of a given degree -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The forest clasper without components belongs to every `F_k`. -/
theorem empty_mem_simpleOfDegree (o : Manifold.Orientation I M) (γ : Set M) (k : ℕ) :
    empty o γ ∈ simpleOfDegree o γ k :=
  ⟨isSimple_empty o γ, fun i => i.elim0⟩

/-- The forest clasper of a tree clasper belongs to `F_k` exactly when the tree clasper is simple
of degree `k`. -/
theorem ofTree_mem_simpleOfDegree_iff (T : TreeClasper o γ) (k : ℕ) :
    ofTree T ∈ simpleOfDegree o γ k ↔ T.IsSimple ∧ T.degree = k :=
  and_congr (isSimple_ofTree T) ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The forest clasper of two tree claspers belongs to `F_k` exactly when both are simple of
degree `k`. -/
theorem pair_mem_simpleOfDegree_iff (T₁ T₂ : TreeClasper o γ)
    (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) (k : ℕ) :
    pair T₁ T₂ h ∈ simpleOfDegree o γ k ↔
      (T₁.IsSimple ∧ T₁.degree = k) ∧ T₂.IsSimple ∧ T₂.degree = k :=
  (and_congr (isSimple_pair T₁ T₂ h)
    (forall_tree_pair T₁ T₂ h fun T => T.degree = k)).trans and_and_and_comm

/-- The members of `F_k` are strict forest claspers. -/
theorem isStrict_of_mem_simpleOfDegree {F : ForestClasper o γ} {k : ℕ}
    (h : F ∈ simpleOfDegree o γ k) : F.IsStrict :=
  h.1.isStrict

/-- A member of `F_k` with a component has degree `k`. -/
theorem degree_eq_of_mem_simpleOfDegree {F : ForestClasper o γ} {k : ℕ}
    (h : F ∈ simpleOfDegree o γ k) (h0 : F.numTrees ≠ 0) : F.degree = k := by
  obtain ⟨i, hi⟩ := F.exists_degree_eq h0
  rw [hi, h.2 i]

/-- A forest clasper in `F_k` and in `F_l`, for `k ≠ l`, has no components. -/
theorem numTrees_eq_zero_of_mem_simpleOfDegree {F : ForestClasper o γ} {k l : ℕ}
    (hk : F ∈ simpleOfDegree o γ k) (hl : F ∈ simpleOfDegree o γ l) (hkl : k ≠ l) :
    F.numTrees = 0 := by
  by_contra h0
  exact hkl ((hk.2 ⟨0, Nat.pos_of_ne_zero h0⟩).symm.trans (hl.2 ⟨0, Nat.pos_of_ne_zero h0⟩))

/-- In a Hausdorff manifold membership in `F_k` does not depend on the numbering of the
components and of their pieces: of two forest claspers on the same graph clasper, one belongs to
`F_k` exactly when the other does. -/
theorem mem_simpleOfDegree_iff_of_toGraphClasper_eq [T2Space M] {F F' : ForestClasper o γ}
    (h : F.toGraphClasper = F'.toGraphClasper) (k : ℕ) :
    F ∈ simpleOfDegree o γ k ↔ F' ∈ simpleOfDegree o γ k := by
  have key : ∀ {F F' : ForestClasper o γ}, F.toGraphClasper = F'.toGraphClasper →
      F ∈ simpleOfDegree o γ k → F' ∈ simpleOfDegree o γ k := by
    intro F F' h hF
    obtain ⟨σ, hσ⟩ := exists_equiv_of_toGraphClasper_eq h
    refine ⟨?_, fun j => ?_⟩
    · rw [isSimple_iff, isStrict_iff, ← h, ← isStrict_iff, ← isSimple_iff]
      exact hF.1
    · have h1 := (hσ (σ.symm j)).2.2.2.1
      rw [Equiv.apply_symm_apply] at h1
      rw [← (F'.tree j).ncard_range_node_add_one, h1,
        (F.tree (σ.symm j)).ncard_range_node_add_one]
      exact hF.2 (σ.symm j)
  exact ⟨key h, key h.symm⟩

/-- A member of `F_k` with `p` components, in a Hausdorff manifold, has `(k + 1) p` disk-leaves,
`(k - 1) p` nodes, `(2 k - 1) p` edges and no leaves. -/
theorem counts_of_mem_simpleOfDegree [T2Space M] {F : ForestClasper o γ} {k : ℕ}
    (h : F ∈ simpleOfDegree o γ k) :
    F.numDiskLeaves = (k + 1) * F.numTrees ∧ F.numNodes + F.numTrees = k * F.numTrees ∧
      F.numEdges + F.numTrees = 2 * k * F.numTrees ∧ F.numLeaves = 0 := by
  have hd : ∀ i, (F.tree i).numDiskLeaves = k + 1 := fun i => by
    rw [((h.1 i).1.numDiskLeaves_eq).1, h.2 i]
  have hn : ∀ i, (F.tree i).numNodes + 1 = k := fun i => h.2 i
  have he : ∀ i, (F.tree i).numEdges + 1 = 2 * k := fun i => by
    rw [((h.1 i).1.numDiskLeaves_eq).2, h.2 i]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [F.numDiskLeaves_eq_sum, Finset.sum_congr rfl fun i _ => hd i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · have : F.numNodes + F.numTrees = ∑ i : Fin F.numTrees, ((F.tree i).numNodes + 1) := by
      rw [Finset.sum_add_distrib, ← F.numNodes_eq_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [this, Finset.sum_congr rfl fun i _ => hn i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  · have : F.numEdges + F.numTrees = ∑ i : Fin F.numTrees, ((F.tree i).numEdges + 1) := by
      rw [Finset.sum_add_distrib, ← F.numEdges_eq_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [this, Finset.sum_congr rfl fun i _ => he i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  · exact F.numLeaves_eq_zero_iff.2 fun i => (h.1 i).1.2

/-- The set `F_0` holds the simple forest claspers without components only. -/
theorem mem_simpleOfDegree_zero_iff (F : ForestClasper o γ) :
    F ∈ simpleOfDegree o γ 0 ↔ F.numTrees = 0 := by
  constructor
  · intro h
    by_contra h0
    exact absurd (h.2 ⟨0, Nat.pos_of_ne_zero h0⟩) (Nat.succ_ne_zero _)
  · intro h
    have hF : ∀ i : Fin F.numTrees, False := fun i => by have := i.pos; omega
    exact ⟨fun i => (hF i).elim, fun i => (hF i).elim⟩

end General

/-- Two stacked edges form a simple strict forest clasper of degree `1` for the two lines. -/
theorem stackedEdges_mem_simpleOfDegree : stackedEdges ∈ simpleOfDegree stdOr stdLines 1 :=
  (pair_mem_simpleOfDegree_iff _ _ _ 1).2
    ⟨⟨TreeClasper.isSimple_stdEdge, rfl⟩, TreeClasper.isSimple_stdEdge.raise _, rfl⟩

/-- Two stacked edges do not belong to `F_2`: their components have degree `1`. -/
theorem stackedEdges_notMem_simpleOfDegree : stackedEdges ∉ simpleOfDegree stdOr stdLines 2 :=
  fun h => absurd ((pair_mem_simpleOfDegree_iff _ _ _ 2).1 h).1.2 (by decide)

/-- The simple edge under the simple Y-tree, a simple strict forest clasper of degree `1`, belongs
to no `F_k`: its components have the different degrees `1` and `2`. -/
theorem edgeUnderSimpleY_notMem_simpleOfDegree (k : ℕ) :
    edgeUnderSimpleY ∉ simpleOfDegree stdOr brokenLines k := fun h =>
  absurd (((pair_mem_simpleOfDegree_iff _ _ _ k).1 h).1.2.trans
    ((pair_mem_simpleOfDegree_iff _ _ _ k).1 h).2.2.symm) (by decide)

/-- The forest clasper of the edge between two disk-leaves for the empty set, a strict tree
clasper of degree `1`, does not belong to `F_1`: it is not simple. -/
theorem ofTree_freeEdge_notMem_simpleOfDegree :
    ofTree TreeClasper.freeEdge ∉ simpleOfDegree stdOr (∅ : Set (ℝ × ℂ)) 1 :=
  fun h => absurd h.1.numTrees_eq_zero (by decide)

/-- The forest clasper of the Y-tree for the link of three loops belongs to `F_2` of that
link. -/
theorem ofTree_yLinkTree_mem_simpleOfDegree :
    ofTree (⟨Link.yLinkTree, Link.yLinkTree_spec.1⟩ : TreeClasper stdOr Link.yLink.carrier) ∈
      simpleOfDegree stdOr Link.yLink.carrier 2 :=
  (ofTree_mem_simpleOfDegree_iff _ 2).2 ⟨TreeClasper.isSimple_yLinkTree.1, rfl⟩

/-- The forest clasper of the edge in the 3-sphere belongs to `F_1` of the link of two loops. -/
theorem ofTree_sphereEdge_mem_simpleOfDegree :
    ofTree (⟨sphereEdge, sphereEdge_spec.1⟩ :
      TreeClasper (Manifold.sphereOrientation 3) sphereLoops.carrier) ∈
      simpleOfDegree (Manifold.sphereOrientation 3) sphereLoops.carrier 1 :=
  (ofTree_mem_simpleOfDegree_iff _ 1).2 ⟨TreeClasper.isSimple_sphereEdge, rfl⟩

end ForestClasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

/-- Two links are related by a simple `C_k`-move exactly when surgery on a member of `F_k` with
one component, for the first, gives a link equivalent to the second. -/
theorem isSimpleCMove_iff_exists_mem_simpleOfDegree (o : Manifold.Orientation I M) (k : ℕ)
    (γ γ' : Link I M P c) :
    γ.IsSimpleCMove o k γ' ↔ ∃ (T : TreeClasper o γ.carrier) (γ₁ : Link I M P c),
      ForestClasper.ofTree T ∈ ForestClasper.simpleOfDegree o γ.carrier k ∧
        γ.IsSurgery T.toGraphClasper γ₁ ∧ γ₁.Equivalent γ' := by
  rw [isSimpleCMove_iff_exists_treeClasper]
  refine exists_congr fun T => exists_congr fun γ₁ => ?_
  rw [ForestClasper.ofTree_mem_simpleOfDegree_iff, and_assoc]
  rfl

end Link

end Clasper
