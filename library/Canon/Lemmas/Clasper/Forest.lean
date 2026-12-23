/-
Forest claspers without components, with one component and with two components, and examples of
forest claspers with two components in `ℝ × ℂ`.
-/
import Canon.Clasper.ForestClasper
import Canon.Lemmas.Clasper.BrokenLines

/-!
# Forest claspers with at most two components

## Main definitions

* `Clasper.card_eq_sum_of_range_eq`: counting a family that is a disjoint union of families.
* `Clasper.ForestClasper.empty`: the forest clasper without components.
* `Clasper.ForestClasper.ofTree`: the forest clasper whose one component is a given tree clasper.
* `Clasper.ForestClasper.pair`: the forest clasper whose two components are two given tree
  claspers that are apart.
* `Clasper.ForestClasper.stackedEdges`, `Clasper.ForestClasper.edgeUnderLeafEdge`: for the two
  lines `Clasper.stdLines`, the edge between two disk-leaves with a translate of itself,
  respectively of the edge from a leaf to a disk-leaf, above it.
* `Clasper.ForestClasper.edgeUnderPants`, `Clasper.ForestClasper.edgeUnderY`: for the empty set,
  the edge between two disk-leaves with a translate of the edge between two leaves, respectively
  of the Y-tree, above it.
* `Clasper.ForestClasper.edgeUnderSimpleY`: for the set `Clasper.brokenLines`, the edge between
  two disk-leaves with a translate of the Y-tree above it, both simple.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

/-- A family of `n` distinct things that is the union of pairwise disjoint families of `m i`
distinct things has `n = ∑ i, m i` members. -/
theorem card_eq_sum_of_range_eq {α : Type*} {n p : ℕ} {m : Fin p → ℕ} {f : Fin n → α}
    {g : ∀ i, Fin (m i) → α} (hf : Function.Injective f) (hg : ∀ i, Function.Injective (g i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j)))
    (h : range f = ⋃ i, range (g i)) : n = ∑ i, m i := by
  classical
  have h1 : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have h2 : Finset.univ.image f = Finset.univ.biUnion fun i => Finset.univ.image (g i) := by
    ext x
    have := Set.ext_iff.1 h x
    simpa [mem_iUnion] using this
  rw [← h1, h2, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (hg i), Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    exact Set.disjoint_left.1 (hdisj i j hij) (mem_range.2 hx) (mem_range.2 hx')

namespace ForestClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The forest clasper without components: the graph clasper without constituents. -/
def empty (o : Manifold.Orientation I M) (γ : Set M) : ForestClasper o γ where
  toGraphClasper := GraphClasper.empty o γ
  numTrees := 0
  tree i := i.elim0
  pairwise_disjoint i := i.elim0
  range_leaf := by
    ext s
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨l, _⟩ => l.elim0, fun ⟨i, _⟩ => i.elim0⟩
  range_diskLeaf := by
    ext s
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨l, _⟩ => l.elim0, fun ⟨i, _⟩ => i.elim0⟩
  range_node := by
    ext s
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨l, _⟩ => l.elim0, fun ⟨i, _⟩ => i.elim0⟩
  range_edge := by
    ext s
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨l, _⟩ => l.elim0, fun ⟨i, _⟩ => i.elim0⟩

/-- The forest clasper whose one component is the tree clasper `T`. -/
def ofTree (T : TreeClasper o γ) : ForestClasper o γ where
  toGraphClasper := T.toGraphClasper
  numTrees := 1
  tree _ := T
  pairwise_disjoint i j hij := (hij (Subsingleton.elim i j)).elim
  range_leaf := (iUnion_const _).symm
  range_diskLeaf := (iUnion_const _).symm
  range_node := (iUnion_const _).symm
  range_edge := (iUnion_const _).symm

/-- The forest clasper with the two components `T₁` and `T₂`, two tree claspers for the same set
which are apart: its underlying graph clasper is their union. -/
def pair (T₁ T₂ : TreeClasper o γ) (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    ForestClasper o γ where
  toGraphClasper := T₁.toGraphClasper.sum T₂.toGraphClasper h
  numTrees := 2
  tree := ![T₁, T₂]
  pairwise_disjoint := TreeClasper.pairwise_disjoint_pair h
  range_leaf := range_append_eq (g := fun i => (![T₁, T₂] i).leaf) _ _ rfl rfl
  range_diskLeaf := range_append_eq (g := fun i => (![T₁, T₂] i).diskLeaf) _ _ rfl rfl
  range_node := range_append_eq (g := fun i => (![T₁, T₂] i).node) _ _ rfl rfl
  range_edge := range_append_eq (g := fun i => (![T₁, T₂] i).edge) _ _ rfl rfl

variable (T₁ T₂ : TreeClasper o γ) (h : T₁.toGraphClasper.Apart T₂.toGraphClasper)

/-- A property holds for both components of the forest clasper of two tree claspers exactly when
it holds for the two tree claspers. -/
theorem forall_tree_pair (P : TreeClasper o γ → Prop) :
    (∀ i, P ((pair T₁ T₂ h).tree i)) ↔ P T₁ ∧ P T₂ :=
  Fin.forall_fin_two

end General

/-! ### Forest claspers with two components in `ℝ × ℂ` -/

/-- The edge between two disk-leaves and, above it, a translate of itself: a forest clasper with
two components for the two lines `stdLines`, each of which runs once through a disk-leaf of
each component. -/
noncomputable def stackedEdges : ForestClasper stdOr stdLines :=
  pair TreeClasper.stdEdge (TreeClasper.stdEdge.raise raiseMap_mem_stdLines)
    TreeClasper.apart_stdEdge_raise_stdEdge

/-- The edge between two disk-leaves and, above it, a translate of the edge from a leaf to a
disk-leaf: a forest clasper with two components for the two lines `stdLines`. -/
noncomputable def edgeUnderLeafEdge : ForestClasper stdOr stdLines :=
  pair TreeClasper.stdEdge (TreeClasper.stdLeafEdge.raise raiseMap_mem_stdLines)
    TreeClasper.apart_stdEdge_raise_stdLeafEdge

/-- The edge between two disk-leaves and, above it, a translate of the edge between two leaves:
a forest clasper with two components for the empty set. -/
noncomputable def edgeUnderPants : ForestClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  pair TreeClasper.freeEdge (TreeClasper.freePants.raise raiseMap_mem_empty)
    TreeClasper.apart_freeEdge_raise_freePants

/-- The edge between two disk-leaves and, above it, a translate of the Y-tree: a forest clasper
with two components for the empty set, one without nodes and one with a node. -/
noncomputable def edgeUnderY : ForestClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  pair TreeClasper.freeEdge (TreeClasper.freeY.raise raiseMap_mem_empty)
    TreeClasper.apart_freeEdge_raise_freeY

/-- The edge between two disk-leaves and, above it, a translate of the Y-tree, for the set
`brokenLines`, which runs once through each of their five disk-leaves: a forest clasper with two
simple components, one without nodes and one with a node. -/
noncomputable def edgeUnderSimpleY : ForestClasper stdOr brokenLines :=
  pair TreeClasper.brokenEdge (TreeClasper.brokenY.raise fun _ => Iff.rfl)
    TreeClasper.apart_brokenEdge_raise_brokenY

end ForestClasper

end Clasper
