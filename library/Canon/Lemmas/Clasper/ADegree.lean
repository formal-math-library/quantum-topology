/-
The `A`-degree of a graph clasper: its value on a connected graph clasper and its bound by the
count of each component.
-/
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.GraphAtlas

/-!
# The `A`-degree of a connected graph clasper

The `A`-degree of a graph clasper is the least number of disk-leaves and nodes of a component.
A connected graph clasper has one component, which contains every disk-leaf and every node, so
its `A`-degree is the number of all its disk-leaves and nodes.

## Main results

* `Clasper.GraphClasper.componentADegree_of_isConnected`: the count of the component of a point
  of a connected graph clasper.
* `Clasper.GraphClasper.aDegree_of_isConnected`: the `A`-degree of a connected graph clasper.
* `Clasper.GraphClasper.aDegree_le_componentADegree`: the `A`-degree is at most the count of
  each component.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- In a connected graph clasper the component of every point contains all the disk-leaves and
all the nodes. -/
theorem componentADegree_of_isConnected (G : GraphClasper o γ) (h : IsConnected G.carrier)
    {x : M} (hx : x ∈ G.carrier) :
    componentADegree G.carrier G.diskLeaf G.node x = G.numDiskLeaves + G.numNodes := by
  unfold componentADegree
  rw [h.isPreconnected.connectedComponentIn hx]
  have h1 : {d : Fin G.numDiskLeaves | G.diskLeaf d ⊆ G.carrier} = univ :=
    eq_univ_of_forall fun d => G.diskLeaf_subset_carrier d
  have h2 : {v : Fin G.numNodes | G.node v ⊆ G.carrier} = univ :=
    eq_univ_of_forall fun v => G.node_subset_carrier v
  rw [h1, h2, ncard_univ, ncard_univ, Nat.card_fin, Nat.card_fin]

/-- The `A`-degree of a connected graph clasper is the number of its disk-leaves plus the number
of its nodes. -/
theorem aDegree_of_isConnected (G : GraphClasper o γ) (h : IsConnected G.carrier) :
    G.aDegree = G.numDiskLeaves + G.numNodes := by
  obtain ⟨x, hx⟩ := h.nonempty
  have himage : componentADegree G.carrier G.diskLeaf G.node '' G.carrier =
      {G.numDiskLeaves + G.numNodes} := by
    ext m
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact G.componentADegree_of_isConnected h hy
    · rintro rfl
      exact ⟨x, hx, G.componentADegree_of_isConnected h hx⟩
  unfold GraphClasper.aDegree minComponentADegree
  rw [himage, csInf_singleton]

/-- The `A`-degree of a graph clasper is at most the number of disk-leaves and nodes of each of
its components. -/
theorem aDegree_le_componentADegree (G : GraphClasper o γ) {x : M} (hx : x ∈ G.carrier) :
    G.aDegree ≤ componentADegree G.carrier G.diskLeaf G.node x :=
  Nat.sInf_le (mem_image_of_mem _ hx)

/-- The `A`-degree of a graph clasper whose surface is empty is `0`. -/
theorem aDegree_of_carrier_eq_empty (G : GraphClasper o γ) (h : G.carrier = ∅) :
    G.aDegree = 0 := by
  unfold GraphClasper.aDegree minComponentADegree
  rw [h, image_empty, Nat.sInf_empty]

end GraphClasper

end Clasper
