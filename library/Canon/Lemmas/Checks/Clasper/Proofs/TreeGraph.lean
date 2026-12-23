/-
Tree claspers are the graph claspers whose graph is a tree.
-/
import Canon.Bridge.Proofs.Clasper.TreeIncidence
import Canon.Lemmas.Clasper.TreeCount

/-!
# Tree claspers and trees

A graph clasper is drawn as a graph: its vertices are the leaves, disk-leaves and nodes, and its
edges join them.  `Clasper.GraphClasper.IsTree` asks that the surface is connected and the union of
the nodes and the edges simply connected.  This means that the graph is a tree.

## Main statements

* `Checks.ClasperTree.isTree_iff`
-/

open Clasper
open scoped Manifold

namespace Checks.ClasperTree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A graph clasper in a Hausdorff manifold is a tree clasper if and only if its graph, whose
vertices are the leaves, the disk-leaves and the nodes, is a tree, and no two edges join the same
vertices. -/
theorem isTree_iff (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    G.IsTree ↔ (incidenceGraph ends).IsTree ∧
      Nat.card (incidenceGraph ends).edgeSet = G.numEdges := by
  have hV : Nat.card (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) =
      G.numLeaves + G.numDiskLeaves + G.numNodes := by
    simp [Nat.card_eq_fintype_card, add_assoc]
  constructor
  · intro hG
    have hc := h.connected_incidenceGraph hG.1
    have h1 := hG.numEdges_add_one
    have h2 := card_edgeSet_incidenceGraph_le ends
    have h3 := hc.card_vert_le_card_edgeSet_add_one
    have h4 : Nat.card (incidenceGraph ends).edgeSet = G.numEdges := by omega
    exact ⟨SimpleGraph.isTree_iff_connected_and_card.2 ⟨hc, by omega⟩, h4⟩
  · rintro ⟨hT, hE⟩
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 hT).2
    exact GraphClasper.isTree_of_incidence h hT.connected (by omega)

end Checks.ClasperTree
