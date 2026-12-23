/-
The components of a union of two connected graph claspers, and a simple strict graph clasper
whose two components have different degrees.
-/
import Canon.Clasper.GraphDegree
import Canon.Lemmas.Clasper.ADegree
import Canon.Lemmas.Clasper.BrokenLines
import Canon.Lemmas.Clasper.Forest
import Canon.Lemmas.Clasper.MoveDescent

/-!
# A graph clasper with components of different degrees

In the union of two connected graph claspers which are apart, the component of a point of one of
the two contains the disk-leaves and the nodes of that one, and no others.  The edge between two
disk-leaves under the Y-tree, for the set `Clasper.brokenLines`, is therefore a simple strict
graph clasper with one component of two disk-leaves and nodes and one component of four: its
components have the degrees `1` and `2`, and its degree is `1`.

## Main results

* `Clasper.GraphClasper.componentADegree_sum_left`, `componentADegree_sum_right`: the number of
  disk-leaves and nodes in the component of a point of a union of two connected graph claspers.
* `Clasper.ForestClasper.edgeUnderSimpleY_spec`: the edge under the Y-tree is strict and simple
  of degree `1`, and its two components have two and four disk-leaves and nodes.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {G₁ G₂ : GraphClasper o γ}
  (h : ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
    (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
    G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂)

/-- In the union of a connected graph clasper and a graph clasper apart from it, the component
of a point of the first contains the disk-leaves and the nodes of the first, and no others. -/
theorem componentADegree_sum_left (hconn : IsConnected G₁.carrier) {x : M}
    (hx : x ∈ G₁.carrier) :
    componentADegree (G₁.sum G₂ h).carrier (G₁.sum G₂ h).diskLeaf (G₁.sum G₂ h).node x =
      G₁.numDiskLeaves + G₁.numNodes := by
  obtain ⟨N₁, κ₁, N₂, κ₂, hκ₁, hκ₂, hd⟩ := id h
  show componentADegree (G₁.sum G₂ h).carrier (Fin.append G₁.diskLeaf G₂.diskLeaf)
    (Fin.append G₁.node G₂.node) x = _
  rw [carrier_sum]
  exact componentADegree_append_left hconn.isPreconnected hκ₁.isOpen hκ₂.isOpen hd
    hκ₁.carrier_subset_tube hκ₂.carrier_subset_tube G₁.diskLeaf_subset_carrier
    G₁.node_subset_carrier (fun d => ⟨G₂.diskLeaf_nonempty d, G₂.diskLeaf_subset_carrier d⟩)
    (fun v => ⟨G₂.node_nonempty v, G₂.node_subset_carrier v⟩) hx

/-- In the union of a graph clasper and a connected graph clasper apart from it, the component
of a point of the second contains the disk-leaves and the nodes of the second, and no others. -/
theorem componentADegree_sum_right (hconn : IsConnected G₂.carrier) {x : M}
    (hx : x ∈ G₂.carrier) :
    componentADegree (G₁.sum G₂ h).carrier (G₁.sum G₂ h).diskLeaf (G₁.sum G₂ h).node x =
      G₂.numDiskLeaves + G₂.numNodes := by
  obtain ⟨N₁, κ₁, N₂, κ₂, hκ₁, hκ₂, hd⟩ := id h
  show componentADegree (G₁.sum G₂ h).carrier (Fin.append G₁.diskLeaf G₂.diskLeaf)
    (Fin.append G₁.node G₂.node) x = _
  rw [carrier_sum, componentADegree_append_right hκ₁.isOpen hκ₂.isOpen hd
    hκ₁.carrier_subset_tube hκ₂.carrier_subset_tube G₂.diskLeaf G₂.node
    (fun d => ⟨G₁.diskLeaf_nonempty d, G₁.diskLeaf_subset_carrier d⟩)
    (fun v => ⟨G₁.node_nonempty v, G₁.node_subset_carrier v⟩) hx]
  exact G₂.componentADegree_of_isConnected hconn hx

end GraphClasper

namespace ForestClasper

open TreeClasper

/-- The edge between two disk-leaves under the Y-tree, for the set `brokenLines`, is a strict and
simple graph clasper of degree `1`.  The component of a point of the edge has two disk-leaves
and nodes, and the component of a point of the Y-tree has four: the two components have the
degrees `1` and `2`. -/
theorem edgeUnderSimpleY_spec :
    edgeUnderSimpleY.toGraphClasper.IsStrict ∧ edgeUnderSimpleY.toGraphClasper.IsSimple ∧
      edgeUnderSimpleY.toGraphClasper.strictDegree = 1 ∧
      (∀ x ∈ brokenEdge.carrier, componentADegree edgeUnderSimpleY.carrier
        edgeUnderSimpleY.diskLeaf edgeUnderSimpleY.node x = 2) ∧
      ∀ x ∈ (brokenY.raise fun _ => Iff.rfl).carrier, componentADegree edgeUnderSimpleY.carrier
        edgeUnderSimpleY.diskLeaf edgeUnderSimpleY.node x = 4 := by
  have hap := apart_brokenEdge_raise_brokenY
  have hconn : IsConnected brokenEdge.carrier := brokenEdge.isTree.1
  have hY : IsConnected (brokenY.raise fun _ => Iff.rfl).carrier :=
    (brokenY.raise fun _ => Iff.rfl).isTree.1
  have hadm : (brokenY.raise fun _ => Iff.rfl).toGraphClasper.IsAdmissible := fun x hx =>
    ⟨(⟨0, Nat.succ_pos 2⟩ : Fin 3), by
      rw [hY.isPreconnected.connectedComponentIn hx]
      exact GraphClasper.diskLeaf_subset_carrier _ _⟩
  have hle : brokenEdge.numDiskLeaves + brokenEdge.numNodes ≤
      (brokenY.raise fun _ => Iff.rfl).toGraphClasper.aDegree := by
    rw [GraphClasper.aDegree_of_isConnected _ hY]
    show 2 + 0 ≤ 3 + 1
    norm_num
  refine ⟨⟨GraphClasper.isAdmissible_sum_of_isConnected hap hconn Nat.two_pos hadm, rfl⟩,
    fun d => ?_, ?_, fun x hx => GraphClasper.componentADegree_sum_left hap hconn hx,
    fun x hx => GraphClasper.componentADegree_sum_right hap hY hx⟩
  · induction d using Fin.addCases with
    | left i =>
      have e : edgeUnderSimpleY.diskLeaf
          (Fin.castAdd (brokenY.raise fun _ => Iff.rfl).numDiskLeaves i) =
          brokenEdge.diskLeaf i := Fin.append_left _ _ i
      rw [e]
      exact isSimple_brokenEdge.2 i
    | right j =>
      have e : edgeUnderSimpleY.diskLeaf (Fin.natAdd brokenEdge.numDiskLeaves j) =
          (brokenY.raise fun _ => Iff.rfl).diskLeaf j := Fin.append_right _ _ j
      rw [e]
      exact (isSimple_brokenY.raise _).2 j
  · have hdeg : edgeUnderSimpleY.toGraphClasper.aDegree = 2 + 0 :=
      GraphClasper.aDegree_sum_of_isConnected hap hconn hle
    unfold GraphClasper.strictDegree
    rw [hdeg]
    norm_num

/-- The numbers of disk-leaves and nodes in the components of the edge under the Y-tree are `2`
and `4`. -/
theorem image_componentADegree_edgeUnderSimpleY :
    componentADegree edgeUnderSimpleY.carrier edgeUnderSimpleY.diskLeaf edgeUnderSimpleY.node ''
      edgeUnderSimpleY.carrier = {2, 4} := by
  obtain ⟨-, -, -, hl, hr⟩ := edgeUnderSimpleY_spec
  have hcar : edgeUnderSimpleY.carrier =
      brokenEdge.carrier ∪ (brokenY.raise fun _ => Iff.rfl).carrier :=
    GraphClasper.carrier_sum apart_brokenEdge_raise_brokenY
  obtain ⟨x₁, hx₁⟩ := brokenEdge.isTree.1.nonempty
  obtain ⟨x₂, hx₂⟩ := (brokenY.raise fun _ => Iff.rfl).isTree.1.nonempty
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hcar] at hx
    rcases hx with hx | hx
    · exact Or.inl (hl x hx)
    · exact Or.inr (hr x hx)
  · rintro (rfl | rfl)
    · exact ⟨x₁, hcar ▸ Or.inl hx₁, hl x₁ hx₁⟩
    · exact ⟨x₂, hcar ▸ Or.inr hx₂, hr x₂ hx₂⟩

end ForestClasper

end Clasper
