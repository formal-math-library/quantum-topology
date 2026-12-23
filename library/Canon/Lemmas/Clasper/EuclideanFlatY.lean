/-
The flat Y-clasper in Euclidean space.
-/
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.GraphTransport

/-!
# The flat Y-clasper in Euclidean space

## Main results

* `Clasper.exists_flatY_euclidean`: a graph clasper with a node, three leaves and three edges, whose
  star charts do not turn the bands over.
-/

open scoped Manifold ContDiff

namespace Clasper

/-- **The flat Y-clasper in Euclidean space.** -/
theorem exists_flatY_euclidean : ∃ (G : GraphClasper (Manifold.Orientation.euclidean 3)
      (∅ : Set (EuclideanSpace ℝ (Fin 3))))
      (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes →
        ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
    IsAtlas (Manifold.Orientation.euclidean 3) ∅ G.leaf G.diskLeaf G.node G.edge ends
      (fun _ => false) χ ∧
    G.numLeaves = 3 ∧ G.numDiskLeaves = 0 ∧ G.numNodes = 1 ∧ G.numEdges = 3 := by
  have h := (isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) fun _ _ => id).map
    (γ' := (∅ : Set (EuclideanSpace ℝ (Fin 3)))) modelToEuclidean.contDiff.contMDiff
    modelToEuclidean.injective preserves_modelToEuclidean
    (fun _ => BoundarylessManifold.isInteriorPoint) fun _ => Iff.rfl
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h⟩, _, _, h, rfl, rfl, rfl, rfl⟩

end Clasper
