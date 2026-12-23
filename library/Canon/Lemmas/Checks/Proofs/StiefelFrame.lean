/-
Metrics on closed oriented three-manifolds have orthonormal frames.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.SeibergWitten.Chambers.OrthonormalFrame

/-!
# Orthonormal frames of three-manifolds

Stiefel proved that the tangent bundle of a closed oriented three-manifold is trivial.  So every
Riemannian metric on such a manifold is that of an oriented frame, in which it is orthonormal.

## Main results

* `Checks.StiefelFrame.exists_orthonormal`
-/

open scoped Manifold ContDiff

namespace Checks.StiefelFrame

/-- **Every metric has an oriented orthonormal frame.**  For every smooth Riemannian metric on a
closed oriented three-manifold, connected or not, there are three smooth vector fields that form
a positive orthonormal basis at every point. -/
theorem exists_orthonormal {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃ e : InstantonFloer.Closed.OrientedFrame o,
      ∀ x i j, g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0 := by
  obtain ⟨f⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace o
  obtain ⟨e, he, hg, ho⟩ :=
    SeibergWitten.exists_orthonormal_frame_orientation g o f.isFrame f.positive
  exact ⟨⟨e, he, ho⟩, hg⟩

end Checks.StiefelFrame
