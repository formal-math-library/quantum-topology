/-
Irreducible open subsets have smooth spheres bounding smooth balls: proof.
-/
import Canon.Export.Waldhausen.SpheresBoundBalls.Statements
import Canon.Bridge.Proofs.Export.Waldhausen.IrreducibleBalls
import Canon.Lemmas.Export.Waldhausen.SurfaceInOpen

/-!
# Spheres in irreducible open subsets: the proof
-/

open scoped Manifold ContDiff

namespace Export

/-- Spheres in an irreducible open subset of an oriented smooth 3-manifold bound balls in it.

Route: the first part unfolds the definition: surfaces and balls pass between the open
submanifold and the manifold (`Export.bounds_of_bounds_opens`). The second is the older theorem
`Canon.Chartwise.spheresBoundBalls_of_isIrreducible`, reached through
`Export.exists_smoothBall_of_isIrreducible`: a smooth sphere is a regular zero set
(`Export.exists_regularFunction_of_isSmoothSurface`) and the chart ball is a handlebody of genus
zero (`Export.isSmoothHandlebody_closedBall_of_chart`). Departure: as the open set need not be
second countable, that theorem is applied to a copy of space around the sphere inside it
(`Export.exists_space_around_sphere`). -/
theorem spheresBoundBalls_of_isIrreducible_proved {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) (O : TopologicalSpace.Opens N) :
    (Manifold3.IsSmoothlyIrreducible O →
        ∀ S : Set N, S ⊆ O → Manifold3.IsSmoothlyEmbeddedSphere S →
          ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S) ∧
      (Manifold3.IsIrreducible O →
        ∀ S : Set N, S ⊆ O → Manifold3.IsSmoothlyEmbeddedSphere S →
          ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S) :=
  ⟨fun h _ hSO hS => bounds_of_bounds_opens O (fun T hT he => h T ⟨hT, he⟩) hSO hS.1 hS.2,
    fun hirr _ hSO hS => exists_smoothBall_of_isIrreducible o hirr hSO hS.1 hS.2⟩

end Export
