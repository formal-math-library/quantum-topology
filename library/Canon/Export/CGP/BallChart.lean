import Canon.Manifold.Orientation.Euclidean
import Canon.RibbonGraph.InManifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Ball charts at points of a ribbon graph

Charts of an oriented 3-manifold around points of a ribbon graph in which the graph is a cone
near its centre.

## Main definitions

* `Export.IsBallChart`: a ball chart of a manifold with a ribbon graph.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The map `φ : ℝ³ → M` is a ball chart of the oriented 3-manifold `(M, o)` with the ribbon
graph `T`: an orientation-preserving smooth embedding of space whose centre `φ 0` lies on the
graph and in whose closed ball of radius `4` the graph is a cone with the centre as apex: with
each of its points there the graph contains the whole radius of the ball through that point.

See more: standard textbooks
Convention: the cut-out ball has radius `4`; the embedding is an injective local diffeomorphism of all of `ℝ³`; a cone in the ball is a set that contains every non-negative multiple in the ball of each of its points there, so it is made of whole radii. -/
def IsBallChart (T : RibbonGraphB.InManifold C o) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
    (Manifold.Orientation.euclidean 3).Preserves o φ ∧ φ 0 ∈ T.support ∧
    ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4, φ v ∈ T.support →
      ∀ t : ℝ, 0 ≤ t → t • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4 →
        φ (t • v) ∈ T.support

end Export

end
