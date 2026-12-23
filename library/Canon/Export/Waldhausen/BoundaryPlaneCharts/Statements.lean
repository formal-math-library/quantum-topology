/-
The boundary of a 3-manifold is a surface without boundary: statement.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The boundary of a 3-manifold

For a topological 3-manifold with boundary, the boundary is described by neighbourhoods and is
locally Euclidean of dimension two.
-/

namespace Export

open TopManifold

/-- Let `M` be a topological 3-manifold with boundary and `∂M` the set of points that a chart to
the closed half-space sends to the bounding plane.

1. A point lies in `∂M` exactly when none of its open neighbourhoods is homeomorphic to an open
   subset of `ℝ³`.
2. In the subspace topology every point of `∂M` has an open neighbourhood homeomorphic to `ℝ²`.
3. The space `∂M` has no boundary points as a space of dimension two.

Catalogue: qt-thm-w-export-hasplanecharts-manifoldboundary -/
theorem hasPlaneCharts_manifoldBoundary {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) :
    (∀ x : M, x ∈ boundary 3 M ↔ ¬ ∃ (U : Set M) (V : Set (EuclideanSpace ℝ (Fin 3))),
        IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)) ∧
      (∀ x : boundary 3 M, ∃ U : Set (boundary 3 M), IsOpen U ∧ x ∈ U ∧
        Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2))) ∧
      boundary 2 (boundary 3 M) = ∅ :=
  sorry

end Export
