/-
The boundary of a 3-manifold is a surface without boundary: proof.
-/
import Canon.Export.Waldhausen.BoundaryPlaneCharts.Statements
import Canon.Lemmas.Export.Waldhausen.BoundaryPlane

/-!
# The boundary of a 3-manifold

The proof of `Export.hasPlaneCharts_manifoldBoundary`.
-/

namespace Export

open TopManifold

/-- The boundary of a 3-manifold is described by neighbourhoods and is locally a plane.

Route: invariance of domain enters as `TopManifold.notMem_boundary_of_mem_source`, through
`Export.notMem_boundary_iff_exists_open_homeomorph` and
`TopManifold.boundary_eq_empty_of_forall_exists_chart`; plane neighbourhoods are balls in the
charts of `TopManifold.exists_chart_boundary`, which are half-space charts restricted to the
boundary. -/
theorem hasPlaneCharts_manifoldBoundary_proved {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) :
    (∀ x : M, x ∈ boundary 3 M ↔ ¬ ∃ (U : Set M) (V : Set (EuclideanSpace ℝ (Fin 3))),
        IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V)) ∧
      (∀ x : boundary 3 M, ∃ U : Set (boundary 3 M), IsOpen U ∧ x ∈ U ∧
        Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2))) ∧
      boundary 2 (boundary 3 M) = ∅ := by
  refine ⟨fun x => ?_, fun x => exists_euclidean_nhds_boundary x, boundary_boundary_eq_empty⟩
  rw [← not_iff_not, not_not, notMem_boundary_iff_exists_open_homeomorph hM x]
  exact ⟨fun ⟨U, hU, hx, V, hV, h⟩ => ⟨U, V, hU, hx, hV, h⟩,
    fun ⟨U, V, hU, hx, hV, h⟩ => ⟨U, hU, hx, V, hV, h⟩⟩

end Export
