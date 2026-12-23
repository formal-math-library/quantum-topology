/-
The boundary of a manifold is locally homeomorphic to the whole Euclidean space of one dimension
less.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Euclidean neighbourhoods in the boundary of a manifold

## Main results

* `Export.notMem_boundary_iff_exists_open_homeomorph`: in a manifold, a point lies outside the
  boundary exactly when it has an open neighbourhood homeomorphic to an open subset of `ℝⁿ`.
* `Export.exists_euclidean_nhds_boundary`: a boundary point of an `(n + 1)`-dimensional space has
  an open neighbourhood in the boundary homeomorphic to the whole of `ℝⁿ`.
* `Export.boundary_boundary_eq_empty`: the boundary has no boundary of its own.
-/

open Set Topology

namespace Export

variable {X : Type*} [TopologicalSpace X]

/-- In a manifold a point is outside the boundary exactly when some open neighbourhood of it is
homeomorphic to an open subset of `ℝⁿ`. -/
theorem notMem_boundary_iff_exists_open_homeomorph {n : ℕ} [NeZero n]
    (h : TopManifold.IsTopologicalManifold n X) (x : X) :
    x ∉ TopManifold.boundary n X ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  rw [h.mem_boundary_iff, not_not]
  constructor
  · rintro ⟨Ψ, hΨ⟩
    exact ⟨Ψ.source, Ψ.open_source, hΨ, Ψ.target, Ψ.open_target,
      ⟨Ψ.toHomeomorphSourceTarget⟩⟩
  · rintro ⟨U, hU, hx, V, hV, hUV⟩
    exact TopManifold.exists_nhds_homeomorph_iff.1 ⟨U, hU.mem_nhds hx, V, hV, hUV⟩

/-- A boundary point has an open neighbourhood in the boundary which is homeomorphic to the whole
Euclidean space of one dimension less: a small ball in a restricted chart. -/
theorem exists_euclidean_nhds_boundary {n : ℕ} (x : TopManifold.boundary (n + 1) X) :
    ∃ U : Set (TopManifold.boundary (n + 1) X), IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) :=
  TopManifold.exists_isOpen_homeomorph_euclideanSpace_iff.2 (TopManifold.exists_chart_boundary x)

/-- The boundary, as a space of one dimension less, has empty boundary. -/
theorem boundary_boundary_eq_empty {n : ℕ} [NeZero n] :
    TopManifold.boundary n (TopManifold.boundary (n + 1) X) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart TopManifold.exists_chart_boundary

end Export
