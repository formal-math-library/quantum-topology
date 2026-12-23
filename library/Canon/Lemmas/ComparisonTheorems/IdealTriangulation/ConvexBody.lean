/-
Compact convex bodies are manifolds with boundary.
-/
import Canon.Lemmas.TopManifold.Basic

/-!
# Compact convex bodies are manifolds with boundary

A compact convex set with interior points in `ℝⁿ` is homeomorphic to the closed unit ball, so it is
an `n`-manifold, and it has boundary points.

## Main results

* `ComparisonTheorems.IdealTriangulation.isTopologicalManifold_of_convex`
* `ComparisonTheorems.IdealTriangulation.nonempty_boundary_of_convex`
-/

open Metric Set TopManifold

namespace ComparisonTheorems.IdealTriangulation

variable {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} (hc : Convex ℝ P) (hP : IsCompact P)
  (hne : (interior P).Nonempty)
include hc hP hne

/-- A compact convex set with interior points is homeomorphic to the closed unit ball. -/
theorem nonempty_homeomorph_closedBall_of_convex :
    Nonempty (P ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨h, -, h₂, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hP.isBounded
  rw [hP.isClosed.closure_eq] at h₂
  exact ⟨(h.image P).trans (Homeomorph.setCongr h₂)⟩

variable [NeZero n]

/-- **A compact convex set with interior points is a manifold.** -/
theorem isTopologicalManifold_of_convex : IsTopologicalManifold n P := by
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_convex hc hP hne
  exact isTopologicalManifold_closedBall.of_homeomorph e.symm

/-- **A compact convex set with interior points has boundary points.** -/
theorem nonempty_boundary_of_convex : (boundary n P).Nonempty := by
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_of_convex hc hP hne
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin n)))).2
    (zero_le_one' ℝ)
  rw [← preimage_boundary e, boundary_closedBall]
  exact ⟨e.symm ⟨v, sphere_subset_closedBall hv⟩, by simpa using hv⟩

end ComparisonTheorems.IdealTriangulation
