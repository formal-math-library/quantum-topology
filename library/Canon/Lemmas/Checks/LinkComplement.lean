/-
The complement of a link of the 3-sphere is the interior of a compact exterior.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The complement of a link and its exterior

For a link `L` of the 3-sphere and every tubular neighbourhood of `L`, with open part `N`, the
exterior `S³ - N` is compact and bounded by one torus for each component, and the complement
`S³ - L` is homeomorphic to its interior.

## Main statement

* `Checks.LinkComplement.exists_homeomorph_interior`
-/

open scoped Manifold
open Knot Metric

namespace Checks.LinkComplement

/-- The complement of a link `L` of the 3-sphere is homeomorphic to the interior of `S³ - N`, for
an open neighbourhood `N` of `L` that is a union of open solid tori around the components.  The
set `S³ - N` is compact, and its boundary is a disjoint union of tori, one for each component. -/
theorem exists_homeomorph_interior {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ T : Tube L, L.carrier ⊆ T.openTube ∧ IsOpen T.openTube ∧ IsCompact T.openTubeᶜ ∧
      frontier T.openTubeᶜ = ⋃ i, T.boundaryTorus i ∧
      (∀ i, Nonempty (T.boundaryTorus i ≃ₜ Circle × Circle)) ∧
      (Pairwise fun i j => Disjoint (T.boundaryTorus i) (T.boundaryTorus j)) ∧
      Nonempty (L.complement ≃ₜ interior T.openTubeᶜ) := by
  obtain ⟨T⟩ := Tube.nonempty_sphere L
  refine ⟨T, ?_, T.isOpen_openTube, T.isCompact_exterior, T.frontier_exterior,
    T.nonempty_homeomorph_boundaryTorus, fun i j h => T.disjoint_boundaryTorus h,
    T.nonempty_complement_homeomorph_interior_exterior⟩
  rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
  rw [← T.core i t, T.apply_mem_openTube_iff]
  simp

end Checks.LinkComplement
