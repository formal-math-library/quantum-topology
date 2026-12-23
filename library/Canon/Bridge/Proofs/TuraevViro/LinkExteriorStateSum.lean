/-
Triangulations and SO(3) state sums of the exteriors of links of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Existence
import Canon.TuraevViro.InvariantSO3

/-!
# Triangulations of link exteriors

The exterior of a tube of a link of the 3-sphere is a compact smooth manifold with boundary, so it
has triangulations, and their SO(3) state sums are those of a homeomorphic space in the other
part of the library.

## Main results

* `Knot.Tube.nonempty_gluedTetrahedra`
* `Knot.Tube.invariantSO3_eq_of_forall_other`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of every tube of a link of the 3-sphere has a triangulation. -/
theorem nonempty_gluedTetrahedra (T : Tube L) :
    Nonempty (TuraevViro.GluedTetrahedra ↥T.exterior) := by
  obtain ⟨cs, hM, -, -⟩ := T.exists_linkExteriorAtlas
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  obtain ⟨G⟩ := Canon.nonempty_gluedTriangulation ↥T.exterior
  exact TuraevViro.GluedTetrahedra.nonempty_of_homeomorph _ G.homeomorph

/-- A value of all the SO(3) state sums of the other part of the library on a space homeomorphic to an
exterior is that of every triangulation of the exterior. -/
theorem invariantSO3_eq_of_forall_other (T : Tube L)
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (e : ↥T.exterior ≃ₜ ↥S) {r : ℕ}
    (hr : 2 ≤ r) {A : ℂˣ} {x : ℂ}
    (h : ∀ G : Canon.GluedTriangulation ↥S, G.so3TuraevViroSum r (A ^ 2) = x)
    (G : TuraevViro.GluedTetrahedra ↥T.exterior) : G.invariantSO3 r A = x := by
  obtain ⟨cs, hM, -, -⟩ := T.exists_linkExteriorAtlas
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  exact (G.turaevViroSO3_eq_other_of_homeomorph e
    (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace.of_homeomorph e) hr A).trans (h _)

end Knot.Tube

end
