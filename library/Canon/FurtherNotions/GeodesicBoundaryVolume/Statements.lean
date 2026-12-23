/-
Statement: hyperbolic structures with totally geodesic boundary by charts and by orbit spaces.
-/
import Canon.FurtherNotions.GeodesicBoundaryVolume
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Compact hyperbolic 3-manifolds with totally geodesic boundary

A hyperbolic structure with totally geodesic boundary on a compact 3-manifold is an atlas of charts
in closed half-spaces of hyperbolic 3-space `H³`. The library also has such manifolds in the form of
orbit spaces of convex regions of `H³` that are bounded by totally geodesic planes. This file states
that the two forms agree, with their boundaries and volumes.
-/

open MeasureTheory
open Hyperbolic (GeodesicBoundaryStructure)
open scoped Manifold

namespace ComparisonTheorems.GeodesicBoundary

/-- **Compact hyperbolic 3-manifolds with totally geodesic boundary are orbit spaces of convex
regions.** Let `M` be a compact connected Hausdorff 3-manifold with non-empty boundary. Then `M` has
a hyperbolic structure with totally geodesic boundary, given by charts in closed half-spaces of
hyperbolic 3-space, if and only if it is the orbit space of a closed convex region `D` of `H³` that
is bounded by totally geodesic planes, by a group `G` of isometries that maps `D` to itself and acts
freely and properly discontinuously.

More precisely, to each structure `S` of the first kind belongs a structure `Q` of the second kind,
and to each `Q` an `S`: the projection from `D` to `M`, read in the charts of `S`, is near each
point an isometry of `H³`. Whenever `S` and `Q` belong together, the projection maps the frontier of
`D` onto the boundary of `M`; there is exactly one Borel measure on `M` that all charts carry to the
hyperbolic volume; and the volume of `M` is the hyperbolic volume of every Borel fundamental set for
`G` in `D`.

Catalogue: qt-thm-w-std-bridge-2-35-chen-yang-volume-conjecture
First proved or stated (we believe): Chen, Yang (2018), Volume conjectures for the Reshetikhin–Turaev and the Turaev–Viro invariants [states the conjecture, not this equivalence]. -/
theorem nonempty_atlas_iff_nonempty_geodesicBoundaryStructure {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (hM : ((𝓡∂ 3).boundary M).Nonempty) :
    (Nonempty (Atlas M) ↔ Nonempty (GeodesicBoundaryStructure M)) ∧
    (∀ S : Atlas M, ∃ Q : GeodesicBoundaryStructure M,
      S.IsDevelopingMap (regionProj Q) Subtype.val) ∧
    (∀ Q : GeodesicBoundaryStructure M, ∃ S : Atlas M,
      S.IsDevelopingMap (regionProj Q) Subtype.val) ∧
    ∀ (S : Atlas M) (Q : GeodesicBoundaryStructure M),
      S.IsDevelopingMap (regionProj Q) Subtype.val →
        regionProj Q '' (Subtype.val ⁻¹' frontier (region Q)) = (𝓡∂ 3).boundary M ∧
        (∃! μ, S.IsVolume μ) ∧
        ∀ μ, S.IsVolume μ → ∀ F, IsBorelFundamentalSet Q.Γ (region Q) F →
          μ Set.univ = volume F := sorry

end ComparisonTheorems.GeodesicBoundary
