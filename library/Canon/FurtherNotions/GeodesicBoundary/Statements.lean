/-
Hyperbolic 3-manifolds with totally geodesic boundary are orbit spaces of convex regions.
-/
import Canon.Hyperbolic.GeodesicBoundary.PathMetric
import Canon.Topology.UniversalCover

/-!
# Uniformisation of hyperbolic 3-manifolds with totally geodesic boundary

A hyperbolic 3-manifold with totally geodesic boundary can be given by charts into half-spaces of
hyperbolic 3-space `H³`, or as the orbit space of a convex region of `H³` that is bounded by planes.

## Main statements

* `ComparisonTheorems.GeodesicBoundary.exists_isComplete_iff_nonempty_geodesicBoundaryStructure`: the two
  notions agree for complete manifolds with non-empty boundary.
-/

open Set Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

universe u v

/-- **Complete hyperbolic 3-manifolds with totally geodesic boundary are orbit spaces of convex
regions.** A topological space `M` has the structure of a complete hyperbolic 3-manifold with
non-empty totally geodesic boundary, given by charts into half-spaces, if and only if it is
homeomorphic to the orbit space `D/Γ` of a closed convex region `D` of `H³`, with interior points
and with a non-empty frontier that is made of planes, by a group `Γ` of isometries that preserves
`D` and acts freely and properly discontinuously.

More precisely, let `S` be a complete structure on `M`.  Then `M` has a universal covering, and for
every universal covering `p : E → M` there is a developing map.  Each developing map `dev` is an
isometry onto its image, a homeomorphism that preserves distances, and it has exactly one holonomy.
The image of `dev` is such a region `D`, the image of the holonomy is the group `Γ` of this region,
and `M` is isometric to `D/Γ` by the map that sends `p x` to the orbit of `dev x`.  The frontier of
`D` is a union of pairwise disjoint planes, and each of them is a lift of a component `C` of the
boundary of `M`: its preimage under `dev` is a component of the preimage of `C` under `p`, and `p`
maps it onto `C`.

Conversely, let `M` be identified with the orbit space `D/Γ` of such a region.  Then `M` has the
structure of a complete hyperbolic 3-manifold with totally geodesic boundary whose charts are, near
each point of `D`, the inverse of the projection from `D` to `M`, up to isometries of `H³`; any two
charts differ by one isometry on the whole overlap of their domains; and the boundary is the image
of the frontier of `D`.  For `M = D/Γ` this is the structure of the orbit space, and in general it
is the structure that the homeomorphism of `M` with `D/Γ` carries over.

Catalogue: qt-thm-w-std-bridge-1-11-geodesic-boundary-structure
First proved or stated (we believe): Standard. -/
theorem exists_isComplete_iff_nonempty_geodesicBoundaryStructure (M : Type u)
    [TopologicalSpace M] :
    ((∃ S : HyperbolicManifold M, S.IsComplete) ↔ Nonempty (GeodesicBoundaryStructure M)) ∧
    (∀ S : HyperbolicManifold M, S.IsComplete →
      (∀ x₀ : M, ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, M)) (e₀ : E),
        IsUniversalCovering p e₀ x₀) ∧
      ∀ (E : Type v) [TopologicalSpace E] (p : C(E, M)) (e₀ : E) (x₀ : M),
        IsUniversalCovering p e₀ x₀ →
        (∃ dev, S.IsDevelopingMap p dev) ∧
        ∀ dev : E → H3, S.IsDevelopingMap p dev →
          Topology.IsEmbedding dev ∧ (∀ x y, S.pathEDist p x y = edist (dev x) (dev y)) ∧
          (∃! hol, S.IsHolonomy p dev hol) ∧
          (∀ hol, S.IsHolonomy p dev hol →
            (∃ T : GeodesicBoundaryStructure M, region T = range dev ∧
              hol.range = T.Γ ∧ ∀ x, ∃ h, regionProj T ⟨dev x, h⟩ = p x) ∧
            ∀ x y, S.pathEDist (.id M) (p x) (p y) = orbitEDist hol.range (dev x) (dev y)) ∧
          ∃ W : Set (Set H3), ⋃₀ W = frontier (range dev) ∧ W.PairwiseDisjoint id ∧
            ∀ P ∈ W, IsPlane P ∧ ∃ x, p x ∈ S.boundary ∧
              dev ⁻¹' P = connectedComponentIn (p ⁻¹' connectedComponentIn S.boundary (p x)) x ∧
              p '' (dev ⁻¹' P) = connectedComponentIn S.boundary (p x)) ∧
    ∀ T : GeodesicBoundaryStructure M, ∃ S : HyperbolicManifold M,
      S.IsDevelopingMap (regionProj T) Subtype.val ∧
      (∀ φ ∈ S.atlas, ∀ ψ ∈ S.atlas, ∃ g : H3 ≃ᵢ H3, ∀ x ∈ φ.source ∩ ψ.source, ψ x = g (φ x)) ∧
      S.IsComplete ∧ S.boundary = regionProj T '' (Subtype.val ⁻¹' frontier (region T)) :=
  sorry

end ComparisonTheorems.GeodesicBoundary
