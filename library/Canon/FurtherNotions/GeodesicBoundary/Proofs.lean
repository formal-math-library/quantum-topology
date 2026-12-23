/-
Proof that hyperbolic 3-manifolds with totally geodesic boundary are orbit spaces of convex regions.
-/
import Canon.Lemmas.GeodesicBoundary.Components
import Canon.Lemmas.GeodesicBoundary.Converse
import Canon.Lemmas.GeodesicBoundary.Forward
import Canon.FurtherNotions.GeodesicBoundary.Statements

/-!
# Uniformisation of hyperbolic 3-manifolds with totally geodesic boundary: proof

The developing map of the universal covering of a complete manifold with totally geodesic boundary
is an isometry onto a convex region of hyperbolic 3-space that is bounded by planes, and the
manifold is the orbit space of this region by the holonomy group
(`ComparisonTheorems.GeodesicBoundary.Atlas.IsComplete.exists_structure`).  Conversely, the local inverses
of the projection from such a region are charts of the orbit space
(`ComparisonTheorems.GeodesicBoundary.exists_hyperbolicManifold`).
-/

open Set Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary

universe u v

/-- **Complete hyperbolic 3-manifolds with totally geodesic boundary are orbit spaces of convex
regions.** A space is a complete hyperbolic 3-manifold with non-empty totally geodesic boundary if
and only if it is an orbit space of a convex region of `H³` that is bounded by planes.  The
developing map and the holonomy of such a manifold give the region and the group, and the structure
of an orbit space is given by the local inverses of the projection.

Route: Thurston, Sections 3.5 and 8.3.  Existence of the developing map and its uniqueness up to
isometries are `ComparisonTheorems.GeodesicBoundary.exists_isDeveloping` and
`ComparisonTheorems.GeodesicBoundary.IsDeveloping.exists_isometry`, the holonomy is
`ComparisonTheorems.GeodesicBoundary.IsDeveloping.existsUnique_hol`.  Proposition 8.3.2 with the local
criterion that follows it, that a complete locally convex manifold develops homeomorphically onto a
convex set, is `ComparisonTheorems.GeodesicBoundary.IsLocalSide.isometry` and
`ComparisonTheorems.GeodesicBoundary.IsLocalSide.convex_range`.  Departure: a path is not straightened by
repeated subdivision; the theorem of Hopf and Rinow
(`ComparisonTheorems.GeodesicBoundary.HasPointsBetween.properSpace`) gives a shortest path, and the
developing map sends it to a local geodesic of `H³`, which is a geodesic.  The source gives no proof
for the rest: the frontier of the region is made of planes by
`ComparisonTheorems.GeodesicBoundary.IsLocalSide.exists_plane`, and these are the lifts of the boundary
components by `ComparisonTheorems.GeodesicBoundary.exists_planes`; the manifold is the orbit space by
`ComparisonTheorems.GeodesicBoundary.IsLocalSide.exists_structure`; the charts and the metric of an orbit
space are `ComparisonTheorems.GeodesicBoundary.exists_charts` and
`ComparisonTheorems.GeodesicBoundary.exists_metricSpace`. -/
theorem exists_isComplete_iff_nonempty_geodesicBoundaryStructure_proved (M : Type u)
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
      S.IsComplete ∧ S.boundary = regionProj T '' (Subtype.val ⁻¹' frontier (region T)) := by
  have hcover : ∀ (S : HyperbolicManifold M) (x₀ : M),
      ∃ (E : Type u) (_ : TopologicalSpace E) (p : C(E, M)) (e₀ : E),
        IsUniversalCovering p e₀ x₀ := fun S x₀ => by
    have := S.connectedSpace
    obtain ⟨E, _, p, hp, hsurj, hE⟩ :=
      exists_universalCovering S.isHalfSpaceAtlas.isSideChart S.isHalfSpaceAtlas.exists_mem_source
    obtain ⟨e₀, he₀⟩ := hsurj x₀
    exact ⟨E, _, ⟨p, hp.continuous⟩, e₀, hp, hE, he₀⟩
  refine ⟨⟨fun ⟨S, hS⟩ => ?_, fun ⟨T⟩ => ?_⟩, fun S hS => ⟨hcover S, ?_⟩, exists_hyperbolicManifold⟩
  · have := S.connectedSpace
    have := S.t2Space
    obtain ⟨E, _, p, e₀, hp⟩ := hcover S (Classical.arbitrary M)
    obtain ⟨dev, hdev⟩ := S.exists_isDevelopingMap hp
    obtain ⟨hol, hhol, -⟩ := Atlas.existsUnique_isHolonomy hdev
    obtain ⟨-, T, -⟩ := hS.exists_structure S.boundary_nonempty hhol
    exact ⟨T⟩
  · obtain ⟨S, -, -, hS, -⟩ := exists_hyperbolicManifold T
    exact ⟨S, hS⟩
  · intro E _ p e₀ x₀ hp
    have := S.connectedSpace
    have := S.t2Space
    refine ⟨S.exists_isDevelopingMap hp, fun dev hdev => ?_⟩
    obtain ⟨hol, hhol, huniq⟩ := Atlas.existsUnique_isHolonomy hdev
    obtain ⟨hemb, T, hT, hΓ, hproj⟩ := hS.exists_structure S.boundary_nonempty hhol
    have h := isDevelopment_regionProj hdev.isDevelopment hemb.isInducing hT hproj
    refine ⟨hemb, hS.pathEDist_eq hdev, ⟨hol, hhol, huniq⟩, fun hol' h' => ?_,
      exists_planes T hemb hT hproj (boundary_eq_image_frontier h)⟩
    obtain rfl := huniq hol' h'
    refine ⟨⟨T, hT, hΓ, hproj⟩, fun x y => ?_⟩
    obtain ⟨hx, hx'⟩ := hproj x
    obtain ⟨hy, hy'⟩ := hproj y
    rw [← hx', ← hy', pathEDist_id_eq_orbitEDist h, hΓ]

end ComparisonTheorems.GeodesicBoundary
