/-
Proof: hyperbolic structures with totally geodesic boundary by charts and by orbit spaces.
-/
import Canon.Lemmas.GeodesicBoundary.FrontierImage
import Canon.Lemmas.GeodesicBoundary.GXStructure
import Canon.Lemmas.GeodesicBoundary.OfAtlas
import Canon.Lemmas.GeodesicBoundary.UniversalCovering
import Canon.Lemmas.GeodesicBoundary.Volume
import Canon.FurtherNotions.GeodesicBoundaryVolume.Statements
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Compact hyperbolic 3-manifolds with totally geodesic boundary: proof

The developing map of a compact hyperbolic manifold with totally geodesic boundary is an isometry of
the universal cover onto a closed convex region of `H³` that is bounded by totally geodesic planes.
The group of deck transformations acts on this region, and the manifold is the orbit space.

## Main results

* `ComparisonTheorems.GeodesicBoundary.nonempty_atlas_iff_nonempty_geodesicBoundaryStructure_proved`
-/

open Hyperbolic MeasureTheory Set Topology
open scoped Manifold

namespace ComparisonTheorems.GeodesicBoundary

/-- Proof of `nonempty_atlas_iff_nonempty_geodesicBoundaryStructure`.

Route: Thurston, Section 8.3.  That the developing map is an isometry onto a closed convex region is
`IsDeveloping.isometry`, and the region with its group is `exists_structure_of_compactSpace`; the
boundary of the manifold is found in a chart by `mem_modelBoundary_iff`.  In the other direction the
charts are local inverses of the projection (`exists_atlas`).  The volume measure is glued from the
charts (`GeodesicVolume.existsUnique_volume`), and cutting a fundamental set into small pieces gives
its total mass (`GeodesicVolume.measure_univ_eq_volume_of_orbits`). -/
theorem nonempty_atlas_iff_nonempty_geodesicBoundaryStructure_proved {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M]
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
          μ Set.univ = volume F := by
  have ht : ∀ S : Atlas M, ∀ φ ∈ S.toGXStructure.atlas, ∃ (U : Set UpperHalfSpace)
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace), IsOpen U ∧ φ.target = U ∩ g '' side := by
    intro S φ hφ
    obtain ⟨_, ⟨g, rfl⟩, U, hU, h⟩ := S.exists_halfSpace _ hφ
    exact ⟨U, g, hU, h⟩
  have h1 : ∀ S : Atlas M, ∃ Q : GeodesicBoundaryStructure M,
      S.IsDevelopingMap (regionProj Q) Subtype.val := by
    intro S
    obtain ⟨x, hx⟩ := hM
    obtain ⟨φ, hφ, hxφ⟩ := S.toGXStructure.exists_mem_source x
    obtain ⟨U, g, hU, hφt⟩ := ht S φ hφ
    refine (exists_structure_of_compactSpace ⟨S.toGXStructure.isOpen_source, fun φ hφ => ?_,
      S.toGXStructure.exists_mem_source, S.toGXStructure.transition⟩
      ⟨φ, hφ, x, hxφ, fun h => ?_⟩).imp fun _ h =>
        isDevelopingMap_regionProj (Atlas.isDevelopingMap_toGXStructure.1 h)
    · obtain ⟨U, g, h⟩ := ht S φ hφ
      exact ⟨g, U, h⟩
    · rw [hφt] at h
      exact (target_mem_nhds_iff hU g (mem_of_mem_nhds h)).1 h
        ((mem_modelBoundary_iff (S.toGXStructure.isOpen_source φ hφ) hU hφt hxφ).1 hx)
  have h2 : ∀ Q : GeodesicBoundaryStructure M, ∃ S : Atlas M,
      S.IsDevelopingMap (regionProj Q) Subtype.val := by
    intro Q
    obtain ⟨A, hA, -, hdev⟩ := exists_atlas Q
    refine ⟨.ofGXStructure A fun φ hφ => ?_,
      isDevelopingMap_regionProj (Atlas.isDevelopment_ofGXStructure.2 hdev)⟩
    obtain ⟨U, hU, g, h⟩ := hA φ hφ
    exact ⟨_, ⟨g, rfl⟩, U, hU, h⟩
  refine ⟨⟨fun ⟨S⟩ => (h1 S).nonempty, fun ⟨Q⟩ => (h2 Q).nonempty⟩, h1, h2, fun S Q h => ?_⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hc : ∀ (x : Q.domain) (φ : PartialHomeomorph M UpperHalfSpace), φ ∈ S.toGXStructure.atlas →
      Q.homeomorph.symm (Quot.mk _ x) ∈ φ.source → ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ᶠ y in 𝓝 x, φ (Q.homeomorph.symm (Quot.mk _ y)) = g y := by
    intro x φ hφ hx
    obtain ⟨g, hg⟩ := h.isDevelopment x _ hφ hx
    exact ⟨g⁻¹, hg.mono fun y hy => (g.symm_apply_eq.2 hy).symm⟩
  have hv (μ : Measure M) := Atlas.forall_mem_toGXStructure (S := S)
    (P := fun φ => ∀ B ⊆ φ.source, MeasurableSet B → μ B = volume (φ '' B))
  refine ⟨image_frontier_eq_boundary S.toGXStructure.isOpen_source (ht S)
    S.toGXStructure.exists_mem_source Q hc, (existsUnique_congr hv).1 ?_, fun μ hμ F hF =>
      GeodesicVolume.measure_univ_eq_volume_of_orbits S.toGXStructure.isOpen_source
        S.toGXStructure.exists_mem_source ((hv μ).2 hμ) Q hc hF.measurableSet hF.subset
        hF.existsUnique⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  refine GeodesicVolume.existsUnique_volume S.toGXStructure.isOpen_source (fun φ hφ => ?_)
    S.toGXStructure.exists_mem_source S.toGXStructure.transition
  obtain ⟨U, g, hU, h⟩ := ht S φ hφ
  rw [h]
  exact hU.measurableSet.inter (isClosed_image_side g).measurableSet

end ComparisonTheorems.GeodesicBoundary
