/-
Intersection numbers do not depend on the parametrisations of surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Index.Homotopy
import Canon.Lemmas.EmbeddedContact.Index.SameOrientation
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.SignedZeros.Bijective

/-!
# Intersection numbers and diffeomorphisms

Diffeomorphisms that preserve the orientation do not change the intersection numbers of surfaces in
a symplectisation. These numbers depend only on the orientation of the contact manifold.

## Main results

* `EmbeddedContact.HasIntersectionNumber.of_comp`: surfaces in another parametrisation.
* `EmbeddedContact.HasIntersectionNumber.congr_form`: other contact forms.
-/

open Filter Manifold3 Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {D S S' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S'] [ChartedSpace ℂ S']
  {g : D → ℝ × M} {g' : S' → ℝ × M} {n : ℤ}

/-- Intersection numbers depend only on the orientation. -/
theorem HasIntersectionNumber.congr_form {Ω : Set (D × S')} (h : HasIntersectionNumber α Ω g g' n)
    (hα : IsContactForm o α) (hα' : IsContactForm o α') : HasIntersectionNumber α' Ω g g' n :=
  fun Δ hΔ => h Δ ⟨hΔ.contMDiff, hΔ.self, hΔ.eventually_eq, fun hg hg' h =>
    (hΔ.sign_det hg hg' h).trans (intersectionSign_congr hα hα' _ _ _ _)⟩

/-- **Intersection numbers** do not change under diffeomorphisms of a surface that preserve its
orientation. -/
theorem HasIntersectionNumber.of_comp [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω S]
    [IsManifold 𝓘(ℂ) ω S'] {φ : S → S'} {B : Set D} {U : Set S} {U' : Set S'}
    (h : HasIntersectionNumber α (B ×ˢ U) g (g' ∘ φ) n) (hU : IsOpen U) (hφ : BijOn φ U U')
    (hd : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z ∧
      0 < (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).det) :
    HasIntersectionNumber α (B ×ˢ U') g g' n := fun Δ hΔ => by
  have hS : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hS' : IsManifold 𝓘(ℝ, ℂ) ∞ S' := HeegaardFloer.SmoothEmbedding.isManifold_real S'
  have hn (z : S) (hz : z ∈ U) : map φ (𝓝 z) = 𝓝 (φ z) := by
    refine (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ))
      (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint ?_ ?_).map_nhds_eq'
    · filter_upwards [hU.mem_nhds hz] with y hy using (hd y hy).1
    · let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z
      exact (LinearMap.equivOfDetNeZero L.toLinearMap (hd z hz).2.ne').bijective
  refine (h Δ hΔ).of_comp (κ := pairChart) (Φ := Prod.map id φ) isOrientedAtlas_pairChart
    isOrientedAtlas_pairChart ⟨fun r hr => ⟨⟨hr.1.1, hφ.mapsTo hr.1.2⟩, hr.2⟩, ?_, ?_⟩
    (fun r hr => ?_) fun r hr => ?_
  · rintro ⟨x, z⟩ hr ⟨x', z'⟩ hr' h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext h2 (hφ.injOn hr.1.2 hr'.1.2 h3)
  · rintro ⟨x, w⟩ ⟨⟨hx, hw⟩, h1⟩
    obtain ⟨z, hz, rfl⟩ := hφ.surjOn hw
    exact ⟨(x, z), ⟨⟨hx, hz⟩, h1⟩, rfl⟩
  · rw [nhds_prod_eq, ← prod_map_map_eq', map_id, hn _ hr.1.2, ← nhds_prod_eq]
    rfl
  · obtain ⟨h1, h2⟩ := hd _ hr.1.2
    let ψ : ℂ → ℂ := chartAt ℂ (φ r.2) ∘ φ ∘ (chartAt ℂ r.2).symm
    have h3 : ContDiffAt ℝ ∞ ψ (chartAt ℂ r.2 r.2) := by
      simpa [ψ, contDiffWithinAt_univ] using (contMDiffAt_iff.1 h1).2
    have h4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ r.2) =
        fderiv ℝ ψ (chartAt ℂ r.2 r.2) := by
      rw [(h1.mdifferentiableAt (by simp)).mfderiv]
      simp [ψ, writtenInExtChartAt]
    have h5 : inCharts pairChart pairChart (Prod.map id φ) r =ᶠ[𝓝 (pairChart r r)]
        Prod.map id ψ := by
      filter_upwards [(pairChart r).open_target.mem_nhds
        ((pairChart r).map_source (isOrientedAtlas_pairChart.mem_source r))] with p hp
      exact Prod.ext ((chartAt ℂ r.1).right_inv hp.1) rfl
    rw [h4] at h2
    refine ⟨(contDiffAt_id.prodMap' h3).congr_of_eventuallyEq h5, ?_⟩
    have h6 := (hasFDerivAt_id (𝕜 := ℝ) (chartAt ℂ r.1 r.1)).prodMap (pairChart r r)
      (h3.differentiableAt (by simp)).hasFDerivAt
    rw [h5.fderiv_eq, h6.fderiv]
    exact h2.trans_eq ((LinearMap.det_prodMap LinearMap.id _).trans
      ((congrArg (· * _) LinearMap.det_id).trans (one_mul _))).symm

end EmbeddedContact
