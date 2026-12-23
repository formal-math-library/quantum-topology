/-
Every holomorphic current in a symplectisation has exactly one index.
-/
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation
import Canon.Lemmas.EmbeddedContact.IndexLimits.OtherFrame
import Canon.Lemmas.EmbeddedContact.Local.Image

/-!
# Every current has exactly one index

The index of a current is computed with a section of `ker α` without zeros on the orbits and with
parametrisations of the components.  It does not depend on the section, and two parametrisations of
a component differ by a biholomorphic map.

## Main results

* `EmbeddedContact.HasFamilyIndex.of_isReparametrisation`: the index of a family does not depend on
  the parametrisations.
* `EmbeddedContact.existsUnique_hasECHIndex`: a current has exactly one index.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ}

/-- The index of a family of surfaces does not depend on the parametrisations. -/
theorem HasFamilyIndex.of_isReparametrisation {ψ : (x : M) → TangentSpace (𝓡 3) x} {κ : Type*}
    [Fintype κ] {w w' : κ → Parametrisation M} {φ : ∀ k, (w k).Domain ≃ₜ (w' k).Domain}
    (hφ : ∀ k, IsReparametrisation (w k) (w' k) (φ k))
    (hw : ∀ k, IsManifold 𝓘(ℂ) ω (w' k).Domain) {d : κ → ℕ} {I : ℤ}
    (h : HasFamilyIndex α J ψ w d p m I) : HasFamilyIndex α J ψ w' d p m I := by
  obtain ⟨c, q, n, hc, hq, hI⟩ := h
  exact ⟨c, q, n, fun k => (hφ k).hasRelativeChernNumber (hc k),
    fun k l => (hφ k).hasRelativeIntersection (hφ l) (hq k l), hI⟩

/-- **Every current has exactly one index.** -/
theorem existsUnique_hasECHIndex [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {𝒞 : Set (ℝ × M) →₀ ℕ}
    (h : IsCurrent α J p m 𝒞) : ∃! I, HasECHIndex α J p m 𝒞 I := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨u, hu⟩ := h
    obtain ⟨ψ, hψ, hψα, hψC⟩ := exists_isFrameOn_reebOrbits hα hn
    obtain ⟨I, hI⟩ := exists_hasFamilyIndex hα hn hJ he hψ hψα hψC hu.isCurve
      (fun i => 𝒞 (i : Set (ℝ × M))) hu.isOrbitSet.1 hu.isOrbitSet.2
    exact ⟨I, hJ, ψ, hψ, hψα, u, hu, hI⟩
  · rintro I I' ⟨-, ψ, -, -, u, hu, hI⟩ ⟨-, ψ', -, -, u', hu', hI'⟩
    choose φ hφ using fun i => exists_isReparametrisation hα hJ (hu.isCurve i) (hu'.isCurve i)
      ((hu.image_eq i).trans (hu'.image_eq i).symm)
    exact HasFamilyIndex.unique hα hJ he hu'.exists_ends hI'
      (HasFamilyIndex.of_isReparametrisation hφ (fun i => (hu'.isCurve i).2.2.2.1) hI)

end EmbeddedContact
