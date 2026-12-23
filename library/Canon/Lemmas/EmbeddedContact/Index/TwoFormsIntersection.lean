/-
Relative intersection numbers for two contact forms.
-/
import Canon.Lemmas.EmbeddedContact.Index.SameOrientation
import Canon.Lemmas.EmbeddedContact.Nearby.TwoForms
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.SeibergWitten.SpinorFlow.TubeMotion

/-!
# Relative intersection numbers for two contact forms

Two contact forms with one orientation may have closed orbits in common. If two surfaces have their
ends at such orbits, then their relative intersection number is the same for both forms.

## Main result

* `EmbeddedContact.HasRelativeIntersection.of_eqOn`
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x}
  {u w : Parametrisation M}

/-- A surface with its ends at closed orbits of two contact forms, framed there for one of them. -/
theorem IsFramedSurface.exists_isEnd_of_eqOn (hα : IsContactForm o α) (hα' : IsContactForm o α')
    (hu : IsFramedSurface α' ψ' u) {S : Set (Set M)} (hS : ∀ C ∈ S, EqOn ψ' ψ C) {z : u.Domain}
    (hz : z ∈ u.punctures) (hzS : ∃ σ, ∃ C ∈ S, ∃ k, u.IsEnd α z σ C k) :
    ∃ σ, ∃ C ∈ {C ∈ S | IsFrameOn α' ψ C}, ∃ k, u.IsEnd α' z σ C k := by
  obtain ⟨σ, C, hC, k, h⟩ := hzS
  obtain ⟨σ', C', k', h', h1, -⟩ := hu.2.2.2.2 z hz
  obtain ⟨rfl, rfl, rfl⟩ := h.unique_of_isContactForm hα hα' h'
  exact ⟨σ, C, ⟨hC, fun y hy => hS C hC hy ▸ h1 y hy⟩, k, h'⟩

/-- A surface that is framed for two contact forms, in frames which agree on the orbits. -/
theorem IsFramedSurface.of_eqOn (hα : IsContactForm o α) (hα' : IsContactForm o α')
    (hu : IsFramedSurface α' ψ' u) {S : Set (Set M)} (hS : ∀ C ∈ S, EqOn ψ' ψ C)
    (huS : ∀ z ∈ u.punctures, ∃ σ, ∃ C ∈ S, ∃ k, u.IsEnd α z σ C k) (h : IsFramedSurface α ψ u) :
    IsFramedSurface α' ψ u := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun z hz => ?_⟩
  obtain ⟨σ, C, hC, k, h1⟩ := hu.exists_isEnd_of_eqOn hα hα' hS hz (huS z hz)
  obtain ⟨σ', C', k', h2, -, h3⟩ := h.2.2.2.2 z hz
  obtain ⟨-, rfl, -⟩ := h2.unique_of_isContactForm hα hα' h1
  exact ⟨σ, C', k, h1, hC.2, h3⟩

/-- **Relative intersection numbers** for two contact forms, if the frames agree on the orbits. -/
theorem HasRelativeIntersection.of_eqOn [CompactSpace M] (hα : IsContactForm o α)
    (hα' : IsContactForm o α') {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ' x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α' ψ' u) (hw : IsFramedSurface α' ψ' w) {S : Set (Set M)}
    (hS : ∀ C ∈ S, EqOn ψ' ψ C) (huS : ∀ z ∈ u.punctures, ∃ σ, ∃ C ∈ S, ∃ k, u.IsEnd α z σ C k)
    (hwS : ∀ z ∈ w.punctures, ∃ σ, ∃ C ∈ S, ∃ k, w.IsEnd α z σ C k) {q : ℤ}
    (h : HasRelativeIntersection α ψ u w q) : HasRelativeIntersection α' ψ' u w q := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα'
  refine SeibergWitten.SpinorFlow.hasRelativeIntersection_of_eq hα' hJ he hψ'
    ⟨hu.of_eqOn hα hα' hS huS h.1, hw.of_eqOn hα hα' hS hwS h.2.1, ?_⟩
    (fun C hC => ⟨hC.2, hS C hC.1⟩) (fun z hz => hu.exists_isEnd_of_eqOn hα hα' hS hz (huS z hz))
    fun z hz => hw.exists_isEnd_of_eqOn hα hα' hS hz (hwS z hz)
  simp only [intersectionSign_congr hα hα']
  exact h.2.2

end EmbeddedContact
