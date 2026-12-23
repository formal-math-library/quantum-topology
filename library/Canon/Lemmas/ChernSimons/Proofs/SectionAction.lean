/-
The Chern–Simons action of a closed three-manifold by sections of the bundle.
-/
import Canon.ChernSimons.Classical.Operations.Proofs.FieldActions

/-!
# The action of a closed field by its sections

Over a closed three-manifold the exponential of the integral of the pulled back Chern–Simons form
does not depend on the section, and it is the value of the exponentiated action.

## Main results

* `ChernSimons.isSectionAction_iff`: the number of the sections is the value of the action.
* `ChernSimons.existsUnique_isSectionAction`: there is exactly one such number.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

open UniversalData Supplements.ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- **The action of a closed field by sections is its exponentiated action**: over a closed
three-manifold whose bundle has a section, `z = exp (2πi ∫ p^*α(A))` for every section `p` exactly
when `z` is the value of the exponentiated action of the field. -/
theorem isSectionAction_iff (W : ThreeManifoldField I G) (hW : (𝓡∂ 3).boundary W.carrier = ∅)
    (hsec : ∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
      ∀ p, W.bundle.proj (σ p) = p) (z : Circle) :
    IsSectionAction D W z ↔ ∃ s, IsActionOf D W s ∧ ∀ F y, s.1 F y = z := by
  have : IsEmpty W.boundary.surface.carrier := boundary_eq_empty_iff.1 hW
  obtain ⟨s, hs, hu, -⟩ := exists_isActionOf D W
  obtain ⟨z₀, hz₀⟩ := exists_number_of_isActionOf hs
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D W.boundary
  have h₀ := isSectionAction_of_isActionOf hs hz₀ hsec
  refine ⟨fun h => ⟨s, hs, ?_⟩, fun ⟨s', hs', hz⟩ => isSectionAction_of_isActionOf hs' hz hsec⟩
  obtain ⟨σ, hσ, hσp⟩ := hsec
  obtain ⟨x⟩ := h.2.2.1
  rwa [(h.2.2.2 σ hσ hσp x).trans (h₀.2.2.2 σ hσ hσp x).symm]

/-- **Over a closed three-manifold the number does not depend on the section**: for a bundle with
a section there is exactly one `z` with `z = exp (2πi ∫ p^*α(A))` for every section `p`. -/
theorem existsUnique_isSectionAction (W : ThreeManifoldField I G)
    (hW : (𝓡∂ 3).boundary W.carrier = ∅)
    (hsec : ∃ σ : W.carrier → W.bundle.E, ContMDiff (𝓡∂ 3) W.IP ∞ σ ∧
      ∀ p, W.bundle.proj (σ p) = p) : ∃! z : Circle, IsSectionAction D W z := by
  have : IsEmpty W.boundary.surface.carrier := boundary_eq_empty_iff.1 hW
  obtain ⟨s, hs, -⟩ := exists_isActionOf D W
  obtain ⟨z, hz⟩ := exists_number_of_isActionOf hs
  refine ⟨z, (isSectionAction_iff D W hW hsec z).2 ⟨s, hs, hz⟩, fun z' h => ?_⟩
  obtain ⟨σ, hσ, hσp⟩ := hsec
  obtain ⟨x⟩ := h.2.2.1
  exact (h.2.2.2 σ hσ hσp x).trans ((isSectionAction_of_isActionOf hs hz
    ⟨σ, hσ, hσp⟩).2.2.2 σ hσ hσp x).symm

end ChernSimons
