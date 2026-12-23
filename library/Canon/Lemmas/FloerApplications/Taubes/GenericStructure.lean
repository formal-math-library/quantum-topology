/-
Embedded contact homology over the integers is that of a generic structure for the `C^∞` topology.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.GenericStructure

/-!
# Generic compatible structures and integer coefficients

Embedded contact homology with integer coefficients is the homology of the complex for all
compatible almost complex structures in a residual set for the `C^∞` topology, and for all
orientation data.

## Main results

* `FarFloer.Taubes.isEmbeddedContactHomology_iff_eventually_residual`: **the generic structure**.
-/

universe u

open scoped Manifold ContDiff
open Set Filter HeegaardFloer EmbeddedContact

noncomputable section

namespace FarFloer.Taubes

/-- **Embedded contact homology over the integers is that of a generic structure**: of all
compatible structures in a residual set for the `C^∞` topology, the coarsest one for which, in every
chart, all derivatives of the coefficients depend continuously on the structure for uniform
convergence on compact sets. -/
theorem isEmbeddedContactHomology_iff_eventually_residual {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M} {Γ}
    {V : ModuleCat.{u} ℤ}
    {t : TopologicalSpace {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (ht : t = ⨅ (x₀ : M) (k : ℕ), .induced (fun J => UniformOnFun.ofFun
      {K | IsCompact K ∧ K ⊆ (extChartAt (𝓡 3) x₀).target} (iteratedFDeriv ℝ k fun z =>
        inTangentCoordinates (𝓡 3) (𝓡 3) id id J.1 x₀ ((extChartAt (𝓡 3) x₀).symm z)))
      inferInstance) :
    IsEmbeddedContactHomology α Γ o V ↔ CompactSpace M ∧ T2Space M ∧
      Manifold3.IsContactForm o α ∧ Manifold3.IsNondegenerateReeb α ∧
      (∃ J, IsCompatibleStructure α J) ∧ ∀ᶠ J in @residual _ t, HasFiniteCounts α J.1 Γ ∧
        Nonempty (OrientationData α J.1) ∧ ∀ d : OrientationData α J.1, HasSigns d Γ ∧
          differential d Γ ∘ₗ differential d Γ = 0 ∧ Nonempty (homology d Γ ≅ V) := by
  obtain rfl : t = instTopologicalSpaceSubtype :=
    ht.trans instTopologicalSpaceSubtype_eq_iInf.symm
  constructor
  · rintro ⟨hM, hM', h1, h2, ⟨J⟩, G, hG, hd, h⟩
    exact ⟨hM, hM', h1, h2, ⟨J.1, J.2⟩, mem_of_superset (residual_of_dense_Gδ hG hd) h⟩
  · rintro ⟨hM, hM', h1, h2, ⟨J, hJ⟩, h⟩
    have := GaugeAnalysis.CompatibleStructure.baireSpace (α := α)
    obtain ⟨G, hs, hG, hd⟩ := mem_residual.1 h
    exact ⟨hM, hM', h1, h2, ⟨⟨J, hJ⟩⟩, G, hG, hd, fun J hJ => hs hJ⟩

end FarFloer.Taubes
