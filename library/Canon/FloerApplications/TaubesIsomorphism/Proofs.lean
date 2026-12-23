/-
Taubes's isomorphism between embedded contact homology and monopole Floer cohomology: proof.
-/
import Canon.FloerApplications.TaubesIsomorphism.Statements
import Canon.Lemmas.GaugeAnalysis.EchUnique
import Canon.Lemmas.GaugeAnalysis.Proofs.ContactClauses
import Canon.Lemmas.MonopoleFloer.BlownUp.Proofs.Groups
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.CurveHomology

/-!
# Embedded contact homology is monopole Floer cohomology

## Main statement

* `FarFloer.Taubes.exists_linearEquiv_isHatCohomology_proved`
-/

open scoped Manifold ContDiff

namespace FarFloer.Taubes

/-- **Taubes's isomorphism**, proved.

Route: Taubes, *Embedded contact homology and Seiberg–Witten Floer cohomology I*, Theorem 1, rests
on two facts that papers II to IV prove and one of paper I.  The monopoles of a contact form with a
large multiple of the Reeb field are the sets of short orbits, for forms that are flat near these
orbits (`SeibergWitten.VortexSurface.IsFlatPath.exists_isVortexFamily`); the trajectories of index
one are the rigid curves, with their signs
(`SeibergWitten.VortexSurface.IsFlatPath.exists_isCurveCount`); and each form has flat data near it
(`SeibergWitten.VortexSurface.exists_isFlatPath`), which hardly change the levels
(`SeibergWitten.VortexSurface.IsReebPath.eventually_isClose`).  From others he takes the monopole
Floer groups of Kronheimer and Mrowka (`MonopoleFloer.exists_isCheckHomology_isHatCohomology`) and
the index inequality of Hutchings (`EmbeddedContact.HasECHIndex.nonneg_and_eq_one`), with the finite
counts, orientations and signs of generic structures (`EmbeddedContact.exists_isGδ_clauses`).  The
spin^c structure of the contact planes and its translates are
`GaugeAnalysis.existsUnique_isContactSpinClass` and `GaugeAnalysis.existsUnique_isTranslate`.
Departures: the differential of embedded contact homology has square zero since that of the
monopoles has (`SeibergWitten.VortexSurface.nonempty_homology_iso`), where Hutchings and Taubes glue
curves.  The groups for different multiples of the Reeb field and for different forms are compared
level by level (`MonopoleFloer.LevelComplex.nonempty_matrixHomology_equiv_of_isClose`), not by maps
that respect a filtration of the whole complexes.  Embedded contact homology is one group up to
isomorphism since two dense sets of structures meet (`GaugeAnalysis.EchUnique.nonempty_iso_integral`).
-/
theorem exists_linearEquiv_isHatCohomology_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α) :
    (∃! s₀, Manifold3.IsContactSpinClass o α s₀) ∧
    ∀ s₀, Manifold3.IsContactSpinClass o α s₀ →
      ∀ Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y),
      (∃ t, SmoothEulerStructure.IsTranslate Γ s₀ t) ∧
      (∃ V : ModuleCat.{0} ℤ, IsEmbeddedContactHomology α Γ o V) ∧
      ∀ t, SmoothEulerStructure.IsTranslate Γ s₀ t →
        (∃ W : ModuleCat.{0} ℤ, MonopoleFloer.IsHatCohomology o t W) ∧
        ∀ V W : ModuleCat.{0} ℤ, IsEmbeddedContactHomology α Γ o V →
          MonopoleFloer.IsHatCohomology o t W → Nonempty (V ≃ₗ[ℤ] W) := by
  refine ⟨GaugeAnalysis.existsUnique_isContactSpinClass o hα, fun s₀ hs₀ Γ => ?_⟩
  obtain ⟨t, ht, -⟩ := GaugeAnalysis.existsUnique_isTranslate o Γ s₀
  obtain ⟨W, hW⟩ := (MonopoleFloer.exists_isCheckHomology_isHatCohomology o t).2
  have key {t} (ht : SmoothEulerStructure.IsTranslate Γ s₀ t) {W}
      (hW : MonopoleFloer.IsHatCohomology o t W) : IsEmbeddedContactHomology α Γ o W :=
    SeibergWitten.VortexSurface.isEmbeddedContactHomology_of_isHatCohomology hα hn hs₀ ht hW
  exact ⟨⟨t, ht⟩, ⟨W, key ht hW⟩, fun t ht =>
    ⟨(MonopoleFloer.exists_isCheckHomology_isHatCohomology o t).2,
      fun V W hV hW => GaugeAnalysis.EchUnique.nonempty_iso_integral hV (key ht hW)⟩⟩

end FarFloer.Taubes
