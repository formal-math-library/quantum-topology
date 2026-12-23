import Canon.CobordismProgram.InvertibleTheories.Statements
import Canon.CobordismProgram.InvertibleTheories.Proofs.Assembly
import Canon.CobordismProgram.InvertibleTheories.Proofs.Equivalences
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardOmega
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Equivalence
import Canon.CobordismProgram.MadsenTillmann.Proofs
import Canon.CobordismProgram.MadsenTillmann.Proofs.Connectivity

/-!
# Invertible field theories as maps of spectra: proof

Invertible theories are coherent maps of Γ-spaces out of the realised bordisms, the realised
bordisms are the infinite loop space of the suspended Madsen–Tillmann spectrum, and coherent
maps into a grouplike special Γ-space are maps of spectra.
-/

open CategoryTheory HigherCat HigherBord
open CobordismLurie (IsCompletionOfGamma)

namespace CobordismProgram

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Proof of `CobordismProgram.invertibleTheories_areWeaklyEquivalent_spectrumMaps`.

Route: the identification of the realised bordisms, which the source cites, is
`realisation_bordism_areWeaklyEquivalent_infiniteLoopGamma_proved`. The discussion of Lurie's
Section 2.5, that invertible theories are maps out of the realisation, is
`areWeaklyEquivalent_invertibleTheoriesFunctor`; with the invariance of these maps in the source
(`areWeaklyEquivalent_picardGammaSpace_coherentFunctor`) and of the realisation under completion
(`areWeaklyEquivalent_realisation_of_isCompletionOfGamma`) it gives
`invertibleTheories_spectrumMaps_of_realisation`. For the homotopy hypothesis, Picard
∞-categories as grouplike E∞-spaces and those as connective spectra, the lemmas are
`isGrouplikeSpecial_picardGammaSpace`, Segal's delooping
`Segal.isWeakEquivalence_adjointStructureMap` and the assembly `isWeakEquivalence_assembly`,
for which the shifted Madsen–Tillmann spectrum has no negative homotopy
(`MadsenTillmann.subsingleton_homotopyGroup_shift`);
maps of Γ-spaces are maps of spectra by
`areWeaklyEquivalent_picardGammaSpace_spectrumMapsFunctor`, through
`SimplicialStabilisation.isWeakEquivalence_unit`: the spectrum of the invertible objects, being an
Ω-spectrum, agrees with its stabilisation, in which maps are taken. Both functors invert the
weak equivalences of targets by `isWeakEquivalence_coherentFunctor_picard_map` and
`AreWeaklyEquivalent.isWeakEquivalence_map`. Departures: the target is any
symmetric monoidal (∞, d)-category, entering through its invertible objects, and naturality in
it is proved. -/
theorem invertibleTheories_areWeaklyEquivalent_spectrumMaps_proved {d : ℕ} (hd : 1 ≤ d)
    {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    let T := spectrumShift (madsenTillmann θ) d
    let Bord := PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d
    let maps := picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)
    AreWeaklyEquivalent (invertibleTheoriesFunctor Bord) maps ∧
      (∀ ⦃C C' : Target.{0} d⦄ (G : C ⟶ C'), (Target d).weakEquivalences G →
        IsWeakEquivalence ((invertibleTheoriesFunctor Bord).map G) ∧
          IsWeakEquivalence (maps.map G)) ∧
      (∀ C : Target.{0} d,
        Nonempty (SSet.π₀ (invertibleTheories Bord C.obj : SSet.{0}) ≃
          SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C))))) ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧ AreWeaklyEquivalent (invertibleTheoriesFunctor B) maps ∧
          (∀ ⦃C C' : Target.{0} d⦄ (G : C ⟶ C'), (Target d).weakEquivalences G →
            IsWeakEquivalence ((invertibleTheoriesFunctor B).map G)) ∧
          ∀ C : Target.{0} d,
            Nonempty (SSet.π₀ (invertibleTheories B C.obj : SSet.{0}) ≃
              SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C)))) :=
  have hBord := realisation_bordism_areWeaklyEquivalent_infiniteLoopGamma_proved hd θ
  have h := invertibleTheories_spectrumMaps_madsenTillmann θ hBord.1
    isWeakEquivalence_segal_mappingGamma_picard isWeakEquivalence_adjointStructureMap_picard
    (isWeakEquivalence_assembly _ fun _ hk =>
      MadsenTillmann.subsingleton_homotopyGroup_shift θ hk)
  have inverts : ∀ A,
      ∀ ⦃C C' : Target.{0} d⦄ (G : C ⟶ C'), (Target d).weakEquivalences G →
        IsWeakEquivalence ((invertibleTheoriesFunctor A).map G) := fun A C C' G hG =>
    ((areWeaklyEquivalent_invertibleTheoriesFunctor A).isWeakEquivalence_map G).2
      (isWeakEquivalence_coherentFunctor_picard_map _ G hG)
  ⟨h.1, fun C C' G hG => ⟨inverts _ G hG,
      (h.1.isWeakEquivalence_map G).1 (inverts _ G hG)⟩,
    h.2.1, hBord.2.1, fun B k hk =>
      ⟨(hBord.2.2 B k hk).1, (h.2.2 B k hk).1, inverts _, (h.2.2 B k hk).2⟩⟩

end CobordismProgram
