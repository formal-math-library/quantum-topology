import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.Completion
import Canon.CobordismProgram.DeloopingSpectrum
import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.InvertibleTheories
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.SpectrumMaps
import Canon.CobordismProgram.TangentialStructure

/-!
# Invertible field theories as maps of spectra

For a tangential structure `θ : X → BO(d)`, the ∞-groupoid of invertible fully extended
`θ`-structured theories with values in a target `C` is, naturally in `C`, the space of maps of
spectra from the `d`-fold suspension of the Madsen–Tillmann spectrum of `θ` to `pic C`.
-/

open CategoryTheory HigherCat HigherBord
open CobordismLurie (IsCompletionOfGamma)

namespace CobordismProgram

/-- **Invertible fully extended field theories are maps out of a suspended Madsen–Tillmann
spectrum.** Let `d ≥ 1` and let `θ : X → BO(d)` be a tangential structure. As functors of the
symmetric monoidal `(∞, d)`-category `C`, the ∞-groupoid of invertible theories
`Bord_d^θ → C` is weakly equivalent to the space of maps of spectra
`Map(Σ^d MTθ(d), pic C)`, the Γ-space `pic C` being taken as its connective spectrum; so for
every `C` the classes of invertible theories are in bijection with the homotopy classes of maps
of spectra. The functors send the weak equivalences of targets to weak equivalences, so the
equivalence is natural in the (∞,1)-category of targets. The structured bordisms have completions
to complete `d`-fold Segal spaces, value by value, in the sense of
`CobordismLurie.IsCompletionOfGamma`; each completion is a symmetric monoidal `(∞, d)`-category,
the model of `Bord_d^θ`, and the assertions hold for it, as they do for the spaces of structured
bordisms as they stand.

The source has a Picard target and states the bijection; a general target enters through
`pic C`.

Catalogue: qt-thm-w-invertible-fully-extended-field-theories-are-map

First proved or stated (we believe): Schommer-Pries (2017), Invertible topological field theories.
See more: schommer-pries-tori-detect-invertibility p.6

Convention: targets: small complete d-fold Segal Γ-objects, strict maps, levelwise equivalences; natural: one zigzag of natural equivalences of functors inverting these; θ any map, structures bundle maps into θ^*γ_d; spectrum maps are coherent, derived as pic C gives an Ω-spectrum; Bord as Calaque–Scheimbauer. -/
theorem invertibleTheories_areWeaklyEquivalent_spectrumMaps {d : ℕ} (hd : 1 ≤ d)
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
  sorry

end CobordismProgram
