import Canon.AlgebraicTopology.Spectrum.Symmetric.StableModelStructure
import Canon.AlgebraicTopology.Spectrum.Symmetric.Skeleton

universe u

open CategoryTheory

namespace SSet.SymmetricSpectrum

/-- The class `K` of maps of symmetric spectra of simplicial sets: a map `g` lies in `K` if it is
isomorphic, as an arrow, to `f ∧ X : A ∧ X → B ∧ X` (`smashWhiskerRight f X`) for some stable
trivial cofibration `f : A → B` and some symmetric spectrum `X`, arbitrary and not assumed
cofibrant. The smash products `A ∧ X` and `B ∧ X` are the chosen corepresenting objects, ranging
over the pairs whose smash products are given (in `Sp^Σ` all of them are). `K` is the class of
the monoid axiom; it contains every identity `𝟙_{A ∧ X}`. That its maps are level cofibrations
and stable equivalences is HSS Lemma 5.5.4, not part of the definition.
See more: Hovey–Shipley–Smith, Symmetric spectra, §5.5, unnumbered (opening of 'The monoid axiom').
Catalogue: ht-def-the-class-k-of-maps-f-x-for-f-a-stable-trivial-cofibration. -/
def smashStableTrivialCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} :=
  fun _ _ g => ∃ (A B : SSet.SymmetricSpectrum.{u}) (f : A ⟶ B) (X : SSet.SymmetricSpectrum.{u})
    (_ : (bimorphisms A X).IsCorepresentable) (_ : (bimorphisms B X).IsCorepresentable),
      stableTrivialCofibrations f ∧ Nonempty (Arrow.mk g ≅ Arrow.mk (smashWhiskerRight f X))

end SSet.SymmetricSpectrum
