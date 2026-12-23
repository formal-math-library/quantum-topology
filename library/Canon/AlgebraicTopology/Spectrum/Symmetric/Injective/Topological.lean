import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective
import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence

universe u

open CategoryTheory

namespace SymmetricSpectrum

/-- A level acyclic cofibration of symmetric spectra of spaces: a morphism that is
simultaneously a level cofibration (every `fₙ : Xₙ → Yₙ` a cofibration of the underlying pointed
spaces, read on the underlying map as `TopCat.cellCofibrations`: a retract of a relative cell
complex) and a level equivalence (every `fₙ` a weak homotopy equivalence). The context of
simplicial sets is `SSet.SymmetricSpectrum.levelAcyclicCofibrations`.
See more: Schwede, Symmetric spectra, p. 100, unnumbered (between Proposition 5.44 and
Proposition 5.45).
Catalogue: ht-def-level-acyclic-cofibration-of-symmetric-spectra. -/
def levelAcyclicCofibrationsOfSpaces : MorphismProperty SymmetricSpectrum.{u} :=
  (fun _ _ f => ∀ n, TopCat.cellCofibrations (TopCat.ofHom (Hom.app f n))) ⊓ levelEquivalences

end SymmetricSpectrum
