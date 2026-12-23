import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Localization.Predicate

open CategoryTheory CartesianMonoidalCategory

universe u

namespace SSet.SymmetricSpectrum

/-- The stable equivalences of symmetric spectra of simplicial sets as a `MorphismProperty`
(notation plumbing for `IsStableEquivalence`). Only the first clause of Schwede's
Definition 4.11 is rendered, on morphisms of symmetric spectra of simplicial sets. Not claimed:
the second clause, which defines `f` to be a stable equivalence when the associated morphism
`S(f)` is one in the first sense.
See more: Schwede, Symmetric spectra, Definition 4.11.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.1.3.
Catalogue: ht-def-stable-equivalence-of-symmetric-spectra. -/
abbrev stableEquivalences : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  IsStableEquivalence f

/-- The unique morphism `X → ∗` to the trivial spectrum (levelwise `Xₙ → ∗`).
See more: Schwede, Symmetric spectra, formula (2.3), p. 229, prose.
Catalogue: ht-con-connecting-morphism-of-a-cofiber-sequence. -/
def toTrivial (X : SSet.SymmetricSpectrum.{u}) : X ⟶ trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

end SSet.SymmetricSpectrum
