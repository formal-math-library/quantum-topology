import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.Monoidal.Category
/-!
# The monoid axiom

The axiom of Schwede and Shipley for two classes of maps in a monoidal category, and its case for
the level model structure on diagrams.
-/

universe t w v v₁ u u₁

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Schwede–Shipley monoid axiom for a class `T` of acyclic cofibrations and a class `W` of
weak equivalences in a monoidal category: every transfinite composition (shapes in `Type w`) of
cobase changes of maps `i ▷ Y : A ⊗ Y ⟶ X ⊗ Y`, with `T i` and `Y` arbitrary, lies in `W`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 6.7, prose.
Catalogue: ht-def-monoid-axiom. -/
@[pp_with_univ]
def MonoidAxiom (T W : MorphismProperty C) : Prop :=
  transfiniteCompositions.{w}
      (ofHoms fun p : Σ _ : C, {i : Arrow C // T i.hom} => p.2.1.hom ▷ p.1).pushouts ≤ W

end CategoryTheory.MorphismProperty

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {D : Type w} (ev : D → E ⥤ C) (P : Set D)

/-- The monoid axiom for the level model structure on `D`-spaces (relative to the levels in `P`):
every map obtained by iterated cobase change and transfinite composition (shapes in `Type t`) from
maps `i ∧ Y`, `i` a level acyclic q-cofibration and `Y` any `D`-space, is a level equivalence.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 6.7, prose.
Catalogue: ht-def-monoid-axiom. -/
@[pp_with_univ]
def LevelMonoidAxiom [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] : Prop :=
  MorphismProperty.MonoidAxiom.{t}
    (qCofibrationsOn ev P ⊓ levelEquivalencesOn ev P) (levelEquivalencesOn ev P)

end HomotopicalAlgebra
