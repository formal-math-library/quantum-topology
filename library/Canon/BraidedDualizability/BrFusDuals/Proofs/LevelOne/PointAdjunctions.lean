/-
Whiskerings of 2-morphisms with a right generator.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FactorFree

/-!
# Whiskering keeps right generators

A whiskering of a 2-morphism of labels that is free of rank one on the right is free of rank one
on the right.

* `BraidedDualizability.LevelOne.hasRightGenerator_whiskerRight`,
  `hasRightGenerator_whiskerLeft`: whiskering keeps right generators.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability.LevelOne

open Reading ThreeCells

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}

section Whiskers

variable {a b c : (oneLabels P).Bicat C₀}

/-- The unit generates the regular label on the right. -/
theorem regular_right_generator (x : a ⟶ b) :
    ((MonoidalRightAction.curriedAction ((oneLabels P).label C₀ x).1.carrier
      (regularTwo P C₀ x).1.carrier).flip.obj
        (𝟙_ ((oneLabels P).label C₀ x).1.carrier)).IsEquivalence :=
  (isFreeOfType_regular ((oneLabels P).label C₀ x).1.toTensCat).generator

/-- Whiskering on the right keeps right generators. -/
theorem hasRightGenerator_whiskerRight {x x' : a ⟶ b} {φ : x ⟶ x'} (hφ : HasRightGenerator P φ)
    (y : b ⟶ c) : HasRightGenerator P (φ ▷ y) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨Q, ⟨h⟩, e⟩ := exists_whiskerRight P C₀ M y
  exact ⟨Q, e.symm, _,
    hcomposite_right_generator_of_generators h _ _ hm (regular_right_generator y)⟩

/-- Whiskering on the left keeps right generators. -/
theorem hasRightGenerator_whiskerLeft (x : a ⟶ b) {y y' : b ⟶ c} {φ : y ⟶ y'}
    (hφ : HasRightGenerator P φ) : HasRightGenerator P (x ◁ φ) := by
  obtain ⟨M, rfl, m, hm⟩ := hφ
  obtain ⟨Q, ⟨h⟩, e⟩ := exists_whiskerLeft P C₀ x M
  exact ⟨Q, e.symm, _,
    hcomposite_right_generator_of_generators h _ _ (regular_right_generator x) hm⟩

end Whiskers

end BraidedDualizability.LevelOne

end
