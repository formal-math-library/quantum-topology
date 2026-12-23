/-
The effects of the layers are natural at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMerge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.IdNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Interchanges

/-!
# The effects are natural at the head

The three effects of a layer are the identity of the slots, a cap on a newest colour and a pair.
The squares by which the first two carry the colours commute with merges, absorptions and
passages, and a pair commutes with passages when these go along the actions of colours.  So the
effects are natural at the head as soon as the pairs commute with merges and absorptions.

## Main results

* `Push.isHeadNatural_of_pair`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- Effects are natural at the head when pairs commute with merges and absorptions. -/
theorem isHeadNatural_of_pair (hY : IsPassSlide D)
    (hm : ∀ {q : ℕ} (x y c : Fin q), BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) ((Effect.pair x y).carries D c))
        ((Effect.pair x y).carries D c))
      (BicatSquare.paste (Forest.pantsHeadNat D.mul ((Effect.pair x y).hom D))
        ((Effect.pair x y).carries D c))
      (Forest.merge D.mul D.assoc q c) (Forest.merge D.mul D.assoc q c))
    (ha : ∀ {q : ℕ} (x y c : Fin q), BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat D.unit ((Effect.pair x y).hom D))
        ((Effect.pair x y).carries D c))
      (BicatSquare.id ((Effect.pair x y).hom D))
      (Forest.absorb D.mul D.leftUnit q c) (Forest.absorb D.mul D.leftUnit q c)) :
    IsHeadNatural D where
  merge e c := by
    cases e with
    | keep =>
      exact (Forest.ColourMap.isBraidNatural_id D.braid D.assoc D.leftUnit _).merge c
    | colour => exact Forest.isCompatible_capMerge D.counit D.mul D.assoc c
    | pair x y => exact hm x y c
  absorb e c := by
    cases e with
    | keep =>
      exact (Forest.ColourMap.isBraidNatural_id D.braid D.assoc D.leftUnit _).absorb c
    | colour => exact Forest.isCompatible_capAbsorb D.counit D.mul D.unit D.leftUnit c
    | pair x y => exact ha x y c
  pass e c d := by
    cases e with
    | keep => exact isPassNatural_keep _ c d
    | colour => exact isPassNatural_colour _ c d
    | pair x y => exact isPassNatural_pair hY x y c d

end BordismPresentation.Push
