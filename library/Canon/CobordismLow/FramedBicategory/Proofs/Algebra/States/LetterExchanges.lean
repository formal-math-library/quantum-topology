import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Interchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairExchangeTwice

/-!
# Two exchanges of pairs of letters

The exchange of the products of two pairs, done twice, cancels as the exchanges of their letters
do, whatever stands behind the pairs.

## Main definitions

* `CobordismLow.pairExchangeCancel`: the cancellation on the letters.

## Main results

* `CobordismLow.isCompatible_pairExchange_twice`: it is that of the products.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The cancellation of two exchanges of pairs of letters at any tail. -/
abbrev pairExchangeCancel (a b z : M) :
    blockSwapHom a b z ≫ blockSwapHom a b z ≅
      𝟙 (tensorObj a (tensorObj b (tensorObj a (tensorObj b z)))) :=
  whiskerRightIso (passesBlockSwap a b z).symm _ ≪≫
    whiskerLeftIso _ ((passesBlockSwap a b z).symm ≪≫ pairsSlide a b a b z) ≪≫
    cancelPasses a b z

/-- Two exchanges of products of pairs cancel as their letters do. -/
theorem isCompatible_pairExchange_twice (a b z : M) :
    IsCompatible (BicatSquare.paste (pairExchange a b z) (pairExchange a b z))
      (BicatSquare.id (tensorHom (𝟙 (tensorObj a b)) (associator a b z).hom ≫
        (associator a b (tensorObj a (tensorObj b z))).hom))
      (swapHeadInvolution (tensorObj a b) (tensorObj a b) z) (pairExchangeCancel a b z) := by
  let l := Named.letter fun o : Option Bool => o.elim z fun i => cond i b a
  let a' := l (some false)
  let b' := l (some true)
  let z' := l none
  have h : IsCompatible (BicatSquare.paste (pairExchange a' b' z') (pairExchange a' b' z'))
      (BicatSquare.id (tensorHom (𝟙 (tensorObj a' b')) (associator a' b' z').hom ≫
        (associator a' b' (tensorObj a' (tensorObj b' z'))).hom))
      (swapHeadInvolution (tensorObj a' b') (tensorObj a' b') z') (pairExchangeCancel a' b' z') :=
    Named.cell_eq _ _
  exact Eq.mp (by rfl) (congrArg Named.Cell.val h)

end CobordismLow
