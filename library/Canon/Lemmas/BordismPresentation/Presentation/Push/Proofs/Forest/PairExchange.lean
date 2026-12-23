/-
Exchanges among pairs of 2-cells.
-/
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPair
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BlockExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution

/-!
# Exchanges among pairs of 2-cells

The unit and counit of the associator, the cancellation of two exchanges and the exchange with a
pair are natural in their objects, so at objects of the bicategory of 1-morphisms and squares they
are compatible pairs.  With the closure of compatible pairs this makes every composite of these
cells natural.

## Main results

* `Push.Forest.isCompatiblePair_swapHeadInvolution`, `isCompatiblePair_blockExchange`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.ArrowPair Canon.SymmetricMonoidalBicategoryData

namespace BordismPresentation.Push.Forest

variable {C : Type u} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]

/-- The unit of the associator is compatible. -/
instance isCompatiblePair_associatorUnit (X Y Z : ArrowPair C) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.associator X Y Z).unit.hom :=
  ⟨(BicatSquare.isCompatible_paste_mate (associatorNat X.hom Y.hom Z.hom)).symm⟩

/-- The counit of the associator is compatible. -/
instance isCompatiblePair_associatorCounit (X Y Z : ArrowPair C) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.associator X Y Z).counit.hom :=
  ⟨BicatSquare.isCompatible_mate_paste (associatorNat X.hom Y.hom Z.hom)⟩

/-- The cancellation of two exchanges is compatible. -/
instance isCompatiblePair_swapHeadInvolution (X Y Z : ArrowPair C) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.swapHeadInvolution X Y Z).hom :=
  ⟨swapHeadInvolution_natural X.hom Y.hom Z.hom⟩

/-- The exchange with a pair is compatible. -/
instance isCompatiblePair_blockExchange (X Y Z W : ArrowPair C) :
    IsCompatiblePair (SymmetricMonoidalBicategoryData.blockExchange X Y Z W).hom :=
  ⟨blockExchange_natural X.hom Y.hom Z.hom W.hom⟩

end BordismPresentation.Push.Forest
