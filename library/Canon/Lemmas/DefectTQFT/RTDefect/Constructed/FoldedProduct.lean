import Canon.DefectTQFT.RTDefect.FoldedProduct
import Canon.Lemmas.DefectTQFT.RTDefect.PairProduct

/-!
# A folded product exists

For two ribbon categories in one universe the constructed Deligne product of the first with the
reverse of the second, with the duals of the pairs and the twist `θ ⊠ θ'⁻¹`, is a folded product
(`DefectTQFT.RTDefect.constructedFoldedProduct`).
-/

open CategoryTheory MonoidalCategory
open TensorCat (DeligneProduct LinearProduct RevBraided IsTwist)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]

attribute [local instance] TensorCat.matCompletionLinear pairRightRigid

/-- **A folded product exists**: the constructed Deligne product `C ⊠ D^rev` with the twist
`θ ⊠ θ'⁻¹`, for semisimple `C` and `D` with scalar endomorphisms of simple objects. -/
def constructedFoldedProduct {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (h : IsTwist θ) (h' : IsTwist θ')
    (hC : IsSplitSemisimple k C) (hD : IsSplitSemisimple k D) :
    FoldedProduct k θ θ' where
  isSplitSemisimple_left := hC
  isSplitSemisimple_right := hD
  carrier := DeligneProduct k C (RevBraided D)
  monoidalLinear := Mat_.monoidalLinear_envelope k
  pairing := DeligneProduct.box k C (RevBraided D)
  pairingMonoidal := DeligneProduct.boxMonoidal k C (RevBraided D)
  twist := Mat_.twist (pairTwist θ θ')
  isTwist := isTwist_pairTwist h h'
  isDeligneProduct := DeligneProduct.isDeligneProduct_box k C (RevBraided D)
  isProdBraided := DeligneProduct.isProdBraided_box k C (RevBraided D)
  isProdTwist := isProdTwist_pairTwist θ θ'

end DefectTQFT.RTDefect

end
