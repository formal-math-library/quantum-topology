/-
The ribbon category whose algebras label the surfaces between two regions.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.PairRibbon
import Canon.TensorCat.AdditiveCompletion
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.LinearRibbonCat
import Canon.TensorCat.TwistPivotal

/-!
# Folding two regions

A surface defect between the Reshetikhin–Turaev theories of two ribbon categories `C` and `D` is,
after folding along it, a boundary of the theory of `C ⊠ D^rev`, where `D^rev` is `D` with the
reversed braiding and the inverse twist.  It is labelled by an algebra in that category.

## Main definitions

* `FurtherTheory.RTDefect.foldedCategory k h h'`: the ribbon category `C ⊠ D^rev`.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.RTDefect (pairTwist pairRightRigid)

noncomputable section

universe v w u

namespace FurtherTheory.RTDefect

section Folded

variable (k : Type v) [Field k]
  (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (D : Type (v + 1)) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The linear monoidal category of the pairs of an object of `C` and one of the reverse of `D`. -/
abbrev foldedPairs : LinearMonoidalCat.{v, v, v + 1} k where
  carrier := LinearProduct k C (RevBraided D)

variable {C D} [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D]
  [RightRigidCategory D]

attribute [local instance] pairRightRigid

/-- The **folded category** `C ⊠ D^rev` of two ribbon categories `(C, θ)` and `(D, θ')` that are
linear over `k`, as a ribbon category: the Deligne product of `C` and of the reverse of `D`.

Its objects are the formal finite direct sums of pairs `X ⊠ Y`, the morphisms from `X ⊠ Y` to
`X' ⊠ Y'` are `Hom(X, X') ⊗ Hom(Y, Y')`, and tensor products and duals are taken in each factor.
The braiding is that of `C` in the first factor and the inverse of that of `D` in the second, and
the twist of `X ⊠ Y` is `θ_X ⊠ θ'_Y⁻¹`.

See more: fsv-bicategories-boundary-conditions p.11
See more: kmrs-domain-walls-between p.5
See more: kmrs-domain-walls-between p.7
Convention: formal direct sums without images of idempotents (Müger's form), which is Deligne's product for semisimple categories with scalar endomorphisms of simple objects, such as modular ones; formed for all linear ribbon categories. -/
def foldedCategory {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (h : IsRibbon θ) (h' : IsRibbon θ') :
    LinearRibbonCat.{v + 1, v} k where
  Obj := additiveCompletion (foldedPairs k C D)
  rightRigid := additiveCompletion.rightRigidCategory (foldedPairs k C D)
  braided := DeligneProduct.braidedCategory (K := C) (L := RevBraided D)
  twist := additiveTwist (C := foldedPairs k C D) (pairTwist θ θ')
  isRibbon := isRibbon_additiveTwist (C := foldedPairs k C D) (isRibbon_pairTwist h h')

end Folded

/-- The pivotal structure of a linear ribbon category is the one that belongs to its twist. -/
instance ribbonPivotal {k : Type u} [CommRing k] (E : LinearRibbonCat.{v, w} k) :
    PivotalCategoryB E.Obj :=
  twistPivotal E.twist E.isRibbon.1

end FurtherTheory.RTDefect

end
