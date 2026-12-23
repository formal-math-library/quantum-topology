import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.InsertionInterchange
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NamedCells

/-!
# Passages of pairs of letters

Two pairs of letters pass each other twice by cancelling, and behind the bracketing of its product
a pair passes another as its letters do. These equations involve exchanges alone, so they are
instances of coherence for letters.

## Main definitions

* `CobordismLow.passesCancel`: the passages of two pairs and their
  cancellation.
* `CobordismLow.productPassSquare`: the bracketing of the product carried past a second pair.

## Main results

* `CobordismLow.isNatural_pairInsert_productPass`, `CobordismLow.productPass_cancel`: the passages
  of a product are those of its letters.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- Passages of two pairs past each other, done twice, cancel. -/
abbrev passesCancel (a b z : M) :
    swapPairTwice a b z ≫ swapPairTwice a b z ≅ 𝟙 _ :=
  whiskerLeftIso _ (pairsSlide a b a b z) ≪≫ cancelPasses a b z

/-- The product of a pair is carried to its letters behind the exchange with a second pair. -/
abbrev productPassSquare (a b z : M) :
    BicatSquare (swapPair (tensorObj a b) a b z) (swapPairTwice a b z)
      (associator a b (tensorObj a (tensorObj b z))).hom
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).hom)) :=
  whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (swapPairInverse (tensorObj a b) a b z).unit _)
      _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (pairSplit a b z).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (passesCancel a b z) ≪≫ ρ_ _)

/-- The comparison of an equivalence behind a pair with its unit. -/
abbrev pairUnit (a b : M) {x y : M} (q : x ≌ y) :
    𝟙 (tensorObj a (tensorObj b x)) ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 b) q.hom) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 b) q.inv) :=
  (tensorIso (Iso.refl _) (tensorId b x) ≪≫ tensorId a (tensorObj b x)).symm ≪≫
    tensorIso (Iso.refl _) (tensorIso (Iso.refl _) q.unit) ≪≫
    (tensorComp (𝟙 a) (tensorHom (𝟙 b) q.hom) (𝟙 a) (tensorHom (𝟙 b) q.inv) ≪≫
      tensorIso (λ_ (𝟙 a)) (compTensorLeft b q.hom q.inv)).symm

/-- Behind the bracketing of the product, its exchange with a pair is that of the letters. -/
theorem isNatural_pairInsert_productPass (a b z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (pairInsertSquare (tensorObj a b) a b z) (productPassSquare a b z))
      (BicatSquare.comp (blockPull (tensorObj a b) a b z) (pairSplit a b z))
      (associatorNatThird a b (associator a b z).hom).hom
      (associatorNatThird a b (associator a b z).hom).inv := by
  let l := Named.letter fun o : Option Bool => o.elim z fun i => cond i b a
  let a' := l (some false)
  let b' := l (some true)
  let z' := l none
  have h : BicatSquare.IsNatural
      (BicatSquare.comp (pairInsertSquare (tensorObj a' b') a' b' z') (productPassSquare a' b' z'))
      (BicatSquare.comp (blockPull (tensorObj a' b') a' b' z') (pairSplit a' b' z'))
      (associatorNatThird a' b' (associator a' b' z').hom).hom
      (associatorNatThird a' b' (associator a' b' z').hom).inv :=
    Named.cell_eq _ _
  exact Eq.mp (by rfl) (congrArg Named.Cell.val h)

/-- The bracketing of the product of a pair and its passage cancel structurally. -/
theorem productPass_cancel (a b z : M) :
    whiskerLeftIso (associator a b (tensorObj a (tensorObj b z))).hom
          ((λ_ _).symm ≪≫ whiskerRightIso (passesCancel a b z).symm _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _
              (secondFirst a (swapPairSquare b a b z) (swapPairSquare a a b (tensorObj b z)))) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (productPassSquare a b z)
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) (associator a b z).inv) ≫
            pullPair (tensorObj a b) a b z) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (pairUnit a b (associator a b z)).symm _ ≪≫ λ_ _) =
      (associator a b (tensorObj a (tensorObj b z))).unit.symm ≪≫
        (swapPairInverse (tensorObj a b) a b z).unit := by
  let l := Named.letter fun o : Option Bool => o.elim z fun i => cond i b a
  let a' := l (some false)
  let b' := l (some true)
  let z' := l none
  have h := Named.val_hom_eq
    (whiskerLeftIso (associator a' b' (tensorObj a' (tensorObj b' z'))).hom
          ((λ_ _).symm ≪≫ whiskerRightIso (passesCancel a' b' z').symm _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _
              (secondFirst a' (swapPairSquare b' a' b' z')
                (swapPairSquare a' a' b' (tensorObj b' z')))) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (productPassSquare a' b' z')
          (tensorHom (𝟙 a') (tensorHom (𝟙 b') (associator a' b' z').inv) ≫
            pullPair (tensorObj a' b') a' b' z') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (pairUnit a' b' (associator a' b' z')).symm _ ≪≫ λ_ _))
    ((associator a' b' (tensorObj a' (tensorObj b' z'))).unit.symm ≪≫
        (swapPairInverse (tensorObj a' b') a' b' z').unit)
  exact Iso.ext (Eq.mp (by rfl) h)

end CobordismLow
