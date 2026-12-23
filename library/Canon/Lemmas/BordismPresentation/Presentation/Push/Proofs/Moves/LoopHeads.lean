/-
The loop opened and closed at the cup of the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairHeads
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopFrame

/-!
# A loop at the cup of the head

A cup opens a loop into a pair followed by pants, and such a pair and pants close to a cup.

## Main definitions

* `Push.headMap`, `Push.pairPantsHead`: cells at the head and the head of a pair followed by pants.
* `Push.loopHead`, `Push.loopCloseHead`: the loop opened and closed.

## Main results

* `Push.isNatural_loopHead`, `Push.isNatural_loopCloseHead`: they are read by `u ◁ ε†`, `u ◁ ε`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂
  compTensorRight associatorReadingIso)
open Canon.SymmetricMonoidalComputad (Word PathReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A cell between 1-cells of words, at the head of a nested product. -/
abbrev headMap {x y : Word PUnit.{u + 1}} {f g : x.eval (letterValue D) ⟶ y.eval (letterValue D)}
    (θ : f ⟶ g) (L : List PUnit.{u + 1}) :
    headValue D x y f L ≫ 𝟙 _ ⟶ headValue D x y g L ≫ 𝟙 _ :=
  (x.readingInv (letterValue D) L ◁
    tensorHom₂ θ (𝟙 (𝟙 (nest (letterValue D) L))) ▷ y.reading (letterValue D) L) ▷ 𝟙 _

/-- The squares at the head are natural in the 1-cell. -/
theorem isNatural_headMap {x y : Word PUnit.{u + 1}}
    {f g : x.eval (letterValue D) ⟶ y.eval (letterValue D)} (θ : f ⟶ g) (L : List PUnit.{u + 1}) :
    BicatSquare.IsNatural (headSquare D x y f L) (headSquare D x y g L)
      (tensorHom₂ θ (𝟙 (𝟙 (nest (letterValue D) L)))) (headMap D θ L) := by
  simp only [BicatSquare.IsNatural, headSquare, headMap]
  generalize tensorHom₂ θ (𝟙 (𝟙 (nest (letterValue D) L))) = p
  generalize (x.readingInverse (letterValue D) L).unit = U
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (p ▷ y.reading (letterValue D) L) ≫
        U.hom ▷ (tensorHom g (𝟙 _) ≫ y.reading (letterValue D) L)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The cup of a pair followed by pants is the pair followed by pants at the head. -/
def pairPantsHead (L : List PUnit.{u + 1}) :
    headValue D .unit circle ((D.unit ≫ D.comul) ≫ D.mul) L ≫ 𝟙 _ ≅
      pathValue D (.cons (.of (.pair L)) (.cons (.of (.pants L)) (.nil _))) :=
  ρ_ _ ≪≫ whiskerLeftIso _ (ρ_ _) ≪≫
    (twoLayers D _ _ (pairLayerIso D L) (pantsLayerIso D L) ≪≫
      Forest.coevPants D.mul _ _).symm

/-- The cup of a pair followed by pants is read by a pair and pants. -/
theorem isNatural_pairPantsHead (L : List PUnit.{u + 1}) :
    BicatSquare.IsNatural (headSquare D .unit circle ((D.unit ≫ D.comul) ≫ D.mul) L)
      (((pairReading D).comp (pantsReading D)).square L) (𝟙 _) (pairPantsHead D L).hom := by
  change BicatSquare.IsNatural (headSquare D .unit circle _ L)
    (BicatSquare.changeSides (compTensorRight (D.unit ≫ D.comul) D.mul _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.cons (.of (.pair L)) (.nil _))
        (.cons (.of (.pants L)) (.nil _))).symm
      (BicatSquare.comp (headSquare D .unit (.tensor circle circle) (D.unit ≫ D.comul) L)
        (headSquare D (.tensor circle circle) circle D.mul L))) _ _
  have hU := readingInverse_pair_unit D L
  simp only [BicatSquare.IsNatural, pairPantsHead, twoLayers, Forest.coevPants]
  generalize compTensorRight (D.unit ≫ D.comul) D.mul (nest (letterValue D) L) = C
  have e₁ : pairLayerIso D L = whiskerLeftIso _ (whiskerLeftIso
      (tensorHom (D.unit ≫ D.comul) (𝟙 (nest (letterValue D) L)))
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L))) := rfl
  have e₂ : pantsLayerIso D L =
      whiskerRightIso (pairReadingInvIso D L) _ ≪≫ whiskerLeftIso _ (ρ_ _) := rfl
  simp only [headSquare, e₁, e₂, Layers.evalAppend]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] at hU ⊢
  revert hU
  generalize (Word.readingInverse (letterValue D) (Word.tensor circle circle) L).unit = U
  intro hU
  have hU' : U.hom = (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
        (nest (letterValue D) L)).unit.hom ≫
      (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
          (nest (letterValue D) L)).hom ◁ (pairReadingInvIso D L).inv ≫
        (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).inv ▷
          Word.readingInv (letterValue D) (Word.tensor circle circle) L := by
    rw [← hU]; simp
  rw [hU']
  generalize associatorReadingIso D.obj D.obj (nest (letterValue D) L) = R
  generalize pairReadingInvIso D L = P
  generalize (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
    (nest (letterValue D) L)).unit = A
  dsimp only [Word.readingInverse, Canon.WeakInverse.ofEquivalence]
  dsimp only [layerValue, headValue, Forest.pantsHead, Forest.cupHead,
    Canon.SymmetricMonoidalBicategoryData.coevHead, nest, letterValue, letter, Layers.eval,
    Layer.eval]
  generalize (Canon.SymmetricMonoidalBicategoryData.leftUnitor (nest (letterValue D) L)).unit = V
  symm
  calc _ = 𝟙 _ ⊗≫ (V.hom ▷ tensorHom ((D.unit ≫ D.comul) ≫ D.mul) (𝟙 (nest (letterValue D) L)) ≫
        _ ◁ (C.inv ≫ tensorHom (D.unit ≫ D.comul) (𝟙 (nest (letterValue D) L)) ◁
          ((λ_ (tensorHom D.mul (𝟙 (nest (letterValue D) L)))).inv ≫
            (A.hom ≫ _ ◁ P.inv ≫ R.inv ▷ _) ▷
              tensorHom D.mul (𝟙 (nest (letterValue D) L))))) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A loop opened at the cup. -/
def loopHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.cup L)) (.nil _)) ⟶
      pathValue D (.cons (.of (.pair L)) (.cons (.of (.pants L)) (.nil _))) :=
  headMap D (x := .unit) (y := circle) (loopAtCup D) L ≫ (pairPantsHead D L).hom

/-- A loop closed at the cup. -/
def loopCloseHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.pair L)) (.cons (.of (.pants L)) (.nil _))) ⟶
      pathValue D (.cons (.of (.cup L)) (.nil _)) :=
  (pairPantsHead D L).inv ≫ headMap D (x := .unit) (y := circle) (loopAtCupClose D) L

/-- A loop opened at the cup is read by `u ◁ ε†`. -/
theorem isNatural_loopHead (L : List PUnit.{u + 1}) :
    BicatSquare.IsNatural ((cupReading D).square L)
      (((pairReading D).comp (pantsReading D)).square L)
      (tensorHom₂ (loopAtCup D) (𝟙 (𝟙 (nest (letterValue D) L)))) (loopHead D L) := by
  have h := (isNatural_headMap D (x := .unit) (y := circle) (loopAtCup D) L).trans
    (isNatural_pairPantsHead D L)
  rwa [Category.comp_id] at h

/-- A loop closed at the cup is read by `u ◁ ε`. -/
theorem isNatural_loopCloseHead (L : List PUnit.{u + 1}) :
    BicatSquare.IsNatural (((pairReading D).comp (pantsReading D)).square L)
      ((cupReading D).square L)
      (tensorHom₂ (loopAtCupClose D) (𝟙 (𝟙 (nest (letterValue D) L)))) (loopCloseHead D L) := by
  have h := (BicatSquare.IsNatural.inv_cells (p := Iso.refl _) (q := pairPantsHead D L)
    (isNatural_pairPantsHead D L)).trans
      (isNatural_headMap D (x := .unit) (y := circle) (loopAtCupClose D) L)
  rwa [Iso.refl_inv, Category.id_comp] at h

end BordismPresentation.Push
