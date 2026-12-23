/-
The braiding of the algebra at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairHeads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Slots

/-!
# The braiding at the head

The cell `β` is read at the head of a nested product as the pants absorbing an exchange of their
two inputs.  A class of cells of paths with these members matches the paragraphs of `β`, `β⁻¹`.

## Main definitions

* `Push.braidHead`.

## Main results

* `Push.isMatchedParagraph_beta`, `Push.isMatchedParagraph_betaInv`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂
  tensorIso compTensorRight associatorReadingIso)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading)

noncomputable section

namespace BordismPresentation.Push

/-- A cell between a 1-cell and a composite, behind an inserted equivalence. -/
theorem isNatural_equivalenceSquare_comp {M : Type*} [Bicategory M] {a b m n : M} (e : a ≌ b)
    {F : a ⟶ m} (S : a ⟶ a) (l : m ⟶ n) (p : F ⟶ S ≫ F) :
    BicatSquare.IsNatural (BicatSquare.equivalenceSquare e F l)
      (BicatSquare.comp (BicatSquare.equivalenceSquare e S e.hom)
        (BicatSquare.equivalenceSquare e F l)) p
      (𝟙 _ ⊗≫ e.inv ◁ (p ⊗≫ S ◁ e.unit.hom ▷ F) ▷ l ⊗≫ 𝟙 _) := by
  dsimp [BicatSquare.IsNatural, BicatSquare.equivalenceSquare, whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ (p ⊗≫ S ◁ e.unit.hom ▷ F) ▷ l ⊗≫
        e.unit.hom ▷ (S ≫ e.hom ≫ e.inv ≫ F ≫ l) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ (p ⊗≫ S ◁ e.unit.hom ▷ F) ▷ l ≫
        e.unit.hom ▷ ((S ≫ (e.hom ≫ e.inv) ≫ F) ≫ l)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The pants absorb an exchange of their two inputs by `β`. -/
def braidHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.pants L)) (.nil _)) ≅
      pathValue D (.cons (.swap letter letter L) (.cons (.of (.pants L)) (.nil _))) :=
  (whiskerRightIso
      (pantsLayerIso D L ≪≫ Forest.pantsBraid D.mul D.braid (nest (letterValue D) L) :
        layerValue D (.pants L) ≅ _) (𝟙 (nest (letterValue D) (letter :: L))) :
      pathValue D (.cons (.of (.pants L)) (.nil _)) ≅ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (Canon.SymmetricMonoidalBicategoryData.swapHead D.obj D.obj
      (nest (letterValue D) L))
      (whiskerRightIso (pantsLayerIso D L).symm (𝟙 (nest (letterValue D) (letter :: L))))

variable {D} (h : D.RigidityLaw)

/-- `β` matches its cell at the head. -/
theorem matches_braidHead (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches (f := .of .pants)
      (g := .comp (.braiding circle circle) (.of .pants)) D.braid.hom L (braidHead D L).hom := by
  change BicatSquare.IsNatural (headSquare D (.tensor circle circle) circle D.mul L)
    (BicatSquare.changeSides (compTensorRight _ D.mul _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
        (.cons (.swap letter letter L) (.nil _))
        (.cons (.of (.pants L)) (.nil _))).symm
      (BicatSquare.comp
        ((Canon.SymmetricMonoidalComputad.PathReading.swap (G := RibbonLayer)
          (layerHom := fun f => layerValue D f) letter letter).square L)
        (headSquare D (.tensor circle circle) circle D.mul L))) _ _
  have hA := (isCompatible_headSquare_pair D circle D.mul L).symm
  have hS := BicatSquare.isCompatible_changeEnds
    (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).symm
    (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).symm
    (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (Canon.SymmetricMonoidalBicategoryData.swapHeadSquare D.obj D.obj (nest (letterValue D) L)))
  refine BicatSquare.IsNatural.congr hA ((hS.comp hA).changeSides _ _) ?_
  rw [BicatSquare.comp_changeSides, BicatSquare.changeSides_changeSides]
  refine (isNatural_equivalenceSquare_comp
    (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj (nest (letterValue D) L))
    (tensorHom (Canon.SymmetricMonoidalBicategoryData.braiding D.obj D.obj)
      (𝟙 (nest (letterValue D) L))) _
    ((tensorIso D.braid (Iso.refl _)).hom ≫
      (compTensorRight (Canon.SymmetricMonoidalBicategoryData.braiding D.obj D.obj) D.mul
        (nest (letterValue D) L)).inv)).changeSides ?_ ?_
  · simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    erw [Iso.inv_hom_id, Category.comp_id]
    rfl
  · simp only [braidHead, pantsLayerIso, Forest.pantsBraid, Layers.evalAppend]
    rw [show (λ_ _ ≪≫ whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _) = pairReadingInvIso D L from rfl]
    generalize pairReadingInvIso D L = K
    generalize tensorIso D.braid (Iso.refl (𝟙 (nest (letterValue D) L))) = p
    generalize compTensorRight (Canon.SymmetricMonoidalBicategoryData.braiding D.obj D.obj) D.mul
      (nest (letterValue D) L) = C
    dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp]
    dsimp only [Word.reading, Word.readingInv, Word.flatten, Word.eval, layerValue, headValue,
      Forest.pantsHead, nest, letterValue, letter, Layers.eval, Layer.eval,
      Canon.SymmetricMonoidalBicategoryData.swapHead]
    calc _ = 𝟙 _ ⊗≫ (K.inv ≫ K.hom) ▷ tensorHom D.mul (𝟙 (nest (letterValue D) L)) ⊗≫
          (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).inv ◁ (p.hom ≫ C.inv) ⊗≫
          ((Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).inv ≫
            tensorHom (Canon.SymmetricMonoidalBicategoryData.braiding D.obj D.obj)
              (𝟙 (nest (letterValue D) L))) ◁
            (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
              (nest (letterValue D) L)).unit.hom ▷ tensorHom D.mul (𝟙 (nest (letterValue D) L)) ⊗≫
          ((Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
            (nest (letterValue D) L)).inv ≫
            tensorHom (Canon.SymmetricMonoidalBicategoryData.braiding D.obj D.obj)
              (𝟙 (nest (letterValue D) L)) ≫
            (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
              (nest (letterValue D) L)).hom) ◁
            K.inv ▷ tensorHom D.mul (𝟙 (nest (letterValue D) L)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {Q : CellClass.{w, v, u₁, u} D} {h}

/-- `β` is matched by its cell at the head. -/
theorem isMatchedParagraph_beta (hQ : ∀ L, Q (braidHead D L).hom) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.beta) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.beta)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.beta).trans (heq_normCell D _ rfl rfl
    HEq.rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ matches_braidHead h L

/-- `β⁻¹` is matched by the inverse cell at the head. -/
theorem isMatchedParagraph_betaInv (hQ : ∀ L, Q (braidHead D L).inv) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.betaInv) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.betaInv)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.betaInv).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    HEq.rfl))
  exact e ▸ (matches_braidHead h L).inv

end BordismPresentation.Push
