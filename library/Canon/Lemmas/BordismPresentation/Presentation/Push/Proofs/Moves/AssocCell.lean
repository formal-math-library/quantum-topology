/-
The associativity of the algebra at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BraidCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.AssocAbsorb
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadSquares

/-!
# The associativity at the head

The cell `α` is read at the head of a nested product as two multiplications bracketed to the left
becoming two bracketed to the right.  A class of cells of paths with these members matches the
paragraphs of `α`, `α⁻¹`.

## Main definitions

* `Push.assocHead`.

## Main results

* `Push.isMatchedParagraph_alpha`, `Push.isMatchedParagraph_alphaInv`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorId tensorHom tensorHom₂
  tensorIso tensorObj associatorNatFirst associatorNatSecond compTensorRight compTensorLeft
  comp₃TensorLeft comp₃TensorRight associatorReadingIso readingBesideIso readingAfterIso
  pentagonator)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading PathReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon
variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Two pants bracketed to the left become two bracketed to the right by `α`. -/
def assocHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.of (.pants (letter :: L))) (.cons (.of (.pants L)) (.nil _))) ≅
      pathValue D (.cons (.cons letter (.of (.pants L))) (.cons (.of (.pants L)) (.nil _))) :=
  twoLayers D _ _ (pantsLayerIso D (letter :: L)) (pantsLayerIso D L) ≪≫
    (Forest.pantsAssoc D.assoc (nest (letterValue D) L)).symm ≪≫
    whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L).symm)
      (Forest.pantsHead D.mul (nest (letterValue D) L)) ≪≫
    whiskerLeftIso _ ((pantsLayerIso D L).symm ≪≫ (ρ_ _).symm)

/-- Pants beside a letter, read by the bracketing. -/
theorem isCompatible_pantsBeside (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible
      ((ribbonReading D h).square (.tensor (.of GeneratorHom.pants) (.id circle)) L)
      (BicatSquare.changeSides (Iso.refl _)
        (whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ (Iso.refl _).symm) ≪≫
          Iso.refl _ ≪≫ (whiskerRightIso (pairReadingInvIso D (letter :: L)).symm _ ≪≫ (ρ_ _).symm))
        (associatorNatFirst D.mul D.obj (nest (letterValue D) L) ≪≫
          whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso
            (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
              (nest (letterValue D) (letter :: L))).unit _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm :
          BicatSquare ((Canon.SymmetricMonoidalBicategoryData.associator
              (tensorObj D.obj D.obj) D.obj (nest (letterValue D) L)).hom ≫
              (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
                (nest (letterValue D) (letter :: L))).hom)
            (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
              (nest (letterValue D) L)).hom
            (tensorHom (tensorHom D.mul (𝟙 D.obj)) (𝟙 (nest (letterValue D) L)))
            ((Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
                (nest (letterValue D) (letter :: L))).inv ≫
              tensorHom D.mul (𝟙 (nest (letterValue D) (letter :: L))))))
      (readingBesideIso _ D.obj (nest (letterValue D) L)
          (Word.reading (letterValue D) (.tensor circle circle) (letter :: L)) ≪≫
        whiskerLeftIso _ (associatorReadingIso D.obj D.obj (nest (letterValue D) (letter :: L))))
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L)) := by
  have ht := LayerReading.isNatural_tensorPathSquare_nil
    ((ribbonReading D h).square (.of GeneratorHom.pants) (circle.flatten L))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  have h1 := PathReading.isCompatible_tensor_id (pantsReading D) (letter : PUnit.{u + 1}) L
  change BicatSquare.IsCompatible (BicatSquare.paste
    (Canon.SymmetricMonoidalBicategoryData.associatorNat D.mul (𝟙 D.obj)
      (𝟙 (nest (letterValue D) L)))
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id D.mul)
        ((PathReading.id (G := RibbonLayer) (layerHom := fun f => layerValue D f) circle).square L))
      (LayerReading.tensorPathSquare
        ((ribbonReading D h).square (.of GeneratorHom.pants) (circle.flatten L))
        (Layers.nil (G := RibbonLayer) (circle.flatten L))))) _ _ _
  rw [ht.eq_of_id]
  have h2 := (isCompatible_headSquare_pair D circle D.mul (letter :: L)).pasteLeft
    (associatorNatFirst D.mul D.obj (nest (letterValue D) L))
  have h3 := isCompatible_paste_unitInsertion
    (associatorNatFirst D.mul D.obj (nest (letterValue D) L))
    (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
      (nest (letterValue D) (letter :: L))).unit
    (X := 𝟙 (nest (letterValue D) (letter :: letter :: L))) (Iso.refl _) (Iso.refl _)
    (BicatSquare.equivalenceSquare
      (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj
        (nest (letterValue D) (letter :: L)))
      (tensorHom D.mul (𝟙 (nest (letterValue D) (letter :: L))))
      (Word.reading (letterValue D) circle (letter :: L)))
    (J := whiskerRightIso (pairReadingInvIso D (letter :: L)).symm _ ≪≫ (ρ_ _).symm)
    (by
      simp only [BicatSquare.equivalenceSquare]
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory)
  have h12 := h1.trans h2
  have h123 := h12.trans h3
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h123
  · exact Iso.trans_refl _
  · ext
    simp only [associatorReadingIso, readingBesideIso, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id,
      Category.id_comp]
    dsimp only [Word.reading, Word.flatten, Word.eval, nest, letterValue, letter]
    rw [← rightUnitor_naturality, ← unitors_equal]

open Canon.SymmetricMonoidalBicategoryData in
/-- `α` matches its cell at the head. -/
theorem matches_assocHead (h : D.RigidityLaw) (L : List PUnit.{u + 1}) :
    (ribbonReading D h).Matches
      (f := .comp (.tensor (.of GeneratorHom.pants) (.id circle)) (.of .pants))
      (g := .comp (.assoc circle circle circle)
        (.comp (.tensor (.id circle) (.of GeneratorHom.pants)) (.of .pants)))
      D.assoc.hom L (assocHead D L).hom := by
  have ht := LayerReading.isNatural_tensorPathSquare_nil
    ((ribbonReading D h).square (.of GeneratorHom.pants) (circle.flatten L))
  have h0 := PathReading.isCompatible_id_tensor (pantsReading D) (letter : PUnit.{u + 1}) L
  have h1 := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 D.obj))).tensor
    (isCompatible_headSquare_pair D circle D.mul L)).changeSides (Iso.refl _)
    (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
      ((pantsReading D).path L)).symm
  rw [BicatSquare.tensor_id_changeSides, tensorIso_refl] at h1
  erw [BicatSquare.changeSides_changeSides, Iso.refl_trans] at h1
  have h01 := h0.trans (h1.pasteLeft (associatorNatSecond D.obj D.mul (nest (letterValue D) L)))
  have h3 := isCompatible_paste_unitInsertion
    (associatorNatSecond D.obj D.mul (nest (letterValue D) L))
    (Canon.WeakInverse.tensorLeft D.obj (.ofEquivalence (associator D.obj D.obj
      (nest (letterValue D) L)))).unit
    (X := tensorHom (𝟙 D.obj) (Word.reading (letterValue D) circle L))
    (tensorId D.obj _) (comp₃TensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
      (tensorHom D.mul (𝟙 (nest (letterValue D) L))) (Word.reading (letterValue D) circle L))
    (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (BicatSquare.equivalenceSquare
      (associator D.obj D.obj (nest (letterValue D) L))
      (tensorHom D.mul (𝟙 (nest (letterValue D) L))) (Word.reading (letterValue D) circle L)))
    (J := tensorIso (Iso.refl (𝟙 D.obj)) (whiskerRightIso (pairReadingInvIso D L).symm _ ≪≫
      (ρ_ _).symm) ≪≫ (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
        ((pantsReading D).path L)).symm)
    (tensor_id_equivalenceSquare D.obj (associator D.obj D.obj (nest (letterValue D) L))
      (tensorHom D.mul (𝟙 (nest (letterValue D) L))) (Word.reading (letterValue D) circle L))
  have h' := h01.trans h3
  have hS₁ := (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q)
    (show _ = whiskerLeftIso (associator D.obj (tensorObj D.obj D.obj)
        (nest (letterValue D) L)).hom (ρ_ _ ≪≫ tensorIso (Iso.refl (𝟙 D.obj))
          (associatorReadingIso D.obj D.obj (nest (letterValue D) L))) from by
      ext
      simp only [readingAfterIso, associatorReadingIso, Iso.trans_hom, whiskerLeftIso_hom]
      erw [Category.comp_id, ← Bicategory.whiskerLeft_comp])
    (show _ = associatorReadingIso D.obj D.obj (nest (letterValue D) L) from by
      ext
      simp only [readingAfterIso, associatorReadingIso, Iso.trans_hom, whiskerLeftIso_hom]
      rw [show (tensorIso (Iso.refl (𝟙 D.obj))
          (Iso.refl (Word.reading (letterValue D) circle L))).hom = 𝟙 _ from tensor.map₂_id _]
      erw [Bicategory.whiskerLeft_id, Category.comp_id]
      dsimp only [Word.reading, Word.flatten, Word.eval, nest, letterValue, letter]
      rw [Bicategory.whiskerLeft_comp, Category.assoc])).mp h'
  have hA := ((isCompatible_pantsBeside D h L).comp
    (isCompatible_headSquare_pair D circle D.mul L)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      ((pantsReading D).path (letter :: L)) ((pantsReading D).path L)).symm
  have hB₁ := (hS₁.comp (isCompatible_headSquare_pair D circle D.mul L)).changeSides
    (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (Layers.lift letter ((pantsReading D).path L)) ((pantsReading D).path L)).symm
  have hB := (congrArg (fun p => BicatSquare.IsCompatible _ _ p _)
    (show _ = readingBesideIso _ D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) (.tensor circle circle) (letter :: L)) ≪≫
      whiskerLeftIso _ (associatorReadingIso D.obj D.obj (nest (letterValue D) (letter :: L)))
      from by
      ext
      simp only [readingBesideIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      erw [← Bicategory.whiskerLeft_comp, Category.assoc])).mp
    (((PathReading.isCompatible_assoc (G := RibbonLayer) (layerHom := fun f => layerValue D f)
      (obj := letterValue D) letter letter letter L).comp hB₁).changeSides
      (compTensorRight _ _ _)
      (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (Layers.nil _)
        ((Layers.lift letter ((pantsReading D).path L)).append ((pantsReading D).path L))).symm)
  change BicatSquare.IsNatural (BicatSquare.changeSides (compTensorRight _ _ _) _
    (BicatSquare.comp _ _)) (BicatSquare.changeSides (compTensorRight _ _ _) _
    (BicatSquare.comp _ _)) _ _
  refine BicatSquare.IsNatural.congr hA.symm hB.symm ?_
  refine isNatural_changeSides_factors (isNatural_pantsAssoc D.assoc (nest (letterValue D) L)) ?_ ?_
  · change _ = ((compTensorRight (tensorHom D.mul (𝟙 D.obj)) D.mul
        (nest (letterValue D) L)).hom ≫
      (tensorIso D.assoc (Iso.refl (𝟙 (nest (letterValue D) L)))).hom ≫
      (comp₃TensorRight (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj D.obj).hom
        (tensorHom (𝟙 D.obj) D.mul) D.mul (nest (letterValue D) L)).inv) ≫
      (comp₃TensorRight (Canon.SymmetricMonoidalBicategoryData.associator D.obj D.obj D.obj).hom
        (tensorHom (𝟙 D.obj) D.mul) D.mul (nest (letterValue D) L)).hom
    exact ((Category.assoc _ _ _).trans (congrArg₂ CategoryStruct.comp rfl
      ((Category.assoc _ _ _).trans ((congrArg₂ CategoryStruct.comp rfl
        (Iso.inv_hom_id _)).trans (Category.comp_id _))))).symm
  · have hJ : (whiskerLeftIso (tensorHom (𝟙 D.obj) (associator D.obj D.obj
            (nest (letterValue D) L)).inv)
          ((ρ_ (tensorHom (𝟙 D.obj) (tensorHom D.mul (𝟙 (nest (letterValue D) L))))).symm ≪≫
            whiskerLeftIso _ (tensorId D.obj _).symm) ≪≫
        comp₃TensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
            (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
            (Word.reading (letterValue D) circle L) ≪≫
          tensorIso (Iso.refl (𝟙 D.obj)) (whiskerRightIso (pairReadingInvIso D L).symm _ ≪≫
              (ρ_ _).symm) ≪≫
            (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
              ((pantsReading D).path L)).symm).hom =
        (compTensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
            (tensorHom D.mul (𝟙 (nest (letterValue D) L)))).hom ≫
          (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L).symm).hom ≫ (ρ_ _).inv := by
      exact tensorLeft_layerIso D.obj (tensorHom D.mul (𝟙 (nest (letterValue D) L)))
        (pairReadingInvIso D L)
    rw [hJ]
    refine Eq.trans ?_ (Eq.trans (move_twoLayers (pairReadingInvIso D (letter :: L))
      (pairReadingInvIso D L)
      (Forest.pantsAssoc D.assoc (nest (letterValue D) L))
      (compTensorLeft D.obj (associator D.obj D.obj (nest (letterValue D) L)).inv
        (tensorHom D.mul (𝟙 (nest (letterValue D) L))))
      (tensorIso (Iso.refl (𝟙 D.obj)) (pantsLayerIso D L).symm)) ?_)
    · congr 1
    · congr 1
      dsimp only [Forest.pantsHead, nest, letterValue, letter, Word.flatten]
      generalize Forest.pantsAssoc D.assoc (nest (fun _ => D.obj) L) = PA
      generalize compTensorLeft D.obj _ (tensorHom D.mul (𝟙 (nest (fun _ => D.obj) L))) = C
      dsimp [bicategoricalComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
      bicategory

variable {D} {Q : CellClass.{w, v, u₁, u} D} {h : D.RigidityLaw}

/-- `α` is matched by its cell at the head. -/
theorem isMatchedParagraph_alpha (hQ : ∀ L, Q (assocHead D L).hom) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.alpha)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.alpha).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ matches_assocHead D h L

/-- `α⁻¹` is matched by the inverse cell at the head. -/
theorem isMatchedParagraph_alphaInv (hQ : ∀ L, Q (assocHead D L).inv) :
    IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv) := fun L => by
  refine ⟨_, hQ L, ?_⟩
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.alphaInv)) L _
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.alphaInv).trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  exact e ▸ (matches_assocHead D h L).inv

end BordismPresentation.Push
