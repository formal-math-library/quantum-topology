/-
An inserted pair commutes with the merge of an older colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassLayers
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairShiftPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairPass

/-!
# An inserted pair commutes with merges

The slide past an inserted pair is pasted from three layers, and each of them commutes with pants
and their exchange with what is inserted so far.  So an action past a pair in the two newest slots
carries the merge of a colour to its merge behind the pair.

## Main results

* `Push.Forest.isCompatible_pantsSwap_coev`, `Push.Forest.isCompatible_pairShiftMerge`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  (m : tensorObj a a ⟶ a) (k : unit ⟶ tensorObj a a)

/-- The slide past a pair, as the composite of its layers. -/
theorem coevSlide_eq (Y : M) :
    coevSlide k Y = BicatSquare.changeSides (comp₃TensorLeft a (leftUnitor Y).inv
        (tensorHom k (𝟙 Y)) (associator a a Y).hom) (Iso.refl _) (slideLayers k a Y) := by
  simp only [coevSlide, coevHeadSlide_eq]
  ext
  simp

/-- Composites of three behind two factors, composed in two ways. -/
theorem comp₃TensorLeftTwice_eq {p q r t : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    whiskerLeftIso _ (compTensorLeftTwice a a g h) ≪≫ compTensorLeftTwice a a f (g ≫ h) =
      comp₃TensorLeftTwice a a f g h := by
  have h₁ := HomFunctor.compTensorLeft_natural_right a (tensorHom (𝟙 a) f)
    (compTensorLeft a g h).hom
  simp only [compTensorLeftTwice, comp₃TensorLeftTwice, comp₃TensorLeft]
  generalize compTensorLeft a g h = C₀,
    compTensorLeft a (tensorHom (𝟙 a) g) (tensorHom (𝟙 a) h) = C₁,
    compTensorLeft a f (g ≫ h) = C₂,
    compTensorLeft a (tensorHom (𝟙 a) f) (tensorHom (𝟙 a) (g ≫ h)) = C₃,
    compTensorLeft a (tensorHom (𝟙 a) f) (tensorHom (𝟙 a) g ≫ tensorHom (𝟙 a) h) = C₄ at h₁ ⊢
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [reassoc_of% h₁]
  erw [← HomFunctor.tensorHom₂_comp]
  simp

/-- Pants past a pair inserted at the head: the slide past the pair carries their square to their
exchanges with the two members. -/
theorem isCompatible_pantsSwap_coev :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSlide k X))
        (pairShiftCarries k (pantsHead m X)))
      (BicatSquare.paste (pantsHeadNat m (coevHead k X)) (coevSlide k X))
      (Carries.id (pantsHead m X))
      ((pantsSwap m (tensorObj a X)).comp (pantsSwap m X).shift) := by
  have h := (isCompatible_unitLayer m X).comp
    ((isCompatible_middleLayer k m X).comp (isCompatible_pairLayer m a a X))
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste,
    ← BicatSquare.comp_paste, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
  have eN : BicatSquare.comp
      (Iso.symm (leftUnitorNat (pantsHead m X)).mate)
      (BicatSquare.comp (Iso.symm (elbowExchangeSquare k (pantsHead m X)))
        (Iso.symm (associatorNatThird a a (pantsHead m X)))) =
      (coevHeadNat k (pantsHead m X)).symm := by
    rw [coevHeadNat_eq_layers, BicatSquare.paste_symm, BicatSquare.paste_symm]
  have eT : BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSlide k X) =
      BicatSquare.changeSides
        (comp₃TensorLeftTwice a a (leftUnitor X).inv (tensorHom k (𝟙 X)) (associator a a X).hom)
        (comp₃TensorLeft a (leftUnitor (tensorObj a X)).inv (tensorHom k (𝟙 (tensorObj a X)))
          (associator a a (tensorObj a X)).hom)
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (unitInsertSquare a X))
          (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevPassSquare k a X))
            (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairInsertSquare a a a X)))) := by
    rw [coevSlide_eq, tensor_id_changeSides, tensor_id_comp_comp,
      BicatSquare.changeSides_changeSides, tensorIso_refl, Iso.trans_refl]
  have eP : pantsHeadNat m (coevHead k X) =
      BicatSquare.changeSides
        (comp₃TensorLeftTwice a a (leftUnitor X).inv (tensorHom k (𝟙 X)) (associator a a X).hom)
        (comp₃TensorLeft a (leftUnitor X).inv (tensorHom k (𝟙 X)) (associator a a X).hom)
        (BicatSquare.comp (pantsOfNat m (leftUnitor X).inv)
          (BicatSquare.comp (pantsOfNat m (tensorHom k (𝟙 X)))
            (pantsOfNat m (associator a a X).hom))) := by
    rw [← comp₃TensorLeftTwice_eq]
    change pantsHeadNat m ((leftUnitor X).inv ≫ tensorHom k (𝟙 X) ≫ (associator a a X).hom) = _
    rw [pantsHeadNat_comp, pantsHeadNat_comp, BicatSquare.comp_changeSides_right,
      BicatSquare.changeSides_changeSides]
    rfl
  have h₁ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSlide k X))
        (BicatSquare.paste (coevSlide k (tensorObj a X))
          (Iso.symm (coevHeadNat k (pantsHead m X)) :
            BicatSquare (pantsHead m X) (tensorHom (𝟙 a) (tensorHom (𝟙 a) (pantsHead m X)))
              (coevHead k (tensorObj a (tensorObj a X))) (coevHead k (tensorObj a X)))))
      (BicatSquare.paste (pantsHeadNat m (coevHead k X)) (coevSlide k X))
      (whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
      (passTwice m a a X) := by
    rw [eT, eP, ← eN, coevSlide_eq, coevSlide_eq]
    erw [← BicatSquare.changeSides_refl (BicatSquare.comp
      (Iso.symm (leftUnitorNat (pantsHead m X)).mate) _)]
    simp only [BicatSquare.paste_changeSides]
    exact h.changeSides _ _
  have h₂ := ((isCompatible_pairShiftCarries_layers k (pantsHead m X)).symm.pasteLeft
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSlide k X))).trans h₁
  convert h₂ using 1
  · clear * -
    dsimp only [Carries.id]
    generalize tensorId a (tensorObj a X) = ι
    ext
    dsimp [whiskerLeftIso, whiskerRightIso]
    symm
    calc
      _ = 𝟙 _ ⊗≫ ι.hom ▷ pantsHead m X ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by bicategory
  · change _ = whiskerLeftIso _ (shiftTwice (pantsHead m X)).symm ≪≫
      whiskerLeftIso _ (shiftTwice (pantsHead m X)) ≪≫
        (pantsSwap m (tensorObj a X)).comp (pantsSwap m X).shift
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_inv_hom_assoc]

variable {m}

/-- An action past a pair carries the merge of a colour to its merge behind the pair. -/
theorem isCompatible_pairShiftMerge {p : tensorObj a X ⟶ X} (μ : Carries (pantsHead m X) p p) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairShiftCarries k p))
        (pairShiftCarries k p))
      (BicatSquare.paste (pantsHeadNat m (coevHead k X)) (pairShiftCarries k p))
      μ ((pantsSwap m (tensorObj a X)).comp ((pantsSwap m X).comp μ.shift).shift) := by
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have h := (isCompatible_pairShiftCarries k μ).rotate
  rw [← Iso.symm_hom, ← Iso.symm_hom, BicatSquare.tensor_symm, hid] at h
  have hP := BicatSquare.IsNatural.isCompatible_paste h
  have hc := (isCompatible_carriesComp (isCompatible_pantsSwap_coev m k) hP).changeFaces
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (isCompatible_pairShiftCarries_layers k p))
    (isCompatible_pairShiftCarries_layers k p)
  rw [(respects_leftUnitor μ).changeSides_eq] at hc
  have hs := ((respects_assoc (pantsSwap m (tensorObj a X)) (pantsSwap m X).shift
    μ.shift.shift).trans
    ((respects_compTensorLeft (pantsSwap m X) μ.shift).whiskerLeft
      (pantsSwap m (tensorObj a X)))).changeSides_eq
  rw [show shiftTwice p = _ ≪≫ _ from rfl, hs] at hc
  exact hc

end BordismPresentation.Push.Forest
