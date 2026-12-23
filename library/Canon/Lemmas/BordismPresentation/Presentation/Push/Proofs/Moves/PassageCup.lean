/-
A letter passes the cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AbsorbPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerPassages
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.CoevSquare

/-!
# The passage of the cup

The braiding of a letter at the cup is read as a cup behind the letter followed by their exchange,
and as a cup in front.  These differ by the slide of the letter past the cup at the head.  On open
forests the slide only forgets the unit of an effect, since the absorption of the cup respects the
passage of the colours.  So the passage of the cup is tracked.

## Main definitions

* `Push.cupPassageHead`: the slide past the cup between the two paths.

## Main results

* `Push.isInvertible_cupPassageHead`, `Push.hasPassage_cup`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare WeakInverse)

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- A square is compatible with itself above a removed identity. -/
theorem isCompatible_paste_removed {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'}
    {g : b ⟶ b'} (s : BicatSquare u v f g) {h : b ⟶ b} (t : h ≅ 𝟙 b) :
    BicatSquare.IsCompatible s
      (BicatSquare.paste s
        (Iso.symm (whiskerRightIso t g ≪≫ λ_ g ≪≫ (ρ_ g).symm) : BicatSquare h (𝟙 b') g g))
      ((ρ_ u).symm ≪≫ whiskerLeftIso u t.symm) (ρ_ v).symm := by
  dsimp [BicatSquare.IsCompatible, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A slide of a cup past an exchange, followed on two scans with keeping effects. -/
theorem openConjugate_passage {W₀ W₁ W₂ X : B} {f₁ U : W₀ ⟶ W₁} {σ : W₁ ⟶ W₂}
    {f₂ K : W₀ ⟶ W₂} {O₀ : W₀ ⟶ X} {O₁ : W₁ ⟶ X} {O₂ : W₂ ⟶ X} (jU : f₁ ≅ U) (jK : f₂ ≅ K)
    (A : U ≫ O₁ ≅ O₀) (E : σ ≫ O₂ ≅ O₁) (F : K ≫ O₂ ≅ O₀) (Z : U ≫ σ ≅ K)
    (h : U ◁ E.hom ≫ A.hom = (α_ U σ O₂).inv ≫ Z.hom ▷ O₂ ≫ F.hom) :
    (BicatSquare.comp (v := O₁)
        (whiskerRightIso jU O₁ ≪≫ A ≪≫ (ρ_ O₀).symm : BicatSquare O₀ O₁ f₁ (𝟙 X))
        (BicatSquare.comp (E ≪≫ (ρ_ O₁).symm : BicatSquare O₁ O₂ σ (𝟙 X))
          (BicatSquare.idSides O₂))).inv ≫
      (whiskerRightIso jU (σ ≫ 𝟙 W₂) ≪≫ whiskerLeftIso U (ρ_ σ) ≪≫ Z ≪≫ jK.symm ≪≫
          (ρ_ f₂).symm).hom ▷ O₂ ≫
      (BicatSquare.comp (v := O₂)
        (whiskerRightIso jK O₂ ≪≫ F ≪≫ (ρ_ O₀).symm : BicatSquare O₀ O₂ f₂ (𝟙 X))
        (BicatSquare.idSides O₂)).hom =
      (Iso.refl O₀).hom ▷ (𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ≫ O₀ ◁ (λ_ (𝟙 X ≫ 𝟙 X)).hom := by
  rw [Iso.inv_comp_eq]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ jU.hom ▷ (σ ≫ O₂) ⊗≫ Z.hom ▷ O₂ ⊗≫ (jK.inv ≫ jK.hom) ▷ O₂ ⊗≫ F.hom ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ jU.hom ▷ (σ ≫ O₂) ⊗≫ ((α_ U σ O₂).inv ≫ Z.hom ▷ O₂ ≫ F.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (f₁ ◁ E.hom ≫ jU.hom ▷ O₁) ⊗≫ A.hom ⊗≫ 𝟙 _ := by
      rw [← h, whisker_exchange]; bicategory
    _ = _ := by bicategory

end Abstract

namespace Forest

open Canon.SymmetricMonoidalBicategoryData

variable {M : Type u₁} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}

/-- The slide past the cup at the head, read behind the bracketings, is the naturality of the
braiding at the cup. -/
theorem isNatural_cupHeadSlide (i : unit ⟶ a) (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.paste (associatorNatSecond a i z)
          (BicatSquare.tensor (BicatSquare.id (𝟙 a))
            (BicatSquare.equivalenceSquare (leftUnitor z) (tensorHom i (𝟙 z))
              (𝟙 (tensorObj a z)))))
        (BicatSquare.paste (swapHeadSquare a a z)
          (Iso.symm (whiskerRightIso (tensorId a (tensorObj a z)) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm) :
            BicatSquare (tensorHom (𝟙 a) (𝟙 (tensorObj a z))) (𝟙 _) (swapHead a a z)
              (swapHead a a z))))
      (BicatSquare.comp
        (BicatSquare.paste (swapHeadSquare a unit z) (swapUnitSquare a z))
        (BicatSquare.paste (associatorNatFirst i a z)
          (BicatSquare.equivalenceSquare (leftUnitor (tensorObj a z))
            (tensorHom i (𝟙 (tensorObj a z))) (𝟙 (tensorObj a (tensorObj a z))))))
      (BicatSquare.tensor (braidingNat (𝟙 a) i) (BicatSquare.id (𝟙 z))).hom
      (tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor z).inv ◁ (ρ_ (tensorHom i (𝟙 z))).hom) ▷
          swapHead a a z ≫ (cupSlide i z).inv ≫
        𝟙 (tensorObj a z) ◁ (leftUnitor (tensorObj a z)).inv ◁ (ρ_ _).inv) := by
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste]
  refine (isNatural_swapElbowSquare i a z).paste ?_
  have h := BicatSquare.isNatural_insertion_slide
    (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor z))).unit
    (comp₃TensorLeft a (leftUnitor z).inv (tensorHom i (𝟙 z)) (𝟙 (tensorObj a z)))
    (coevPassSquare i a z)
    (whiskerRightIso (tensorId a (tensorObj a z)) (swapHead a a z) ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
    (leftUnitor (tensorObj a z)) (leftUnitorInvSwapHead a z)
    (tensor_id_equivalenceSquare a (leftUnitor z) (tensorHom i (𝟙 z)) (𝟙 (tensorObj a z)))
  have e : swapUnitSquare a z =
      ((λ_ _).symm ≪≫
        whiskerRightIso (WeakInverse.tensorLeft a (.ofEquivalence (leftUnitor z))).unit
          (swapHead a unit z ≫ (leftUnitor (tensorObj a z)).hom) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 a) (leftUnitor z).hom)
          (whiskerRightIso (leftUnitorInvSwapHead a z) (leftUnitor (tensorObj a z)).hom) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 a) (leftUnitor z).hom)
          (leftUnitor (tensorObj a z)).counit ≪⊗≫
        Iso.refl (tensorHom (𝟙 a) (leftUnitor z).hom ≫ 𝟙 (tensorObj a z))) := by
    ext
    dsimp [swapUnitSquare, swapHeadLeftUnitor, whiskerLeftIso, whiskerRightIso,
      bicategoricalIsoComp, BicategoricalCoherence.iso]
    bicategory
  rw [e]
  convert h using 1
  · rfl
  have hC : coevPassSquare i a z = (swapElbowSquare i a z).symm := by
    ext
    simp [coevPassSquare, swapElbowSquare]
  have k := comp₃TensorLeft_unit a (leftUnitor z).inv (tensorHom i (𝟙 z))
  rw [hC]
  simp only [cupSlide]
  generalize comp₃TensorLeft a (leftUnitor z).inv (tensorHom i (𝟙 z)) (𝟙 (tensorObj a z)) = γ,
    compTensorLeft a (leftUnitor z).inv (tensorHom i (𝟙 z)) = cT,
    swapElbowSquare i a z = T, leftUnitorInvSwapHead a z = μ, tensorId a (tensorObj a z) = I at k ⊢
  have k' : γ.inv ≫ tensorHom (𝟙 a) (leftUnitor z).inv ◁
      (tensorHom (𝟙 a) (tensorHom i (𝟙 z)) ◁ I.hom ≫ (ρ_ _).hom) =
      tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor z).inv ◁ (ρ_ (tensorHom i (𝟙 z))).hom) ≫ cT.inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi (tensorHom (𝟙 a) (leftUnitor z).inv ◁
      ((ρ_ _).inv ≫ tensorHom (𝟙 a) (tensorHom i (𝟙 z)) ◁ I.inv)), reassoc_of% k,
      ← Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
    have hT : tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor z).inv ◁ (ρ_ (tensorHom i (𝟙 z))).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor z).inv ◁ (ρ_ (tensorHom i (𝟙 z))).hom) = 𝟙 _ := by
      rw [← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp, whiskerLeft_inv_hom,
        Canon.HomFunctor.tensorHom₂_id]
    rw [reassoc_of% hT]
    simp
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor z).inv ◁ (ρ_ (tensorHom i (𝟙 z))).hom) ≫
          cT.inv) ▷ swapHead a a z ⊗≫ tensorHom (𝟙 a) (leftUnitor z).inv ◁ T.inv ⊗≫
          μ.hom ▷ tensorHom i (𝟙 (tensorObj a z)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← k']; bicategory

end Forest

open Canon.SymmetricMonoidalBicategoryData (nest Layers tensorHom tensorHom₂ tensorIso tensorObj
  tensorIso_refl swapHead leftUnitor associatorNatFirst associatorNatSecond compTensorRight
  readingAfterIso readingBesideIso associatorReadingIso swapHeadSquare tensorId)
open Canon.SymmetricMonoidalComputad (Word LayerReading PathReading braidReading)

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A letter slides past the cup at the head. -/
def cupPassageHead (L : List PUnit.{u + 1}) :
    pathValue D (.cons (.cons letter (.of (.cup L))) (.cons (.swap letter letter L) (.nil _))) ≅
      pathValue D (.cons (.of (.cup (letter :: L))) (.nil _)) :=
  whiskerRightIso (tensorIso (Iso.refl (𝟙 D.obj)) (cupLayerIso D L)) _ ≪≫
    whiskerLeftIso _ (ρ_ _) ≪≫
      ((Forest.cupSlide D.unit (nest (letterValue D) L)).symm ≪≫ λ_ _) ≪≫
        (cupLayerIso D (letter :: L)).symm ≪≫ (ρ_ _).symm

/-- The square of a cup is the inserted inverse of the left unitor, with the identity after it. -/
theorem cupSquare_eq (L : List PUnit.{u + 1}) :
    (cupReading D).square L = BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (BicatSquare.equivalenceSquare (leftUnitor (nest (letterValue D) L))
        (tensorHom D.unit (𝟙 (nest (letterValue D) L)))
        (Word.reading (letterValue D) circle L)) := by
  ext
  simp only [cupReading, headSquare, BicatSquare.equivalenceSquare]
  dsimp [Word.readingInverse, Canon.WeakInverse.ofEquivalence, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A cup behind a letter, read by its inserted inverse with the letter in front. -/
theorem isCompatible_id_tensor_cup (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible (((PathReading.id circle).tensor (cupReading D)).square L)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatSecond D.obj D.unit (nest (letterValue D) L))
          (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
            (BicatSquare.equivalenceSquare (leftUnitor (nest (letterValue D) L))
              (tensorHom D.unit (𝟙 (nest (letterValue D) L)))
              (Word.reading (letterValue D) circle L)))))
      (readingAfterIso D.obj _ (nest (letterValue D) L)
        (leftUnitor (nest (letterValue D) L)).hom)
      (readingAfterIso D.obj D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) circle L)) := by
  have hS := BicatSquare.isCompatible_refl ((cupReading D).square L)
  nth_rw 2 [cupSquare_eq D L] at hS
  have h1 := ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 D.obj))).tensor hS).changeSides
    (Iso.refl _)
    (Layers.evalLift (letterValue D) (fun f => layerValue D f) letter
      ((cupReading D).path L)).symm
  erw [BicatSquare.tensor_id_changeSides, tensorIso_refl] at h1
  erw [BicatSquare.changeSides_changeSides, Iso.refl_trans,
    Canon.SymmetricMonoidalBicategoryData.tensorIso_rightUnitor_trans_compTensorLeft] at h1
  have h := (PathReading.isCompatible_id_tensor (cupReading D) (letter : PUnit.{u + 1}) L).trans
    (h1.pasteLeft (associatorNatSecond D.obj D.unit (nest (letterValue D) L)))
  rw [← BicatSquare.changeSides_refl
      (associatorNatSecond D.obj D.unit (nest (letterValue D) L))] at h
  erw [BicatSquare.paste_changeSides] at h
  refine (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q) ?_ ?_).mp h
  · ext
    simp [readingAfterIso, whiskerLeftIso, tensorIso_refl]
    exact Category.comp_id _
  · ext
    simp [readingAfterIso, whiskerLeftIso, tensorIso_refl]

/-- A cup in front of a letter, read by its inserted inverse. -/
theorem isCompatible_cup_tensor_id (L : List PUnit.{u + 1}) :
    BicatSquare.IsCompatible (((cupReading D).tensor (PathReading.id circle)).square L)
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (BicatSquare.paste (associatorNatFirst D.unit D.obj (nest (letterValue D) L))
          (BicatSquare.equivalenceSquare (leftUnitor (nest (letterValue D) (letter :: L)))
            (tensorHom D.unit (𝟙 (nest (letterValue D) (letter :: L))))
            (Word.reading (letterValue D) circle (letter :: L)))))
      (readingBesideIso _ D.obj (nest (letterValue D) L)
        (leftUnitor (nest (letterValue D) (letter :: L))).hom)
      (readingBesideIso D.obj D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) circle (letter :: L))) := by
  have h := PathReading.isCompatible_tensor_id (cupReading D) (letter : PUnit.{u + 1}) L
  have ht := LayerReading.isNatural_tensorPathSquare_nil ((cupReading D).square (letter :: L))
  change BicatSquare.IsNatural _ _ (𝟙 _) (𝟙 _) at ht
  nth_rw 2 [cupSquare_eq D (letter :: L)] at h
  rw [← ht.eq_of_id] at h
  have e : ∀ (E : BicatSquare (leftUnitor (nest (letterValue D) (letter :: L))).hom
      (Word.reading (letterValue D) circle (letter :: L))
      (tensorHom D.unit (𝟙 (nest (letterValue D) (letter :: L))))
      ((leftUnitor (nest (letterValue D) (letter :: L))).inv ≫
        tensorHom D.unit (𝟙 (nest (letterValue D) (letter :: L))) ≫
          Word.reading (letterValue D) circle (letter :: L))),
      BicatSquare.paste (associatorNatFirst D.unit D.obj (nest (letterValue D) L))
          (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm E) =
        BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
          (BicatSquare.paste (associatorNatFirst D.unit D.obj (nest (letterValue D) L)) E) :=
    fun E => by
      rw [← BicatSquare.paste_changeSides (q := Iso.refl _), BicatSquare.changeSides_refl]
  erw [e] at h
  exact h

/-- The slide past the cup matches the naturality of the braiding at the cup. -/
theorem isNatural_cupPassageHead (L : List PUnit.{u + 1}) :
    BicatSquare.IsNatural
      ((((PathReading.id circle).tensor (cupReading D)).comp (braidReading circle circle)).square L)
      (((braidReading circle .unit).comp
        ((cupReading D).tensor (PathReading.id circle))).square L)
      (tensorHom₂
        (Canon.SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.unit).hom
        (𝟙 (𝟙 (nest (letterValue D) L))))
      (cupPassageHead D L).hom := by
  have hSw := ((BicatSquare.isCompatible_changeEnds
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).symm
      (associatorReadingIso D.obj D.obj (nest (letterValue D) L)).symm
      (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
        (swapHeadSquare D.obj D.obj (nest (letterValue D) L)))).symm).trans
    ((isCompatible_paste_removed (swapHeadSquare D.obj D.obj (nest (letterValue D) L))
      (tensorId D.obj (tensorObj D.obj (nest (letterValue D) L)))).changeSides (Iso.refl _)
        (ρ_ _).symm)
  have hSw' := (congrArg₂ (fun p q => BicatSquare.IsCompatible _ _ p q)
    (show _ = readingAfterIso D.obj D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) circle L) from by
      ext; simp [readingAfterIso, associatorReadingIso, whiskerLeftIso])
    (show _ = readingBesideIso D.obj D.obj (nest (letterValue D) L)
        (Word.reading (letterValue D) circle (letter :: L)) from by
      ext
      dsimp [readingBesideIso, associatorReadingIso, whiskerLeftIso, whiskerRightIso,
        Word.reading, Word.flatten, Word.eval]
      bicategory)).mp hSw
  have hA := ((isCompatible_id_tensor_cup D L).comp hSw').changeSides (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.cons letter (.of (.cup L))) (.nil _))
      (.cons (.swap letter letter L) (.nil _))).symm
  have hB := ((PathReading.isCompatible_braidReading_unit (G := RibbonLayer)
      (layerHom := fun f => layerValue D f) (letter : PUnit.{u + 1}) L).comp
    (isCompatible_cup_tensor_id D L)).changeSides (compTensorRight _ _ _)
    (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.nil _)
      (.cons (.of (.cup (letter :: L))) (.nil _))).symm
  refine BicatSquare.IsNatural.congr hA.symm hB.symm ?_
  have k := BicatSquare.IsNatural.comp_changeSides_left
    (Forest.isNatural_cupHeadSlide D.unit (nest (letterValue D) L))
    (e₁ := (ρ_ _).symm) (e₂ := (ρ_ _).symm) (e₁' := Iso.refl _) (e₂' := (ρ_ _).symm)
    (C := compTensorRight _ _ (nest (letterValue D) L))
    (C' := compTensorRight _ _ (nest (letterValue D) L))
    (E := (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
      (.cons (.cons letter (.of (.cup L))) (.nil _))
      (.cons (.swap letter letter L) (.nil _))).symm)
    (E' := (Layers.evalAppend (letterValue D) (fun f => layerValue D f) (.nil _)
      (.cons (.of (.cup (letter :: L))) (.nil _))).symm)
    (p' := tensorHom₂
      (Canon.SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.unit).hom
      (𝟙 (𝟙 (nest (letterValue D) L))))
    (q' := (cupPassageHead D L).hom) ?_ ?_
  · erw [BicatSquare.changeSides_refl] at k
    exact k
  · change (_ ≫ tensorHom₂ _ _) = (_ ≫ _ ≫ _) ≫ _
    simp [compTensorRight, tensorHom₂, ← PrelaxFunctor.map₂_comp, unitors_equal]
  · simp only [cupPassageHead, cupLayerIso]
    dsimp [Layers.evalAppend, Layers.eval, Canon.SymmetricMonoidalBicategoryData.Layer.eval,
      whiskerLeftIso, whiskerRightIso]
    generalize Forest.cupSlide D.unit (nest (letterValue D) L) = S
    bicategory

/-- On open forests the slide past the cup is an agreement of effects. -/
theorem isInvertible_cupPassageHead
    (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
    (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
    (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit)
    (L : List PUnit.{u + 1}) :
    IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (cupPassageHead D L) := by
  refine isInvertible_of_openConjugate _ fun q c => ?_
  obtain ⟨x, y, cs⟩ := c
  have h := Forest.exchangeCell_unitCell (Forest.respects_absorb_pass hb ht hj x y) cs
  dsimp only [openConjugate, pathOpenCell, pathScan, scanAct, scanActCell, scanRibbon,
    scanRibbonCell, Effect.carries]
  erw [liftCellMap_whiskerRight, liftCellMap_keep]
  have hφ : EffectsAgree D ((Effects.nil.snoc .keep).snoc .keep)
      ((Effects.nil (q := q)).snoc .keep) (λ_ (𝟙 _ ≫ 𝟙 (Forest.slots D.obj q))) :=
    { carries := fun c => Sigma.ext rfl (heq_of_eq (Forest.respects_leftUnitor
        ((Forest.Carries.id (Forest.act D.mul q c)).comp
          (Forest.Carries.id (Forest.act D.mul q c)))).changeSides_eq)
      drop := fun ps => Sigma.ext rfl (heq_of_eq (Iso.ext (by
        simp [Effects.dropIso, Effects.hom, Effects.pairs, Effect.dropIso, Effect.hom,
          Effect.pairs]))) }
  exact (congrArg (IsOpenStep D) (openConjugate_passage _ _ _ _ _ _ h)).mpr
    (IsOpenStep.mk (w := Iso.refl _) hφ (.refl _))

/-- The passage of the cup is tracked. -/
theorem hasPassage_cup
    (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
    (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
    (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit) :
    HasPassage D
      (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
      (cupReading D) :=
  fun L => ⟨cupPassageHead D L, isInvertible_cupPassageHead D hb ht hj L,
    isNatural_cupPassageHead D L⟩

end BordismPresentation.Push
