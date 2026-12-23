/-
Pants behind a letter, read at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairBehind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural

/-!
# Pants behind a letter

Pants at the head carried past a further letter are the pants put in behind that letter, slid past
it, and the exchanges of the letter with the two merged colours, when the merge respects them.

## Main results

* `Push.Forest.mapStep_pantsCarries`: the carrying of the pants past a letter.
* `Push.Forest.exchangePair_mergeCell`: pants past the letter, read at the head.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a W X : M}

/-- The carrying of the pants past a further letter slides to the front. -/
theorem mapStep_pantsCarries (m : tensorObj a a ⟶ a) (O : W ⟶ X) (p : tensorObj a X ⟶ X) :
    mapStep (pantsCarries m p) (pantsHeadNat m O) =
      whiskerRightIso (shiftTwiceCell O p).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (pantsHeadNat m (tensorHom (𝟙 a) O ≫ p)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (pantsSlide m W) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (shiftCell O p) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeft a _ _) _ := by
  have hs := pantsSlide_natural m (a := a) O
  have hG := shiftTwiceCell_eq O p
  have hN := tensor_id_hom (a := a) (pantsHeadNat m O)
  rw [pantsHeadNat_comp]
  simp only [mapStep, pantsCarries, shiftCell, compTensorLeftTwice, swapPairNat,
    BicatSquare.IsCompatible] at hs ⊢
  generalize shiftTwiceCell O p = G at hG ⊢
  generalize shiftTwice p = S at hG ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsHeadNat m O) = TN at hs hN ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) O) = T at hs hG ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) O = SO at hs ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) O) = N₁ at hs hG ⊢
  generalize pantsSlide m W = sW, pantsSlide m X = sX at hs ⊢
  generalize pantsHeadNat m (tensorHom (𝟙 a) O) = Nc at hs ⊢
  generalize pantsHeadNat m p = Np
  generalize pantsHeadNat m O = NO at hN ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (pantsHead m X) = C₁,
    compTensorLeft a (pantsHead m W) (tensorHom (𝟙 a) O) = C₂,
    compTensorLeft a (tensorHom (𝟙 a) O) p = A,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (tensorHom (𝟙 a) p) = C₃ at hN hG ⊢
  ext
  simp only [BicatSquare.changeEnds, BicatSquare.changeSides, BicatSquare.comp, BicatSquare.paste,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeft_id,
    Category.comp_id, Category.assoc] at hs ⊢
  rw [← cancel_epi (G.hom ▷ pantsHead m X), hom_inv_whiskerRight_assoc]
  change _ ≫ _ ≫ _ ≫ _ ≫ (C₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) NO.hom) ▷ _ = _
  have hN' : C₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) NO.hom = TN.hom ≫ C₂.hom := by
    rw [hN]; simp
  rw [hN', hG]
  let O₃ := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
  let p₁ := tensorHom (𝟙 a) p
  let p₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) p)
  let s₁ := swapHead a a (tensorObj a W)
  let s₂ := tensorHom (𝟙 a) (swapHead a a W)
  have hs' : O₃ ◁ sX.hom ⊗≫ TN.hom ▷ swapHead a a X ⊗≫
        𝟙 (tensorHom (𝟙 a) (pantsHead m W) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫
          swapHead a a X) =
      𝟙 _ ⊗≫ N₁.hom ▷ (tensorHom (𝟙 a) (swapHead a a X) ≫ pantsHead m (tensorObj a X)) ⊗≫
        s₁ ◁ T.hom ▷ pantsHead m (tensorObj a X) ⊗≫ (s₁ ≫ s₂) ◁ Nc.hom ⊗≫
        sW.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ⊗≫
        tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ⊗≫
        𝟙 (tensorHom (𝟙 a) (pantsHead m W) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫
          swapHead a a X) := by
    calc
      _ = 𝟙 _ ⊗≫ O₃ ◁ sX.hom ⊗≫ TN.hom ▷ swapHead a a X ⊗≫
            tensorHom (𝟙 a) (pantsHead m W) ◁ (SO.hom ≫ SO.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; dsimp [O₃]; bicategory
      _ = 𝟙 _ ⊗≫ (O₃ ◁ sX.hom ≫ (α_ _ _ _).inv ≫ TN.hom ▷ swapHead a a X ≫ (α_ _ _ _).hom ≫
            tensorHom (𝟙 a) (pantsHead m W) ◁ SO.hom ≫ (α_ _ _ _).inv) ⊗≫
            tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ⊗≫ 𝟙 _ := by dsimp [O₃]; bicategory
      _ = _ := by rw [hs]; dsimp [O₃, s₁, s₂]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ▷ pantsHead m X ⊗≫
          s₁ ◁ T.inv ▷ (p₂ ≫ pantsHead m X) ⊗≫
          N₁.inv ▷ (tensorHom (𝟙 a) (swapHead a a X) ≫ p₂ ≫ pantsHead m X) ⊗≫
          O₃ ◁ (S.hom ≫ S.inv) ▷ pantsHead m X ⊗≫
          (O₃ ≫ swapPair a a a X) ◁ Np.hom ⊗≫
          (O₃ ◁ sX.hom ⊗≫ TN.hom ▷ swapHead a a X ⊗≫
            𝟙 (tensorHom (𝟙 a) (pantsHead m W) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫
              swapHead a a X)) ▷ p₁ ⊗≫
          C₂.hom ▷ shift p ⊗≫ 𝟙 _ := by
      dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ▷ pantsHead m X ⊗≫
          ((𝟙 ((s₁ ≫ s₂) ≫ O₃) ⊗≫ s₁ ◁ T.inv ⊗≫ N₁.inv ▷ tensorHom (𝟙 a) (swapHead a a X) ⊗≫
              𝟙 (O₃ ≫ swapPair a a a X)) ▷ (p₂ ≫ pantsHead m X) ≫
            (O₃ ≫ swapPair a a a X) ◁ Np.hom) ⊗≫
          N₁.hom ▷ (tensorHom (𝟙 a) (swapHead a a X) ≫ pantsHead m (tensorObj a X) ≫ p₁) ⊗≫
          s₁ ◁ T.hom ▷ (pantsHead m (tensorObj a X) ≫ p₁) ⊗≫ (s₁ ≫ s₂) ◁ Nc.hom ▷ p₁ ⊗≫
          sW.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ▷ p₁ ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ▷ p₁ ⊗≫
          C₂.hom ▷ shift p ⊗≫ 𝟙 _ := by
      rw [hs', Iso.hom_inv_id]; dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ▷ pantsHead m X ⊗≫
          ((s₁ ≫ s₂) ≫ O₃) ◁ Np.hom ⊗≫
          s₁ ◁ T.inv ▷ (pantsHead m (tensorObj a X) ≫ p₁) ⊗≫
          (N₁.inv ≫ N₁.hom) ▷ (tensorHom (𝟙 a) (swapHead a a X) ≫
            pantsHead m (tensorObj a X) ≫ p₁) ⊗≫
          s₁ ◁ T.hom ▷ (pantsHead m (tensorObj a X) ≫ p₁) ⊗≫ (s₁ ≫ s₂) ◁ Nc.hom ▷ p₁ ⊗≫
          sW.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ▷ p₁ ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ▷ p₁ ⊗≫
          C₂.hom ▷ shift p ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ▷ pantsHead m X ⊗≫
          ((s₁ ≫ s₂) ≫ O₃) ◁ Np.hom ⊗≫
          s₁ ◁ (T.inv ≫ T.hom) ▷ (pantsHead m (tensorObj a X) ≫ p₁) ⊗≫
          (s₁ ≫ s₂) ◁ Nc.hom ▷ p₁ ⊗≫
          sW.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ▷ p₁ ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ▷ p₁ ⊗≫
          C₂.hom ▷ shift p ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id N₁]; dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ▷ pantsHead m X ⊗≫
          ((s₁ ≫ s₂) ≫ O₃) ◁ Np.hom ⊗≫ (s₁ ≫ s₂) ◁ Nc.hom ▷ p₁ ⊗≫
          sW.hom ▷ (tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ p₁) ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ swapHead a a W ◁ (A.hom ≫ A.inv) ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ▷ p₁ ⊗≫
          C₂.hom ▷ shift p ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.hom_inv_id]; dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ▷ pantsHead m X ⊗≫
          ((s₁ ≫ s₂) ≫ O₃) ◁ Np.hom ⊗≫ (s₁ ≫ s₂) ◁ Nc.hom ▷ p₁ ⊗≫
          (sW.hom ▷ (tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ p₁) ≫
            (tensorHom (𝟙 a) (pantsHead m W) ≫ swapHead a a W) ◁ A.hom) ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ swapHead a a W ◁ A.inv ⊗≫
          tensorHom (𝟙 a) (pantsHead m W) ◁ SO.inv ▷ p₁ ⊗≫
          C₂.hom ▷ shift p ⊗≫ 𝟙 _ := by
      dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; dsimp [O₃, p₁, p₂, s₁, s₂, swapPair]; bicategory

/-- A carried cell past a letter followed by a further cell. -/
theorem mapStep_trans {Y : M} {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y}
    {O : W ⟶ X} {O₁ O₂ : W ⟶ Y} (e : Carries p p' F) (z : O ≫ F ≅ O₁) (w : O₁ ≅ O₂) :
    mapStep e (z ≪≫ w) = mapStep e z ≪≫ whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) w) p' := by
  simp only [mapStep]
  rw [show tensorIso (Iso.refl (𝟙 a)) (z ≪≫ w) =
    tensorIso (Iso.refl (𝟙 a)) z ≪≫ tensorIso (Iso.refl (𝟙 a)) w by
      rw [tensorIso_trans_tensorIso, Iso.refl_trans]]
  ext
  simp

/-- **Pants at the head past a further letter** are the pants behind it, slid past it, and its
exchanges with the two merged colours. -/
theorem exchangePair_mergeCell {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
    (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m) {q : ℕ}
    {L : List PUnit.{o + 1}} {x c : Fin q}
    {e : Carries (shift (act m q x)) (act m q x) (act m q c)}
    (he : Respects (merge m α q c) (e.shift.comp e) ((pantsCarries m (act m q x)).comp e))
    (cs : NestColouring q L) :
    whiskerLeftIso (swapPair a a a (nest (letterObj a) L))
        (mergeCell (i := i) α c (L := PUnit.unit :: L) (x, cs)) ≪≫ exchangePair e e cs =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (pantsSlide m (nest (letterObj a) L))
          (openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, x, cs)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (exchangeCell e cs) ≪≫
          liftCell (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: L)
            (cs := ((c, cs) : NestColouring q (PUnit.unit :: L))) x (mergeCell α c cs) := by
  let O := openForest m i q cs
  let N := nest (letterObj a) L
  let zA : (pantsHead m N ≫ tensorHom (𝟙 a) O) ≫ act m q c ≅
      pantsHead m N ≫ tensorHom (𝟙 a) O ≫ act m q c :=
    α_ _ _ _ ≪≫ whiskerLeftIso (pantsHead m N) (Iso.refl _)
  let zB : tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ tensorHom (𝟙 a) (act m q c) ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ act m q c) :=
    compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl (𝟙 a)) (Iso.refl _)
  have hM : ((α_ _ _ _).symm ≪≫ whiskerRightIso (pantsHeadNat m O) (act m q c) ≪≫ zA) ≪≫
        mergeCell α c cs =
      whiskerLeftIso (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (Iso.symm (merge m α q c)) ≪≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso zB (act m q c) ≪≫ Iso.refl _) := by
    simp only [mergeCell, zA, zB, O, N, tensorIso_refl]
    generalize compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q c) = C
    generalize pantsHeadNat m (openForest m i q cs) = NO
    ext
    simp
  have k := mapStep_congr (Respects.symm he)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso zB (act m q c) ≪≫ Iso.refl _)
  rw [← hM, mapStep_trans, mapStep_comp, mapStep_comp, mapStep_pantsCarries] at k
  simp only [zA, zB] at k
  rw [mapStep_whiskerLeft, mapStep_shift] at k
  have hA := compTensorLeft_assoc a (swapHead a a N)
    (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ act m q x)) (act m q c)
  have hB := HomFunctor.compTensorLeft_natural_left a (shiftCell O (act m q x)).hom (act m q c)
  simp only [exchangePair, liftCell, exchangeCell_eq, mergeCell, shiftTwiceCell, O, N]
    at k hA hB ⊢
  generalize shiftCell (openForest m i q cs) (act m q x) = S₀ at k hB ⊢
  generalize shiftCell (tensorHom (𝟙 a) (openForest m i q cs)) (shift (act m q x)) = S₁ at k ⊢
  generalize shiftCell (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q c) (act m q x) = S₂
    at k ⊢
  generalize mapStep e (Iso.refl (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q c)) = Md at k ⊢
  generalize mapStep e (Iso.refl
    (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q c) ≫ act m q c)) = Mc at k ⊢
  generalize compTensorLeft a (swapHead a a (nest (letterObj a) L))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x)) = C₀,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs)) ≫
      shift (act m q x)) (act m q c) = Cy,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x))
      (act m q c) = Cd,
    compTensorLeft a (swapHead a a (nest (letterObj a) L) ≫
      tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x)) (act m q c) = Cz,
    compTensorLeft a (swapHead a a (nest (letterObj a) L))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x) ≫ act m q c) = Ce
    at k hA hB ⊢
  generalize tensorIso (Iso.refl (𝟙 a)) ((α_ (pantsHead m (nest (letterObj a) L))
    (tensorHom (𝟙 a) (openForest m i q cs)) (act m q c)).symm ≪≫ _) = TM₁ at k ⊢
  generalize compTensorLeft a (pantsHead m (nest (letterObj a) L))
    (tensorHom (𝟙 a) (openForest m i q cs)) = C₂ at k
  generalize compTensorLeft a (pantsHead m (nest (letterObj a) L))
    (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q c) = C' at k ⊢
  generalize pantsHeadNat m (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x) = NO at k ⊢
  generalize pantsSlide m (nest (letterObj a) L) = sl at k ⊢
  generalize Iso.symm (merge m α q c) = φ at k ⊢
  have hA' : Ce.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv =
      tensorHom (𝟙 a) (swapHead a a (nest (letterObj a) L)) ◁ Cd.inv ≫ (α_ _ _ _).inv ≫
        C₀.hom ▷ tensorHom (𝟙 a) (act m q c) ≫ Cz.hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))).1 ?_
    change (Ce.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
      (_ ◁ Cd.inv ≫ _ ≫ _ ≫ Cz.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
    simp only [Category.assoc]
    rw [hA, ← tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have hK : Ce ≪≫ tensorIso (Iso.refl (𝟙 a))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso S₀ (act m q c) ≪≫ Md) =
      whiskerLeftIso _ Cd.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (C₀ ≪≫ tensorIso (Iso.refl (𝟙 a)) S₀) _ ≪≫ Cy ≪≫
          tensorIso (Iso.refl (𝟙 a)) Md := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, Category.assoc]
    change _ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ S₀.hom ▷ act m q c ≫ Md.hom) =
      _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) S₀.hom ▷ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) Md.hom
    rw [tensorId_comp₂, tensorId_comp₂, reassoc_of% hA', ← reassoc_of% hB]
  rw [hK]
  generalize tensorIso (Iso.refl (𝟙 a)) S₀ = T₀ at k ⊢
  generalize tensorIso (Iso.refl (𝟙 a)) Md = TMd at k ⊢
  have k' := congrArg Iso.hom k
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] at k' ⊢
  let p := act m q x
  let A := act m q c
  let O := openForest m i q cs
  let s₁ := swapHead a a (tensorObj a (nest (letterObj a) L))
  let spW := swapPair a a a (nest (letterObj a) L)
  let P := pantsHead m (slots a q)
  let tP := tensorHom (𝟙 a) (pantsHead m (nest (letterObj a) L))
  let Y := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ≫ shift (shift p)
  let Q := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p))
  let G : spW ≫ Q ⟶ Y := 𝟙 _ ⊗≫ s₁ ◁ (C₀.hom ≫ T₀.hom) ⊗≫ S₁.hom
  let G' : Y ⟶ spW ≫ Q := S₁.inv ⊗≫ s₁ ◁ (T₀.inv ≫ C₀.inv) ⊗≫ 𝟙 _
  have hG : G ≫ G' = 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ s₁ ◁ (C₀.hom ≫ T₀.hom) ⊗≫ (S₁.hom ≫ S₁.inv) ⊗≫
            s₁ ◁ (T₀.inv ≫ C₀.inv) ⊗≫ 𝟙 _ := by
        dsimp [G, G', spW, Y, Q, s₁, p, O, swapPair]; bicategory
      _ = 𝟙 _ ⊗≫ s₁ ◁ (C₀.hom ≫ T₀.hom ≫ T₀.inv ≫ C₀.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; dsimp [spW, Y, Q, s₁, p, O, swapPair]; bicategory
      _ = _ := by
        rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id]
        dsimp [spW, Y, Q, s₁, p, O, swapPair]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ spW ◁ NO.inv ▷ A ⊗≫ (spW ≫ Q) ◁ φ.hom ⊗≫
          spW ◁ (Cd.hom ≫ Cd.inv) ▷ A ⊗≫
          s₁ ◁ (C₀.hom ≫ T₀.hom) ▷ (tensorHom (𝟙 a) A ≫ A) ⊗≫
          s₁ ◁ (Cy.hom ≫ TMd.hom) ▷ A ⊗≫ S₂.hom ▷ A ⊗≫ Mc.hom := by
      dsimp [spW, Q, s₁, p, A, O, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ spW ◁ NO.inv ▷ A ⊗≫ (spW ≫ Q) ◁ φ.hom ⊗≫
          s₁ ◁ (C₀.hom ≫ T₀.hom) ▷ (tensorHom (𝟙 a) A ≫ A) ⊗≫
          (S₁.hom ≫ S₁.inv) ▷ (tensorHom (𝟙 a) A ≫ A) ⊗≫
          s₁ ◁ (Cy.hom ≫ TMd.hom) ▷ A ⊗≫ S₂.hom ▷ A ⊗≫ Mc.hom := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; dsimp [spW, Q, s₁, p, A, O, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ spW ◁ NO.inv ▷ A ⊗≫
          ((spW ≫ Q) ◁ φ.hom ≫ G ▷ (tensorHom (𝟙 a) A ≫ A)) ⊗≫
          S₁.inv ▷ (tensorHom (𝟙 a) A ≫ A) ⊗≫
          s₁ ◁ (Cy.hom ≫ TMd.hom) ▷ A ⊗≫ S₂.hom ▷ A ⊗≫ Mc.hom := by
      dsimp [G, spW, Y, Q, s₁, p, A, O, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ spW ◁ NO.inv ▷ A ⊗≫ G ▷ (P ≫ A) ⊗≫
          (Y ◁ φ.hom ≫ (α_ _ _ _).inv ≫
            (S₁.inv ▷ tensorHom (𝟙 a) A ≫ (α_ _ _ _).hom ≫ s₁ ◁ (Cy.hom ≫ TMd.hom) ≫
              S₂.hom) ▷ A ≫ Mc.hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [spW, Y, Q, s₁, p, A, O, P, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ spW ◁ NO.inv ▷ A ⊗≫ (G ≫ G') ▷ (P ≫ A) ⊗≫ spW ◁ NO.hom ▷ A ⊗≫
          sl.hom ▷ (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p) ≫ A) ⊗≫
          tP ◁ S₀.hom ▷ A ⊗≫ (C₂.hom ≫ C₂.inv) ▷ shift p ▷ A ⊗≫ tP ◁ Md.hom ⊗≫
          C'.hom ▷ p ⊗≫ TM₁.hom ▷ p ⊗≫ 𝟙 _ := by
      refine (congrArg (fun z => 𝟙 _ ⊗≫ spW ◁ NO.inv ▷ A ⊗≫ G ▷ (P ≫ A) ⊗≫ z ⊗≫ 𝟙 _)
        k'.symm).trans ?_
      dsimp [G', spW, Y, Q, s₁, p, A, O, P, tP, swapPair]; bicategory
    _ = 𝟙 _ ⊗≫ spW ◁ (NO.inv ≫ NO.hom) ▷ A ⊗≫
          sl.hom ▷ (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p) ≫ A) ⊗≫
          tP ◁ S₀.hom ▷ A ⊗≫ tP ◁ Md.hom ⊗≫ C'.hom ▷ p ⊗≫ TM₁.hom ▷ p ⊗≫ 𝟙 _ := by
      rw [hG, Iso.hom_inv_id]; dsimp [spW, Q, p, A, O, P, tP, swapPair]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; dsimp [spW, Q, p, A, O, tP, swapPair]; bicategory

end BordismPresentation.Push.Forest
