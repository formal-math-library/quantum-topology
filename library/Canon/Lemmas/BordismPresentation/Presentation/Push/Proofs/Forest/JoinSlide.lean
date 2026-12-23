/-
A join slides past two transpositions, respecting every colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality

/-!
# A join slides past two transpositions

When the transposition of the two newest colours is natural, the exchange which moves the pants to
the second place respects every colour: joining the second and third colours and then exchanging
is exchanging twice and then joining the first two behind.

## Main results

* `Push.Forest.pantsCarries_flip`: the pants carrying a shifted action, flipped.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

section Abstract

variable {B : Type u} [Bicategory.{w, v} B]

/-- A pasting of two squares, flipped along a cancellation. -/
theorem flip_paste {A B₁ B₂ : B} {σ s₂ : A ⟶ A} {pp t f v : A ⟶ B₁} {σ' : B₁ ⟶ B₁}
    {ph q : B₁ ⟶ B₂} (I : σ ≫ σ ≅ 𝟙 A) (C : s₂ ≫ pp ≅ t) (S : (σ ≫ s₂) ≫ v ≅ f ≫ σ')
    (N : pp ≫ ph ≅ v ≫ q) :
    ((λ_ (t ≫ ph)).symm ≪≫ whiskerRightIso I.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso σ ((α_ _ _ _).symm ≪≫
          Iso.symm (BicatSquare.changeEnds (α_ σ s₂ pp ≪≫ whiskerLeftIso σ C) (Iso.refl _)
            (BicatSquare.paste (Iso.symm S : BicatSquare (σ ≫ s₂) σ' f v)
              (Iso.symm N : BicatSquare pp q v ph)) :
            f ≫ σ' ≫ q ≅ (σ ≫ t) ≫ ph)) ≪≫ (α_ _ _ _).symm :
        t ≫ ph ≅ (σ ≫ f) ≫ σ' ≫ q).hom =
      (BicatSquare.changeSides C (Iso.refl _)
        (BicatSquare.comp
          ((λ_ _).symm ≪≫ whiskerRightIso I.symm _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso σ ((α_ _ _ _).symm ≪≫ S) ≪≫ (α_ _ _ _).symm :
              BicatSquare (σ ≫ f) v s₂ σ')
          (N : BicatSquare v ph pp q))).hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ (I.inv ▷ (t ≫ ph) ≫ (σ ≫ σ) ◁ C.inv ▷ ph) ⊗≫
          (σ ≫ σ ≫ s₂) ◁ N.hom ⊗≫ σ ◁ S.hom ▷ q ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ ph ⊗≫ (I.inv ▷ (s₂ ≫ pp ≫ ph) ≫ (σ ≫ σ) ◁ s₂ ◁ N.hom) ⊗≫
          σ ◁ S.hom ▷ q ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ C.inv ▷ ph ⊗≫ (𝟙 A ◁ s₂ ◁ N.hom ≫ I.inv ▷ (s₂ ≫ v ≫ q)) ⊗≫
          σ ◁ S.hom ▷ q ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

end Abstract

variable {X : M}

variable (m : tensorObj a a ⟶ a)

/-- The pants carrying a shifted action, flipped: the exchange back, then the pants carried
along the action. -/
theorem pantsCarries_flip (p : tensorObj a X ⟶ X) :
    (pantsCarries m p).flip = (pantsSwapBack m X).comp (pantsHeadNat m p) := by
  ext
  exact flip_paste (swapHeadInvolution a a (tensorObj a X))
    (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p)) (pantsSlide m X) (pantsHeadNat m p)

/-- An older colour passes the newest by the slide of the pants. -/
theorem passDistinct_succ_zero {q : ℕ} (c : Fin q) (h : c.succ ≠ (0 : Fin (q + 1))) :
    passDistinct m (q + 1) c.succ 0 h = pantsCarries m (act m q c) := by
  rw [passDistinct, dif_pos (Fin.succ_pos c)]
  exact passOlder_succ_zero m q c _

/-- An older colour passes the second newest by the slide of the pants behind the newest. -/
theorem passDistinct_succ_succ_zero {q : ℕ} (c : Fin q) (h : c.succ ≠ (0 : Fin (q + 1))) :
    passDistinct m (q + 2) c.succ.succ (Fin.succ 0) (fun e => h (Fin.succ_inj.1 e)) =
      (swapCarries (act m (q + 1) c.succ)).comp (pantsCarries m (act m q c)).shift := by
  rw [← passDistinct_succ_zero m c h]
  exact passDistinct_succ_succ m c.succ 0 h

variable {m} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  (β : m ≅ braiding a a ≫ m) {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {q : ℕ}

set_option maxHeartbeats 400000 in
-- The actions of three colours unfold in the composites of the maps.
/-- A join followed by a transposition is two transpositions followed by the join behind, by the
exchange which moves the pants to the second place: it respects every colour. -/
theorem respects_join_transpose (ht : (ColourMap.transpose (m := m) q).IsNatural α l)
    (c : Fin (q + 3)) :
    ∃ h : ((ColourMap.join α β (q + 1)).comp (ColourMap.transpose m q)).toFun c =
        ((ColourMap.transpose m q).behind.comp
          ((ColourMap.transpose m (q + 1)).comp (ColourMap.join α β q).behind)).toFun c,
      Respects (pantsSwap m (slots a q)).symm
        (h ▸ ((ColourMap.join α β (q + 1)).comp (ColourMap.transpose m q)).carries c)
        (((ColourMap.transpose m q).behind.comp
          ((ColourMap.transpose m (q + 1)).comp (ColourMap.join α β q).behind)).carries c) := by
  have h₀ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSwap m (slots a q)))
        (pantsSwap m (slots a q)))
      (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q))) (pantsSwap m (slots a q)))
      (pantsAssoc α (slots a (q + 1))) (merge m α (q + 2) (Fin.succ 0)) := ht.merge 0
  induction c using Fin.cases with
  | zero =>
    exact ⟨rfl, (respects_of_isCompatible h₀).symm⟩
  | succ c =>
    induction c using Fin.cases with
    | zero =>
      refine ⟨rfl, ?_⟩
      have h := (respects_of_isCompatible
        (isCompatible_passSelf (m := m) (q := q + 2) (q' := q + 2) (c := 0) (c' := Fin.succ 0)
          β α (pantsSwap m (slots a q)) h₀)).symm
      have e : passSelf m α β (q + 2) (Fin.succ 0) =
          (swapCarries (act m (q + 1) 0)).comp (passSelf m α β (q + 1) 0).shift :=
        passSelf_succ m β α (q + 1) 0
      change Respects _ _ ((pantsSwap m (slots a q)).shift.comp
        ((swapCarries (act m (q + 1) 0)).comp (passSelf m α β (q + 1) 0).shift))
      rw [← e]
      exact h
    | succ c =>
      induction c using Fin.cases with
      | zero =>
        refine ⟨rfl, ?_⟩
        have hne : (Fin.succ 0 : Fin (q + 2)) ≠ 0 := (Fin.succ_ne_zero 0)
        have h := (respects_of_isCompatible
          (ht.pass (Fin.succ 0) 0 hne (fun e => hne e.symm))).symm
        have e : passDistinct m (q + 2) 0 (Fin.succ 0) hne.symm =
            (pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (pantsHead m (slots a q))) :=
          pantsCarries_flip m (pantsHead m (slots a q))
        change Respects _ _ ((pantsSwapBack m (slots a q)).shift.comp
          ((pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (pantsHead m (slots a q)))))
        rw [← e]
        exact h
      | succ c =>
        refine ⟨rfl, ?_⟩
        have hne : (Fin.succ (Fin.succ c) : Fin (q + 2)) ≠ 0 := Fin.succ_ne_zero _
        have hne' : (Fin.succ c : Fin (q + 1)) ≠ 0 := Fin.succ_ne_zero _
        have hp : BicatSquare.IsCompatible
            (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
              (pantsSwap m (slots a q))) (swapCarries (act m q c)))
            (BicatSquare.paste (swapCarries (act m q c)).shift (pantsSwap m (slots a q)))
            (passDistinct m (q + 2) c.succ.succ 0 hne)
            (passDistinct m (q + 2) c.succ.succ (Fin.succ 0)
              fun e => hne' (Fin.succ_inj.1 e)) :=
          by
            have k := ht.pass c.succ.succ 0 hne fun e => hne' (Fin.succ_inj.1 e)
            simp only [ColourMap.transpose, transposeFun, Fin.cases_succ, Fin.cases_zero] at k
            exact k
        have h := (respects_of_isCompatible hp).symm
        have e := passDistinct_succ_succ_zero m c hne'
        change Respects (pantsSwap m (slots a q)).symm
          ((pantsCarries m (act m (q + 1) c.succ)).comp (swapCarries (act m q c)))
          ((swapCarries (act m q c)).shift.comp
            ((swapCarries (act m (q + 1) c.succ)).comp (pantsCarries m (act m q c)).shift))
        rw [← e]
        exact h

end BordismPresentation.Push.Forest
