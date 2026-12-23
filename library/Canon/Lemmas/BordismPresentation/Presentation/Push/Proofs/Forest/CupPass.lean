/-
The cup at the head commutes with exchanges of the slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitInserted

/-!
# The cup commutes with exchanges

Two factors slide past the cup at the head in either order.  So what a cup carries past an
exchange of two factors is what it carries behind a further slot.

## Main results

* `Push.Forest.cupSlide_exchange`, `Push.Forest.isCompatible_swapCarries_cup`,
  `Push.Forest.respects_cupSwap_older`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (i : unit ⟶ a)

/-- The cup at the head, pasted from its two layers, is the slide past it. -/
theorem isCompatible_cupSlide (X : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (Iso.symm (unitInsertSquare a X) :
          BicatSquare (tensorHom (𝟙 a) (leftUnitor X).inv) (leftUnitor (tensorObj a X)).inv
            (𝟙 (tensorObj a X)) (swapHead a unit X))
        (swapElbowSquare i a X))
      (cupSlide i X) (compTensorLeft a _ _) (Iso.refl _) :=
  BicatSquare.isCompatible_changeEnds _ _ _

/-- Two factors slide past the cup at the head in either order. -/
theorem cupSlide_exchange (X : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (cupHead i X)))
        (swapHeadNat (𝟙 a) (𝟙 a) (cupHead i X)).symm
        (secondFirst a (cupSlide i X) (cupSlide i (tensorObj a X))))
      (BicatSquare.comp (secondFirst a (cupSlide i X) (cupSlide i (tensorObj a X)))
        (cupHeadNat i (swapHead a a X)))
      (exchangePastUnits a a X).hom (swapHeadBraid a a a X ≪≫ (α_ _ _ _).symm).hom := by
  have h := (isNatural_unitInserted a a X (swapUnitSquare_exchange a a X)).paste
    (swapElbowSquare_exchange i a a X)
  simp only [secondFirst, BicatSquare.comp_paste] at h
  have hs := fun Y : M => isCompatible_cupSlide i Y
  have hT := (isCompatible_compTensorLeft (𝟙 a)
    (Iso.symm (unitInsertSquare a X) :
      BicatSquare (tensorHom (𝟙 a) (leftUnitor X).inv) (leftUnitor (tensorObj a X)).inv
        (𝟙 (tensorObj a X)) (swapHead a unit X))
    (swapElbowSquare i a X)).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor (hs X))
  simp only [tensorIso_refl, Iso.trans_refl] at hT
  exact h.congr (P := compTensorLeftTwice a a _ _) (Q := Iso.refl _)
    ((swapHeadNat_symm_paste a a _ _).comp (hT.comp (hs (tensorObj a X))))
    ((hT.comp (hs (tensorObj a X))).comp (BicatSquare.isCompatible_refl _))

/-- The cup carries the identity of a shifted action to the exchange of two factors in front of
the doubly shifted action. -/
theorem isCompatible_swapCarries_cup {X : M} (p : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (Iso.symm (cupSlide i X) :
            BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
              (cupHead i (tensorObj a X))))
        (cupCarries i (Forest.shift p)))
      (BicatSquare.paste (cupCarries i p).shift
        (Iso.symm (cupSlide i X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
            (cupHead i (tensorObj a X))))
      (Carries.id (Forest.shift p)) (swapCarries p) := by
  let T₁ : BicatSquare (swapHead a a X ≫ tensorHom (𝟙 a) (𝟙 (tensorObj a X)))
      (𝟙 (tensorObj a (tensorObj a X)) ≫ swapHead a a X)
      (tensorHom (𝟙 a) (𝟙 (tensorObj a X))) (𝟙 (tensorObj a (tensorObj a X))) :=
    (α_ _ _ _ ≪≫ exchangePastUnits a a X ≪≫ α_ _ _ _).symm
  let Sl : ∀ Y : M, BicatSquare (𝟙 (tensorObj a Y)) (swapHead a a Y)
      (tensorHom (𝟙 a) (cupHead i Y)) (cupHead i (tensorObj a Y)) := fun Y => (cupSlide i Y).symm
  have h₀ : BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupSlide i X))
        (BicatSquare.comp (cupSlide i (tensorObj a X)) (cupHeadNat i (swapHead a a X))))
      (BicatSquare.comp
        (BicatSquare.comp (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (cupHead i X)))
          (swapHeadNat (𝟙 a) (𝟙 a) (cupHead i X)).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupSlide i X)))
        (cupSlide i (tensorObj a X)))
      T₁.hom (swapPast a X).hom := by
    have k := ((BicatSquare.isNatural_comp_assoc _ _ _).trans (cupSlide_exchange i X)).trans
      (BicatSquare.isNatural_comp_assoc _ _ _)
    have k' := BicatSquare.IsNatural.inv_cells (q := α_ _ _ _ ≪≫ (swapHeadBraid a a a X ≪≫
        (α_ _ _ _).symm) ≪≫ α_ _ _ _) (p := α_ _ _ _ ≪≫ exchangePastUnits a a X ≪≫ α_ _ _ _)
      (by simpa only [Iso.trans_hom, Category.assoc] using k)
    convert k' using 1
    · rfl
    · simp [swapPast]
  have c₁ := h₀.isCompatible_paste.flip
  have c₂ := (cupSlide_natural i p).flip.symm
  have c := c₁.pasteFaces c₂
  simp only [BicatSquare.comp_symm, Iso.symm_symm_eq] at c
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  simp only [BicatSquare.tensor_symm, hid] at c
  have hν : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (u := 𝟙 (tensorObj a (tensorObj a X)))
          (v := swapHead a a (tensorObj a X)) (cupSlide i (tensorObj a X)).symm
          (cupHeadNat i (swapHead a a X)).symm)
        (cupHeadNat i (tensorHom (𝟙 a) p)).symm)
      (cupCarries i (Forest.shift p)) (α_ _ _ _ ≪≫ λ_ _)
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _)) := by
    have hN := (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (cupHeadNat i (swapHead a a X)) (cupHeadNat i (tensorHom (𝟙 a) p)))
      (Iso.refl _) (compTensorLeft a _ _)).isCompatible_symm
    rw [← cupHeadNat_comp, BicatSquare.comp_symm] at hN
    convert (BicatSquare.isCompatible_paste_assoc _ _ _).trans ((hN.pasteLeft _).trans
      (BicatSquare.isCompatible_changeEnds (λ_ _) (Iso.refl _) _)) using 1
    all_goals first
      | rfl
      | (ext; simp)
  have hμ : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (cupHead i X))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Sl X)))
        (BicatSquare.tensor (u' := p) (v' := tensorHom (𝟙 a) p) (f' := cupHead i (tensorObj a X))
          (g' := cupHead i X) (BicatSquare.id (𝟙 a)) (cupHeadNat i p).symm))
      (cupCarries i p).shift
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (λ_ p)))
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _)) := by
    have hT := (isCompatible_compTensorLeft (𝟙 a) (Sl X)
      (Iso.symm (cupHeadNat i p) : BicatSquare p (tensorHom (𝟙 a) p)
        (cupHead i (tensorObj a X)) (cupHead i X))).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
        (BicatSquare.isCompatible_changeEnds (λ_ p) (Iso.refl _) _))
    simp only [tensorIso_refl, Iso.trans_refl] at hT
    exact (BicatSquare.isCompatible_paste_assoc _ _ _).trans (hT.pasteLeft _)
  convert (hν.symm.pasteLeft _).trans (c.trans (hμ.pasteRight _)) using 1
  · have hK : compTensorLeft a (𝟙 (tensorObj a X)) p ≪≫ tensorIso (Iso.refl (𝟙 a)) (λ_ p) =
        whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _ := by
      ext
      simp only [Iso.trans_hom, whiskerRightIso_hom]
      rw [← compTensorLeft_id_comp a p, hom_inv_whiskerRight_assoc]
      rfl
    rw [hK]
    exact idSides_eq_units (swapHead a a X) (tensorId a (tensorObj a X)) _
  · rfl

/-- A square cancelled by two involutions is cancelled turned. -/
theorem square_twice_cancel {B : Type u} [Bicategory.{w, v} B] {A C : B} {S : A ⟶ A} {T : C ⟶ C}
    {P : A ⟶ C} (N : P ≫ T ≅ S ≫ P) (I : S ≫ S ≅ 𝟙 A) (J : T ≫ T ≅ 𝟙 C)
    (k : P ◁ J.hom ≫ (ρ_ P).hom ≫ (λ_ P).inv =
      ((α_ P T T).inv ≫ N.hom ▷ T ≫ (α_ S P T).hom ≫ S ◁ N.hom ≫ (α_ S S P).inv) ≫ I.hom ▷ P) :
    I.hom ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv =
      ((α_ S S P).hom ≫ S ◁ N.inv ≫ (α_ S P T).inv ≫ N.inv ▷ T ≫ (α_ P T T).hom) ≫
        P ◁ J.hom := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ S ◁ N.inv ⊗≫ N.inv ▷ T ⊗≫
          (P ◁ J.hom ≫ (ρ_ P).hom ≫ (λ_ P).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ S ◁ N.inv ⊗≫ (N.inv ≫ N.hom) ▷ T ⊗≫ S ◁ N.hom ⊗≫ I.hom ▷ P ⊗≫ 𝟙 _ := by
      rw [k]; bicategory
    _ = 𝟙 _ ⊗≫ S ◁ N.inv ⊗≫ S ◁ N.hom ⊗≫ I.hom ▷ P ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ S ◁ (N.inv ≫ N.hom) ⊗≫ I.hom ▷ P ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Two exchanges past two factors cancel with the cancellations, as all structural cells do. -/
theorem swapPast_twice (X : M) :
    BicatSquare.IsNatural (BicatSquare.comp (swapPast a X) (swapPast a X))
      (BicatSquare.idSides (swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X)))
      (cancelTensorLeft a (swapHeadInvolution a a X)).hom
      (swapHeadInvolution a a (tensorObj a X)).hom := by
  let l := CobordismLow.Named.letter fun b : Bool => cond b a X
  let a' := l true
  let X' := l false
  have h : BicatSquare.IsNatural (BicatSquare.comp (swapPast a' X') (swapPast a' X'))
      (BicatSquare.idSides
        (swapHead a' a' (tensorObj a' X') ≫ tensorHom (𝟙 a') (swapHead a' a' X')))
      (cancelTensorLeft a' (swapHeadInvolution a' a' X')).hom
      (swapHeadInvolution a' a' (tensorObj a' X')).hom :=
    CobordismLow.Named.cell_eq _ _
  exact Eq.mp (by rfl) (congrArg CobordismLow.Named.Cell.val h)

/-- Two exchanges of a shifted action cancel. -/
theorem respects_swapHeadInvolution {X : M} (p : tensorObj a X ⟶ X) :
    Respects (swapHeadInvolution a a X) ((swapCarries p).comp (swapCarries p))
      (Carries.id (Forest.shift (Forest.shift p))) := by
  have h₂ : BicatSquare.IsNatural
      (BicatSquare.comp
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
            (swapHead a a (tensorObj a X)) (swapHead a a X))
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
            (swapHead a a (tensorObj a X)) (swapHead a a X)))
      (BicatSquare.idSides (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)))
      (swapHeadInvolution a a (tensorObj a X)).hom (swapHeadInvolution a a X).hom := by
    have k := swapHeadInvolution_natural (𝟙 a) (𝟙 a) p
    simp only [BicatSquare.IsCompatible] at k
    simp only [BicatSquare.IsNatural]
    dsimp [whiskerLeftIso, whiskerRightIso] at k ⊢
    exact square_twice_cancel _ _ _ k
  have h := (swapPast_twice (a := a) X).paste h₂
  rw [BicatSquare.comp_paste, BicatSquare.paste_idSides] at h
  have k := h.congr
    ((BicatSquare.isCompatible_changeEnds (shiftTwice p) (shiftTwice p) _).comp
      (BicatSquare.isCompatible_changeEnds _ _ _))
    (BicatSquare.isCompatible_idSides (shiftTwice p))
  refine k.changeSides ?_ (by simp)
  simp only [cancelTensorLeft, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.symm_hom, Category.assoc]
  simp

/-- What a cup carries past an exchange is what it carries behind a further slot. -/
theorem respects_cupSwap_older {X : M} (p : tensorObj a X ⟶ X) :
    Respects (cupSwap i X) ((cupCarries i (Forest.shift p)).comp (swapCarries p))
      (cupCarries i p).shift := by
  have h : Respects ((λ_ _).symm ≪≫ cupSlide i X) (cupCarries i (Forest.shift p))
      ((cupCarries i p).shift.comp (swapCarries p)) :=
    ((respects_of_isCompatible (isCompatible_swapCarries_cup i p)).trans
      (respects_leftUnitor _)).symm
  exact (Respects.whiskerRight h (swapCarries p)).trans
    ((respects_assoc _ _ _).trans
      ((Respects.whiskerLeft _ (respects_swapHeadInvolution p)).trans (respects_rightUnitor _)))

end BordismPresentation.Push.Forest
