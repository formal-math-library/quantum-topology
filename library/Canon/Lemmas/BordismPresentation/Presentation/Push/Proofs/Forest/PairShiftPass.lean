/-
An inserted pair commutes with the passages of older colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideAssoc
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PassageTwice

/-!
# An inserted pair commutes with passages

Two factors slide past a pair inserted at the head in either order, so the exchanges of two factors
with the two members of the pair are carried by the insertion to the identity.  An action past
a pair in the two newest slots thus commutes with the passage of two colours and with their passage
behind two further slots.

## Main results

* `Push.Forest.isCompatible_swapCarries_coev`, `Push.Forest.isCompatible_pairShiftPass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

/-- Two ways to fold four composable 1-morphisms, three of them images. -/
theorem regroup_fold {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C] (F : B ⥤ᵖ C)
    {W : C} {P Q R S : B} {s : W ⟶ F.obj P} {f : P ⟶ Q} {g : Q ⟶ R} {h : R ⟶ S} {k : Q ⟶ S}
    (φ : g ≫ h ≅ k) :
    (whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso s (F.mapComp f g).symm).symm (F.map h) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ ((F.mapComp g h).symm ≪≫ F.map₂Iso φ)) ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso s (F.mapComp f k).symm) =
    α_ _ _ _ ≪≫ whiskerLeftIso s ((F.mapComp (f ≫ g) h).symm ≪≫
      F.map₂Iso (α_ _ _ _ ≪≫ whiskerLeftIso f φ)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, F.map₂_comp]
  simp [F.map₂_whisker_left, F.map₂_associator]

/-- A square compatible with another is that one with changed ends. -/
theorem eq_changeEnds {B : Type u} [Bicategory.{w, v} B] {x y x' y' : B} {u u' : x ⟶ y}
    {v v' : x' ⟶ y'} {f : x ⟶ x'} {g : y ⟶ y'} {s : BicatSquare u v f g}
    {t : BicatSquare u' v' f g} {p : u ≅ u'} {q : v ≅ v'} (h : IsCompatible s t p q) :
    t = BicatSquare.changeEnds p q s := by
  ext
  simp only [IsCompatible] at h
  simp only [BicatSquare.changeEnds, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom]
  rw [← h, whiskerLeft_inv_hom_assoc]

/-- A braid relation with a pair, regrouped, pasted with the interchange behind it. -/
theorem braid_regroup {B : Type u} [Bicategory.{w, v} B] {A A' : B} {σ f₁ f₂ F : A ⟶ A}
    (V Z : A ⟶ A') (g : A' ⟶ A')
    (Φ : BicatSquare (σ ≫ F) (σ ≫ F) (f₁ ≫ f₂) (σ ≫ f₁)) (Q : BicatSquare V V (σ ≫ f₁) g)
    (E : (σ ≫ F) ≫ V ≅ Z) (R : (σ ≫ f₁) ≫ f₂ ≅ σ ≫ F) (C : f₁ ≫ f₂ ≅ F) :
    BicatSquare.changeEnds E E (BicatSquare.changeSides C (Iso.refl g) (BicatSquare.paste Φ Q)) =
      (BicatSquare.comp (((α_ σ F (σ ≫ f₁)).symm ≪≫ Iso.symm Φ ≪≫ whiskerRightIso C _ ≪≫
          whiskerLeftIso F R.symm ≪≫ (α_ F (σ ≫ f₁) f₂).symm).symm ≪≫
            (α_ σ F (σ ≫ f₁)).symm).symm (Iso.symm Q) ≪≫ α_ F (σ ≫ f₁) (f₂ ≫ V) ≪≫
          whiskerLeftIso F ((α_ (σ ≫ f₁) f₂ V).symm ≪≫ whiskerRightIso R V ≪≫ E)).symm ≪≫
        whiskerRightIso E g := by
  ext
  simp only [BicatSquare.comp, BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, BicatSquare.changeSides, BicatSquare.changeEnds]
  calc
    _ = F ◁ E.inv ⊗≫ F ◁ (R.inv ≫ R.hom) ▷ V ⊗≫ C.inv ▷ ((σ ≫ F) ≫ V) ⊗≫
          Φ.hom ▷ V ⊗≫ (σ ≫ F) ◁ Q.hom ⊗≫ E.hom ▷ g := by
      rw [Iso.inv_hom_id]; dsimp; bicategory
    _ = _ := by bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  (k : unit ⟶ tensorObj a a)

/-- A factor slides past a pair inserted at the head. -/
abbrev coevSlide (X : M) :
    BicatSquare (𝟙 (tensorObj a X)) (swapPair a a a X) (tensorHom (𝟙 a) (coevHead k X))
      (coevHead k (tensorObj a X)) :=
  coevHeadSlide k a X ≪≫ (λ_ _).symm

/-- An action past a pair is the slide past the pair, then the interchange. -/
theorem isCompatible_pairShiftCarries_layers {Y : M} (q : tensorObj a Y ⟶ Y) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (coevSlide k Y)
        (Iso.symm (coevHeadNat k q) :
          BicatSquare q (tensorHom (𝟙 a) (tensorHom (𝟙 a) q)) (coevHead k (tensorObj a Y))
            (coevHead k Y)))
      (pairShiftCarries k q) (λ_ q) (shiftTwice q) := by
  simp only [BicatSquare.IsCompatible, pairShiftCarries, coevSlide]
  generalize coevHeadSlide k a Y = S
  generalize coevHeadNat k q = N
  generalize shiftTwice q = T
  generalize coevHead k Y = A at S N ⊢
  generalize coevHead k (tensorObj a Y) = B at S N ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = tensorHom (𝟙 a) A ◁ (T.hom ≫ T.inv) ⊗≫
          S.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) q) ⊗≫ N.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A doubly shifted shifted action, regrouped by the exchanges with its pair. -/
theorem shiftTwice_shift (p : tensorObj a X ⟶ X) :
    ((exchangeRegroup a a (swapHead a a (tensorObj a X))
        (tensorHom (𝟙 a) (swapHead a a X))).symm ▷ᵢ
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeftTwice a a (swapHead a a X)
          (tensorHom (𝟙 a) p))) ≪≫ shiftTwice (Forest.shift p) =
      α_ (swapHead a a (tensorObj a (tensorObj a X))) (tensorHom (𝟙 a) (swapPair a a a X))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) ≪≫
        whiskerLeftIso _ (compTensorLeft a (swapPair a a a X)
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≪≫ tensorIso (Iso.refl (𝟙 a)) (shiftTwice p)) := by
  have e := regroup_fold (SymmetricMonoidalHomomorphism.leftTensoring a)
    (s := swapHead a a (tensorObj a (tensorObj a X))) (f := swapHead a a (tensorObj a X))
    (g := tensorHom (𝟙 a) (swapHead a a X)) (h := tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
    (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p))
  simp only [shiftTwice, exchangeRegroup, compTensorLeftTwice,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq] at e ⊢
  exact e

/-- The exchanges of an action with the two members of a pair, behind an action, are the braid
relation with the pair, then the interchange of the exchanges with the action. -/
theorem isCompatible_swapCarries_pair (p : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.changeSides (compTensorLeft a _ _) (Iso.refl _)
        (BicatSquare.paste
          (BicatSquare.comp (pairExchangeHead a a a a X) (pairExchangeTail a a a a X))
          (BicatSquare.comp
            (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) p)) :
              BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)))
                (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) _ _)
            (BicatSquare.tensor (BicatSquare.id (𝟙 a))
              (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p) :
                BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
                  (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (swapHead a a (tensorObj a X))
                  (swapHead a a X))))))
      ((swapCarries (Forest.shift p)).comp (swapCarries p).shift)
      (α_ (swapHead a a (tensorObj a (tensorObj a X))) (tensorHom (𝟙 a) (swapPair a a a X))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) ≪≫
        whiskerLeftIso _ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl (𝟙 a)) (shiftTwice p)))
      (α_ (swapHead a a (tensorObj a (tensorObj a X))) (tensorHom (𝟙 a) (swapPair a a a X))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) ≪≫
        whiskerLeftIso _ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl (𝟙 a)) (shiftTwice p))) := by
  have hA := ((((BicatSquare.isCompatible_changeEnds
      (exchangeRegroup a a (swapHead a a (tensorObj a X))
        (tensorHom (𝟙 a) (swapHead a a X))) (exchangeRegroup a a (swapHead a a (tensorObj a X))
        (tensorHom (𝟙 a) (swapHead a a X))) (BicatSquare.paste (braidFace a a a (tensorObj a X))
      (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X)) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X))) _ _))).symm.pasteRight
      (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) p)) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) _ _)).trans
    ((isCompatible_paste_assoc _ _ _).trans
      ((swapHeadNat_symm_paste a a (swapHead a a X) (tensorHom (𝟙 a) p)).pasteLeft _))).trans
    (BicatSquare.isCompatible_changeEnds (shiftTwice (Forest.shift p))
      (shiftTwice (Forest.shift p)) _))
  have hB := (BicatSquare.isCompatible_paste_assoc (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidFace a a a X))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (swapHead a a (tensorObj a X))
            (swapHead a a X)))).trans
    (((isCompatible_compTensorLeft (𝟙 a) _ _).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
        (BicatSquare.isCompatible_changeEnds (shiftTwice p) (shiftTwice p) _))).pasteLeft _)
  rw [shiftTwice_shift] at hA
  have h := hA.comp hB
  rw [← BicatSquare.comp_paste] at h
  exact h.changeSides (compTensorLeft a _ _) (Iso.refl _)

/-- A shifted action and the exchange past the pair. -/
theorem isCompatible_swapCarries_coev (p : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSlide k X))
        (pairShiftCarries k (Forest.shift p)))
      (BicatSquare.paste (pairShiftCarries k p).shift (coevSlide k X))
      (Carries.id (Forest.shift p))
      ((swapCarries (Forest.shift p)).comp (swapCarries p).shift) := by
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have c₁ := (coevHeadPass_exchange k a a X
    (isNatural_unitInserted a a X (swapUnitSquare_exchange a a X))).isCompatible_paste.flip
  have c₂ := ((coevHeadSlide_natural k (𝟙 a) p).trans (isCompatible_id_paste _).symm).symm.flip
  simp only [secondFirst, BicatSquare.comp_symm, Iso.symm_symm_eq, BicatSquare.tensor_symm, hid]
    at c₁ c₂
  have c := ((c₁.symm.trans (isCompatible_paste_assoc _ _ _).symm)).pasteFaces c₂.symm
  have hpsc := fun {Y : M} (q : tensorObj a Y ⟶ Y) => isCompatible_pairShiftCarries_layers k q
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (coevHeadNat k (swapHead a a X)) (coevHeadNat k (tensorHom (𝟙 a) p)))
    (Iso.refl _)
      (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (compTensorLeft a _ _))).isCompatible_symm
  rw [BicatSquare.comp_symm] at hN
  have hC : BicatSquare.changeSides (Iso.refl _)
      (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (compTensorLeft a _ _))
      (BicatSquare.comp (coevHeadNat k (swapHead a a X)) (coevHeadNat k (tensorHom (𝟙 a) p))) =
      coevHeadNat k (Forest.shift p) := by
    rw [coevHeadNat_comp k (swapHead a a X) (tensorHom (𝟙 a) p), tensorComp_tensorIso]
  rw [hC] at hN
  have hν := (hN.pasteLeft (coevSlide k (tensorObj a X))).trans (hpsc (Forest.shift p))
  have hT := (isCompatible_compTensorLeft (𝟙 a) (coevSlide k X)
      (Iso.symm (coevHeadNat k p) : BicatSquare p (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
        (coevHead k (tensorObj a X)) (coevHead k X))).trans
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor (hpsc p))
  have hμ := (BicatSquare.isCompatible_paste_assoc _ _ _).trans
    (hT.pasteLeft (swapHeadNat (𝟙 a) (𝟙 a) (coevHead k X)))
  have c' := c.symm.trans ((BicatSquare.isCompatible_paste_assoc _ _ _).trans
    (hν.pasteLeft (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevSlide k X))))
  convert c'.symm.trans (hμ.pasteRight (coevSlide k X)) using 1
  · clear * -
    rw [compTensorLeft_trans_leftUnitor]
    dsimp only [Carries.id, Forest.shift]
    generalize tensorId a (tensorObj a X) = ι
    generalize tensorHom (𝟙 a) p = Tp
    generalize swapHead a a X = s
    generalize tensorHom (𝟙 a) (𝟙 (tensorObj a X)) = I at ι ⊢
    ext
    dsimp [whiskerLeftIso, whiskerRightIso, BicatSquare.id, BicatSquare.idSides]
    symm
    calc
      _ = 𝟙 _ ⊗≫ ι.hom ▷ (s ≫ Tp) ⊗≫ s ◁ (ι.inv ≫ ι.hom) ▷ Tp ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  · clear * - hid
    have hW := eq_changeEnds (isCompatible_swapCarries_pair p)
    refine hW.trans ?_
    have hK : whiskerLeftIso (swapPair a a a (tensorObj a X))
          (compTensorLeft a (tensorHom (𝟙 a) (swapHead a a X))
              (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≪≫
            tensorIso (Iso.refl (𝟙 a)) (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p))) ≪≫
        shiftTwice (Forest.shift p) =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (exchangeRegroup a a (swapHead a a (tensorObj a X))
          (tensorHom (𝟙 a) (swapHead a a X))) _ ≪≫
          α_ (swapHead a a (tensorObj a (tensorObj a X))) (tensorHom (𝟙 a) (swapPair a a a X))
              (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) ≪≫
            whiskerLeftIso _ (compTensorLeft a (swapPair a a a X)
              (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≪≫
              tensorIso (Iso.refl (𝟙 a)) (shiftTwice p)) := by
      rw [← shiftTwice_shift]
      generalize exchangeRegroup a a (swapHead a a (tensorObj a X))
        (tensorHom (𝟙 a) (swapHead a a X)) = R
      generalize shiftTwice (Forest.shift p) = S
      simp only [compTensorLeftTwice]
      generalize compTensorLeft a (tensorHom (𝟙 a) (swapHead a a X))
              (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≪≫
            tensorIso (Iso.refl (𝟙 a)) (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p)) = K
      ext
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    rw [hK]
    clear * - hid
    simp only [pairBraid, pairExchangeHead, pairExchangeTail]
    dsimp only [swapPair]
    generalize BicatSquare.comp
      (BicatSquare.changeEnds
        (exchangeRegroup a a (swapHead a a (tensorObj a X)) (tensorHom (𝟙 a) (swapHead a a X)))
        (exchangeRegroup a a (swapHead a a (tensorObj a X)) (tensorHom (𝟙 a) (swapHead a a X)))
        (BicatSquare.paste (braidFace a a a (tensorObj a X))
          (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X)))))
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (braidFace a a a X))) = Φ
    simp only [BicatSquare.paste_symm, BicatSquare.tensor_symm, hid]
    generalize α_ (swapHead a a (tensorObj a (tensorObj a X))) (tensorHom (𝟙 a) (swapPair a a a X))
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))) ≪≫
        whiskerLeftIso _ (compTensorLeft a (swapPair a a a X)
          (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≪≫ tensorIso (Iso.refl (𝟙 a)) (shiftTwice p)) = E
    generalize BicatSquare.comp
      (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) p)))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p))) = Q
    generalize exchangeRegroup a a (swapHead a a (tensorObj a X))
      (tensorHom (𝟙 a) (swapHead a a X)) = R
    generalize compTensorLeft a (swapHead a a (tensorObj a X))
      (tensorHom (𝟙 a) (swapHead a a X)) = C
    exact braid_regroup _ _ _ Φ Q E R C

/-- An action past a pair commutes with the passage of two colours and that behind the pair. -/
theorem isCompatible_pairShiftPass {p r : tensorObj a X ⟶ X}
    (P : Carries (Forest.shift p) p r) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairShiftCarries k r))
        (pairShiftCarries k p))
      (BicatSquare.paste (pairShiftCarries k p).shift (pairShiftCarries k r))
      P ((swapCarries (Forest.shift p)).comp ((swapCarries p).comp P.shift).shift) := by
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have h := (isCompatible_pairShiftCarries k P).rotate
  rw [← Iso.symm_hom, ← Iso.symm_hom, BicatSquare.tensor_symm, hid] at h
  have hP := BicatSquare.IsNatural.isCompatible_paste h
  have hc := (isCompatible_carriesComp (isCompatible_swapCarries_coev k p) hP).changeFaces
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (isCompatible_pairShiftCarries_layers k r))
    (isCompatible_pairShiftCarries_layers k r)
  rw [(respects_leftUnitor P).changeSides_eq] at hc
  have hs := ((respects_assoc (swapCarries (Forest.shift p)) (swapCarries p).shift
    P.shift.shift).trans
    ((respects_compTensorLeft (swapCarries p) P.shift).whiskerLeft
      (swapCarries (Forest.shift p)))).changeSides_eq
  rw [show shiftTwice r = _ ≪≫ _ from rfl, hs] at hc
  exact hc

end BordismPresentation.Push.Forest
