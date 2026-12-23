/-
Three exchanges at the head of an open forest.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares

/-!
# Three exchanges of letters

When the passage of two colours goes along the action of a third to their passage, three exchanges
of letters at the head of an open forest agree with three in the other order by the braid relation.

## Main definitions

* `Push.Forest.productFold`, `Push.Forest.exchangeSlots`, `Push.Forest.exchangeBehind`: a
  product with three letters in front as a word of actions, and exchanges on that word.

## Main results

* `Push.Forest.threeExchanges`: the agreement for words of actions.
* `Push.Forest.threeExchanges_head`, `Push.Forest.threeExchanges_forest`: the agreement in front
  of any product, and for open forests.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

/-- Three exchanges of actions agree with three in the other order, by the braid relation, once
one exchange is carried along the third action. -/
theorem threeExchanges {B : Type u} [Bicategory.{w, v} B] {A D Q X : B} {S σ : A ⟶ A}
    {s : D ⟶ D} {Ua Ub Ue Ra Rb : A ⟶ D} {Va Vb Ve : D ⟶ Q} {xa xb xe : Q ⟶ X}
    (Br : S ≫ σ ≫ S ≅ σ ≫ S ≫ σ) (Na : Ua ≫ s ≅ S ≫ Ua) (Nb : Ub ≫ s ≅ S ≫ Ub)
    (Ne : Ue ≫ s ≅ S ≫ Ue) (χa : σ ≫ Ua ≅ Ra) (χb : σ ≫ Ub ≅ Rb)
    (Tab : Ub ≫ Va ≅ Ra ≫ Vb) (Tae : Ue ≫ Va ≅ Ra ≫ Ve) (Tbe : Ue ≫ Vb ≅ Rb ≫ Ve)
    (πab : Vb ≫ xa ≅ (s ≫ Va) ≫ xb) (πae : Ve ≫ xa ≅ (s ≫ Va) ≫ xe)
    (πbe : Ve ≫ xb ≅ (s ≫ Vb) ≫ xe)
    (hY : BicatSquare.IsCompatible
      (BicatSquare.paste (Tbe : BicatSquare Rb Vb Ue Ve) (πae : BicatSquare (s ≫ Va) xa Ve xe))
      (BicatSquare.paste
        (BicatSquare.paste (Ne : BicatSquare S s Ue Ue) (Tae : BicatSquare Ra Va Ue Ve))
        (πbe : BicatSquare (s ≫ Vb) xb Ve xe))
      (BicatSquare.changeSides χb (Iso.refl (s ≫ Vb))
        (BicatSquare.comp
          (BicatSquare.changeEnds (α_ S σ Ua ≪≫ whiskerLeftIso S χa)
            (α_ S σ Ua ≪≫ whiskerLeftIso S χa)
            (BicatSquare.paste (Br.symm ≪≫ (α_ _ _ _).symm : BicatSquare (S ≫ σ) (S ≫ σ) σ S)
              (Iso.symm Na : BicatSquare Ua Ua S s)))
          (BicatSquare.paste Nb Tab : BicatSquare (S ≫ Ra) (s ≫ Va) Ub Vb)) :
        BicatSquare (S ≫ Ra) (s ≫ Va) Rb (s ≫ Vb))
      πab) :
    BicatSquare.IsNatural
      (BicatSquare.comp (v := Ue ≫ Va ≫ xb)
        (BicatSquare.paste (Iso.symm Ne : BicatSquare Ue Ue S s)
          ((α_ s Va xb).symm ≪≫ πab.symm ≪≫ (ρ_ _).symm :
            BicatSquare (Vb ≫ xa) (Va ≫ xb) s (𝟙 X)))
        (BicatSquare.comp (v := Ua ≫ Ve ≫ xb)
          ((α_ σ Ua (Ve ≫ xb)).symm ≪≫ whiskerRightIso χa (Ve ≫ xb) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso Tae.symm xb ≪≫ α_ _ _ _ ≪≫ (ρ_ _).symm :
            BicatSquare (Ue ≫ Va ≫ xb) (Ua ≫ Ve ≫ xb) σ (𝟙 X))
          (BicatSquare.paste (Iso.symm Na : BicatSquare Ua Ua S s)
            ((α_ s Vb xe).symm ≪≫ πbe.symm ≪≫ (ρ_ _).symm :
              BicatSquare (Ve ≫ xb) (Vb ≫ xe) s (𝟙 X)))))
      (BicatSquare.comp (v := Ub ≫ Ve ≫ xa)
        ((α_ σ Ub (Ve ≫ xa)).symm ≪≫ whiskerRightIso χb (Ve ≫ xa) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso Tbe.symm xa ≪≫ α_ _ _ _ ≪≫ (ρ_ _).symm :
          BicatSquare (Ue ≫ Vb ≫ xa) (Ub ≫ Ve ≫ xa) σ (𝟙 X))
        (BicatSquare.comp (v := Ub ≫ Va ≫ xe)
          (BicatSquare.paste (Iso.symm Nb : BicatSquare Ub Ub S s)
            ((α_ s Va xe).symm ≪≫ πae.symm ≪≫ (ρ_ _).symm :
              BicatSquare (Ve ≫ xa) (Va ≫ xe) s (𝟙 X)))
          ((α_ σ Ua (Vb ≫ xe)).symm ≪≫ whiskerRightIso χa (Vb ≫ xe) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso Tab.symm xe ≪≫ α_ _ _ _ ≪≫ (ρ_ _).symm :
            BicatSquare (Ub ≫ Va ≫ xe) (Ua ≫ Vb ≫ xe) σ (𝟙 X))))
      Br.hom (𝟙 _) := by
  have hY' : 𝟙 (Ue ≫ Vb ≫ xa) ⊗≫ Ue ◁ πab.hom ⊗≫ Ne.hom ▷ (Va ≫ xb) ⊗≫
      S ◁ Tae.hom ▷ xb ⊗≫ (S ≫ Ra) ◁ πbe.hom ⊗≫ 𝟙 ((S ≫ Ra) ≫ (s ≫ Vb) ≫ xe) =
    𝟙 (Ue ≫ Vb ≫ xa) ⊗≫ Tbe.hom ▷ xa ⊗≫ Rb ◁ πae.hom ⊗≫ χb.inv ▷ ((s ≫ Va) ≫ xe) ⊗≫
      σ ◁ Nb.hom ▷ (Va ≫ xe) ⊗≫ (σ ≫ S) ◁ Tab.hom ▷ xe ⊗≫
      (σ ≫ S) ◁ χa.inv ▷ (Vb ≫ xe) ⊗≫ Br.inv ▷ (Ua ≫ Vb ≫ xe) ⊗≫
      (S ≫ σ) ◁ Na.inv ▷ (Vb ≫ xe) ⊗≫ S ◁ χa.hom ▷ ((s ≫ Vb) ≫ xe) ⊗≫
      𝟙 ((S ≫ Ra) ≫ (s ≫ Vb) ≫ xe) := by
    simp only [BicatSquare.IsCompatible] at hY
    dsimp [whiskerLeftIso, whiskerRightIso] at hY
    calc
      _ = 𝟙 _ ⊗≫ (Ue ◁ πab.hom ≫ ((α_ Ue (s ≫ Va) xb).inv ≫ ((α_ Ue s Va).inv ≫
            Ne.hom ▷ Va ≫ (α_ S Ue Va).hom ≫ S ◁ Tae.hom ≫ (α_ S Ra Ve).inv) ▷ xb ≫
            (α_ (S ≫ Ra) Ve xb).hom ≫ (S ≫ Ra) ◁ πbe.hom ≫
            (α_ (S ≫ Ra) (s ≫ Vb) xe).inv)) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hY]; bicategory
  simp only [BicatSquare.IsNatural, Bicategory.whiskerLeft_id, Category.comp_id]
  rw [← whiskerRightIso_hom, ← Iso.trans_hom]
  refine congrArg Iso.hom (Iso.ext_inv ?_)
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 ((Ue ≫ Vb ≫ xa) ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ⊗≫ Tbe.hom ▷ xa ⊗≫
          (χb.inv ▷ (Ve ≫ xa) ≫ (σ ≫ Ub) ◁ πae.hom) ⊗≫
          σ ◁ Nb.hom ▷ (Va ≫ xe) ⊗≫ (σ ≫ S) ◁ Tab.hom ▷ xe ⊗≫
          (σ ≫ S) ◁ χa.inv ▷ (Vb ≫ xe) ⊗≫ Br.inv ▷ (Ua ≫ Vb ≫ xe) ⊗≫
          (S ≫ σ) ◁ (Na.inv ≫ Na.hom) ▷ (Vb ≫ xe) ⊗≫ 𝟙 ((S ≫ σ ≫ S) ≫ (Ua ≫ Vb ≫ xe)) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 ((Ue ≫ Vb ≫ xa) ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ⊗≫ (𝟙 (Ue ≫ Vb ≫ xa) ⊗≫ Tbe.hom ▷ xa ⊗≫
          Rb ◁ πae.hom ⊗≫ χb.inv ▷ ((s ≫ Va) ≫ xe) ⊗≫
          σ ◁ Nb.hom ▷ (Va ≫ xe) ⊗≫ (σ ≫ S) ◁ Tab.hom ▷ xe ⊗≫
          (σ ≫ S) ◁ χa.inv ▷ (Vb ≫ xe) ⊗≫ Br.inv ▷ (Ua ≫ Vb ≫ xe) ⊗≫
          (S ≫ σ) ◁ Na.inv ▷ (Vb ≫ xe) ⊗≫ S ◁ (χa.hom ≫ χa.inv) ▷ ((s ≫ Vb) ≫ xe) ⊗≫
          𝟙 ((S ≫ σ ≫ Ua) ≫ (s ≫ Vb) ≫ xe)) ⊗≫ (S ≫ σ) ◁ Na.hom ▷ (Vb ≫ xe) ⊗≫
          𝟙 ((S ≫ σ ≫ S) ≫ (Ua ≫ Vb ≫ xe)) := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = 𝟙 ((Ue ≫ Vb ≫ xa) ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ⊗≫ (𝟙 (Ue ≫ Vb ≫ xa) ⊗≫ Tbe.hom ▷ xa ⊗≫
          Rb ◁ πae.hom ⊗≫ χb.inv ▷ ((s ≫ Va) ≫ xe) ⊗≫
          σ ◁ Nb.hom ▷ (Va ≫ xe) ⊗≫ (σ ≫ S) ◁ Tab.hom ▷ xe ⊗≫
          (σ ≫ S) ◁ χa.inv ▷ (Vb ≫ xe) ⊗≫ Br.inv ▷ (Ua ≫ Vb ≫ xe) ⊗≫
          (S ≫ σ) ◁ Na.inv ▷ (Vb ≫ xe) ⊗≫ S ◁ χa.hom ▷ ((s ≫ Vb) ≫ xe) ⊗≫
          𝟙 ((S ≫ Ra) ≫ (s ≫ Vb) ≫ xe)) ⊗≫ S ◁ χa.inv ▷ ((s ≫ Vb) ≫ xe) ⊗≫
          (S ≫ σ) ◁ Na.hom ▷ (Vb ≫ xe) ⊗≫ 𝟙 ((S ≫ σ ≫ S) ≫ (Ua ≫ Vb ≫ xe)) := by bicategory
    _ = 𝟙 ((Ue ≫ Vb ≫ xa) ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) ⊗≫ Ue ◁ πab.hom ⊗≫ Ne.hom ▷ (Va ≫ xb) ⊗≫
          S ◁ Tae.hom ▷ xb ⊗≫
          S ◁ (Ra ◁ πbe.hom ≫ χa.inv ▷ ((s ≫ Vb) ≫ xe)) ⊗≫
          (S ≫ σ) ◁ Na.hom ▷ (Vb ≫ xe) ⊗≫
          𝟙 ((S ≫ σ ≫ S) ≫ (Ua ≫ Vb ≫ xe)) := by rw [← hY']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- An exchange put together from its square and its cell, as their pasting. -/
theorem isCompatible_core {B : Type u} [Bicategory.{w, v} B] {W P Q X : B} {S : W ⟶ W}
    {s : P ⟶ P} {O : W ⟶ P} {Vc Vd : P ⟶ Q} {xc xd : Q ⟶ X} {Rc Rd : W ⟶ Q}
    (N : O ≫ s ≅ S ≫ O) (Kc : O ≫ Vc ≅ Rc) (Kd : O ≫ Vd ≅ Rd)
    (p : Vd ≫ xc ≅ (s ≫ Vc) ≫ xd) :
    IsCompatible
      (BicatSquare.paste (Iso.symm N : BicatSquare O O S s)
        ((α_ _ _ _).symm ≪≫ p.symm ≪≫ (ρ_ _).symm :
          BicatSquare (Vd ≫ xc) (Vc ≫ xd) s (𝟙 X)))
      (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso S Kc.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso N.symm _ ≪≫ α_ _ _ _) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ p.symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Kd _) ≪≫ (ρ_ _).symm :
          BicatSquare (Rd ≫ xc) (Rc ≫ xd) S (𝟙 X))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso Kd _) ((α_ _ _ _).symm ≪≫ whiskerRightIso Kc _) := by
  simp only [IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ S ◁ (Kc.hom ≫ Kc.inv) ▷ xd ⊗≫ N.inv ▷ (Vc ≫ xd) ⊗≫ O ◁ p.inv ⊗≫
          Kd.hom ▷ xc ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The image of an exchange on two actions in front of a third is that of its cell. -/
theorem mapPseudofunctor_core {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C]
    (F : B ⥤ᵖ C) {P Q X : B} {Z : C} {s : P ⟶ P} {Vc Vd : P ⟶ Q} {xc xd : Q ⟶ X}
    {xe : F.obj X ⟶ Z} (p : BicatSquare (s ≫ Vc) xc Vd xd) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.mapPseudofunctor F ((α_ _ _ _).symm ≪≫ p.symm ≪≫ (ρ_ _).symm :
          BicatSquare (Vd ≫ xc) (Vc ≫ xd) s (𝟙 X)))
        (BicatSquare.changeSides (F.mapId X).symm (Iso.refl _) (BicatSquare.idSides xe)))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp s Vc).symm _ ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (BicatSquare.mapPseudofunctor F p).symm _ ≪≫ α_ _ _ _ ≪≫ (ρ_ _).symm :
        BicatSquare (F.map Vd ≫ F.map xc ≫ xe) (F.map Vc ≫ F.map xd ≫ xe) (F.map s) (𝟙 Z))
      (whiskerRightIso (F.mapComp Vd xc) _ ≪≫ α_ _ _ _)
      (whiskerRightIso (F.mapComp Vc xd) _ ≪≫ α_ _ _ _) := by
  have e : F.map₂ (α_ s Vc xd).inv =
      (F.mapComp _ _).hom ≫ _ ◁ (F.mapComp _ _).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp _ _).inv ▷ _ ≫ (F.mapComp _ _).inv := by
    rw [← cancel_epi (F.map₂ (α_ s Vc xd).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      F.map₂_associator]
    simp
  simp only [IsCompatible]
  simp only [BicatSquare.mapPseudofunctor, BicatSquare.paste, BicatSquare.changeSides,
    BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, F.map₂_comp]
  simp [map₂_rightUnitor_inv, e]

/-- Two ways to fold an image of three composable 1-morphisms. -/
theorem fold_eq {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C] (F : B ⥤ᵖ C)
    {W P Q X : B} {Z : C} {O : W ⟶ P} {V : P ⟶ Q} {R : W ⟶ Q} {x : Q ⟶ X} {z : F.obj X ⟶ Z}
    (K : O ≫ V ≅ R) :
    (whiskerLeftIso (F.map O) (whiskerRightIso (F.mapComp V x) z ≪≫ α_ _ _ _)).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ((F.mapComp O (V ≫ x)).symm ≪≫
          F.map₂Iso ((α_ _ _ _).symm ≪≫ whiskerRightIso K x)) z =
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((F.mapComp O V).symm ≪≫ F.map₂Iso K) _ ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp R x).symm z := by
  have e : F.map₂ (α_ O V x).inv =
      (F.mapComp _ _).hom ≫ _ ◁ (F.mapComp _ _).hom ≫ (α_ _ _ _).inv ≫
        (F.mapComp _ _).inv ▷ _ ≫ (F.mapComp _ _).inv := by
    rw [← cancel_epi (F.map₂ (α_ O V x).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      F.map₂_associator]
    simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, F.map₂_comp]
  simp [e, F.map₂_whisker_right]

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {L : List PUnit.{o + 1}} {Y : M}

/-- An exchange of two colours on the word of their actions. -/
abbrev exchangeCore {c d : Fin q}
    (p : Carries (shift (act m q c)) (act m q c) (act m q d)) :
    BicatSquare (tensorHom (𝟙 a) (act m q d) ≫ act m q c)
      (tensorHom (𝟙 a) (act m q c) ≫ act m q d) (swapHead a a (slots a q)) (𝟙 _) :=
  (α_ _ _ _).symm ≪≫ p.symm ≪≫ (ρ_ _).symm

/-- A product with two letters in front is the product, then their actions. -/
abbrev pairFold (c d : Fin q) (O : Y ⟶ slots a q) :
    tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ tensorHom (𝟙 a) (act m q d) ≫ act m q c ≅
      cons (act m q c) (cons (act m q d) O) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _) _

/-- An exchange in front of a product is the square of the exchange pasted with that of the
actions. -/
theorem isCompatible_exchangeMove_core {c d : Fin q}
    (p : Carries (shift (act m q c)) (act m q c) (act m q d)) (O : Y ⟶ slots a q) :
    IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
        (swapHeadNat (𝟙 a) (𝟙 a) O).symm (exchangeCore p))
      ((Move.exchange O p).iso ≪≫ (ρ_ _).symm)
      (pairFold c d O) (pairFold d c O) := by
  exact isCompatible_core (swapHeadNat (𝟙 a) (𝟙 a) O)
    (compTensorLeft a _ _) (compTensorLeft a _ _) p

/-- A product with three letters in front as the product, then their actions. -/
abbrev productFold (c d e : Fin q) (O : Y ⟶ slots a q) :
    tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q e)) ≫ tensorHom (𝟙 a) (act m q d) ≫
          act m q c ≅
      cons (act m q c) (cons (act m q d) (cons (act m q e) O)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeftTwice a a _ _) _ ≪≫
    pairFold c d (cons (act m q e) O)

/-- The exchange of the first two of three colours, on the word of their actions. -/
abbrev exchangeSlots {c d : Fin q} (e : Fin q)
    (p : Carries (shift (act m q c)) (act m q c) (act m q d)) :
    BicatSquare
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q e)) ≫ tensorHom (𝟙 a) (act m q d) ≫ act m q c)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q e)) ≫ tensorHom (𝟙 a) (act m q c) ≫ act m q d)
      (swapHead a a (tensorObj a (slots a q))) (𝟙 _) :=
  BicatSquare.paste (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q e)))
    (swapHeadNat (𝟙 a) (𝟙 a) (act m q e)).symm (exchangeCore p)

/-- The exchange of the last two of three colours, on the word of their actions. -/
abbrev exchangeBehind {c d : Fin q} (e : Fin q)
    (p : Carries (shift (act m q c)) (act m q c) (act m q d)) :
    BicatSquare
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q d)) ≫ tensorHom (𝟙 a) (act m q c) ≫ act m q e)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q c)) ≫ tensorHom (𝟙 a) (act m q d) ≫ act m q e)
      (tensorHom (𝟙 a) (swapHead a a (slots a q))) (𝟙 _) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _) _ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (BicatSquare.tensor (BicatSquare.id (𝟙 a)) p).symm _ ≪≫ α_ _ _ _ ≪≫
    (ρ_ _).symm

/-- An exchange of the first two letters of three. -/
theorem isCompatible_exchangeFront {c d : Fin q} (e : Fin q)
    (p : Carries (shift (act m q c)) (act m q c) (act m q d)) (O : Y ⟶ slots a q) :
    IsCompatible
      (BicatSquare.paste
        (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)))
        (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) O)).symm
        (exchangeSlots e p))
      ((Move.exchange (cons (act m q e) O) p).iso ≪≫ (ρ_ _).symm)
      (productFold c d e O) (productFold d c e O) := by
  exact (isCompatible_paste_assoc _ _ _).symm.trans
    (((swapHeadNat_symm_paste a a _ _).pasteRight _).trans
      (isCompatible_exchangeMove_core p (cons (act m q e) O)))

/-- An exchange of the last two letters of three. -/
theorem isCompatible_exchangeBack {c d : Fin q} (e : Fin q)
    (p : Carries (shift (act m q c)) (act m q c) (act m q d)) (O : Y ⟶ slots a q) :
    IsCompatible
      (BicatSquare.paste
        (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)))
        (BicatSquare.tensor (u' := tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
          (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) O).symm)
        (exchangeBehind e p))
      (stepSquare
        ((Move.exchange O p).iso ≪≫ (ρ_ _).symm)
        (Carries.id (act m q e)))
      (productFold e c d O) (productFold e d c O) := by
  have hc := isCompatible_exchangeMove_core p O
  have hT := (isCompatible_compTensorLeft (𝟙 a)
    (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) O) :
      BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
        (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) _ _)
    (exchangeCore p)).trans ((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor hc)
  have hK : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeCore p))
        (Carries.id (act m q e)))
      (exchangeBehind e p)
      (whiskerRightIso (compTensorLeft a _ _).symm _ ≪≫ α_ _ _ _)
      (whiskerRightIso (compTensorLeft a _ _).symm _ ≪≫ α_ _ _ _) := by
    dsimp only [exchangeBehind, exchangeCore, Carries.id]
    rw [tensor_id_eq_leftTensoring, tensor_id_eq_leftTensoring,
      ← leftTensoring_mapId]
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact mapPseudofunctor_core (SymmetricMonoidalHomomorphism.leftTensoring a) p
  have h := (hK.symm.pasteLeft _).trans
    ((isCompatible_paste_assoc _ _ _).symm.trans (hT.pasteRight (Carries.id (act m q e))))
  convert h using 1 <;>
  · simp only [productFold, pairFold, compTensorLeftTwice,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact (fold_eq (SymmetricMonoidalHomomorphism.leftTensoring a) _).symm

/-- Three exchanges of letters agree once the passage of the first two colours goes along the
action of the third. -/
theorem threeExchanges_head {c d e : Fin q} (O : Y ⟶ slots a q)
    {pcd : Carries (shift (act m q c)) (act m q c) (act m q d)}
    {pce : Carries (shift (act m q c)) (act m q c) (act m q e)}
    {pde : Carries (shift (act m q d)) (act m q d) (act m q e)}
    (hp : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pde) pce)
      (BicatSquare.paste pce.shift pde)
      ((swapCarries (act m q c)).comp pcd.shift) pcd) :
    BicatSquare.IsNatural
      (BicatSquare.comp ((Move.exchange (cons (act m q e) O) pcd).iso ≪≫ (ρ_ _).symm)
        (BicatSquare.comp
          (stepSquare ((Move.exchange O pce).iso ≪≫ (ρ_ _).symm) (Carries.id (act m q d)))
          ((Move.exchange (cons (act m q c) O) pde).iso ≪≫ (ρ_ _).symm)))
      (BicatSquare.comp
        (stepSquare ((Move.exchange O pde).iso ≪≫ (ρ_ _).symm) (Carries.id (act m q c)))
        (BicatSquare.comp
          ((Move.exchange (cons (act m q d) O) pce).iso ≪≫ (ρ_ _).symm)
          (stepSquare ((Move.exchange O pcd).iso ≪≫ (ρ_ _).symm) (Carries.id (act m q e)))))
      (swapHeadBraid a a a Y).hom (𝟙 _) := by
  have hs := threeExchanges (swapHeadBraid a a a (slots a q))
    (swapHeadNat (𝟙 a) (𝟙 a) (act m q c)) (swapHeadNat (𝟙 a) (𝟙 a) (act m q d))
    (swapHeadNat (𝟙 a) (𝟙 a) (act m q e)) (compTensorLeft a _ _) (compTensorLeft a _ _)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pcd) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pce)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pde) pcd pce pde hp
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have hΩ := (swapHeadBraid_natural (𝟙 a) (𝟙 a) (𝟙 a) O).isNatural_symm
  simp only [BicatSquare.paste_symm, BicatSquare.tensor_symm, hid] at hΩ
  have h := hΩ.paste hs
  simp only [BicatSquare.comp_paste] at h
  exact h.congr
    ((isCompatible_exchangeFront e pcd O).comp ((isCompatible_exchangeBack d pce O).comp
      (isCompatible_exchangeFront c pde O)))
    ((isCompatible_exchangeBack c pde O).comp ((isCompatible_exchangeFront d pce O).comp
      (isCompatible_exchangeBack e pcd O)))

/-- Three exchanges at the head of an open forest agree once the passage of the first two colours
goes along the action of the third. -/
theorem threeExchanges_forest {c d e : Fin q} (cs : NestColouring q L)
    {pcd : Carries (shift (act m q c)) (act m q c) (act m q d)}
    {pce : Carries (shift (act m q c)) (act m q c) (act m q e)}
    {pde : Carries (shift (act m q d)) (act m q d) (act m q e)}
    (hp : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pde) pce)
      (BicatSquare.paste pce.shift pde)
      ((swapCarries (act m q c)).comp pcd.shift) pcd) :
    BicatSquare.IsNatural
      (BicatSquare.comp (exchangeCell (i := i) (L := PUnit.unit :: L) pcd (e, cs) ≪≫ (ρ_ _).symm)
        (BicatSquare.comp
          (stepSquare (exchangeCell (i := i) pce cs ≪≫ (ρ_ _).symm) (Carries.id (act m q d)))
          (exchangeCell (i := i) (L := PUnit.unit :: L) pde (c, cs) ≪≫ (ρ_ _).symm)))
      (BicatSquare.comp
        (stepSquare (exchangeCell (i := i) pde cs ≪≫ (ρ_ _).symm) (Carries.id (act m q c)))
        (BicatSquare.comp
          (exchangeCell (i := i) (L := PUnit.unit :: L) pce (d, cs) ≪≫ (ρ_ _).symm)
          (stepSquare (exchangeCell (i := i) pcd cs ≪≫ (ρ_ _).symm) (Carries.id (act m q e)))))
      (swapHeadBraid a a a (nest (letterObj a) L)).hom (𝟙 _) :=
  threeExchanges_head (openForest m i q cs) hp

end BordismPresentation.Push.Forest
