/-
A pair in front of a letter, read behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Related

/-!
# A letter passes a pair

A pair at the head behind a letter, with the two exchanges of that letter past the colours of the
pair, is the pair at the head of the letter and what follows it.

## Main results

* `Push.agrees_pairPast`: the two moves agree along the slide of the letter past the pair.
-/

universe o w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

section Abstract

variable {B : Type u} [Bicategory.{w, v} B]

/-- The passages which a letter makes past a pair cancel, between any cells. -/
theorem pairLetter_atoms {W₀ W₁ W₂ W₃ X₀ X₁ X₂ X₃ : B} {K : W₀ ⟶ W₁} {S' S : W₁ ⟶ W₁}
    {k : W₀ ⟶ W₁} {T : W₁ ⟶ X₂} {U₁ : W₀ ⟶ X₁} {KX kX' : X₁ ⟶ X₂} {SX' SX : X₂ ⟶ X₂}
    {T₂ : W₁ ⟶ X₃} {Q₂ : X₂ ⟶ X₃} {s : X₃ ⟶ X₃} {p₁ : X₃ ⟶ W₂} {A₁ : X₃ ⟶ X₁}
    {p₂ : X₂ ⟶ X₀} {Q : X₀ ⟶ W₂} {A : W₂ ⟶ W₃} {p : X₁ ⟶ W₃} {kX : W₃ ⟶ X₀}
    {G : X₂ ⟶ X₁} {F' : W₁ ⟶ W₂} {F : W₁ ⟶ X₀}
    (cq : F' ≅ F ≫ Q) (Mp : F ≅ T ≫ p₂) (MQ : T₂ ≅ T ≫ Q₂) (E : S ≫ T ≅ T ≫ SX)
    (νO : T ≫ SX' ≅ S' ≫ T) (νQ : Q₂ ≫ s ≅ SX' ≫ Q₂)
    (P : Q₂ ≫ p₁ ≅ (SX ≫ p₂) ≫ Q) (pc : A₁ ≫ p ≅ (s ≫ p₁) ≫ A) (J : G ≅ Q₂ ≫ A₁)
    (N : K ≫ T ≅ U₁ ≫ KX) (slL : K ≫ S' ≫ S ≅ k) (slX : KX ≫ SX' ≫ SX ≅ kX')
    (nO : U₁ ≫ kX' ≅ k ≫ T) (np : p ≫ kX ≅ kX' ≫ p₂)
    (hs : 𝟙 _ ⊗≫ (K ≫ S') ◁ E.hom ⊗≫ K ◁ νO.inv ▷ SX ⊗≫ N.hom ▷ (SX' ≫ SX) ⊗≫
      U₁ ◁ slX.hom = slL.hom ▷ T ⊗≫ nO.inv) :
    𝟙 _ ⊗≫ K ◁ S' ◁ (S ◁ cq.hom) ▷ A ⊗≫
        (K ≫ S' ≫ S) ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        (K ≫ S') ◁ E.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        (K ≫ S' ≫ T) ◁ P.inv ▷ A ⊗≫
        (K ≫ S') ◁ (MQ.inv ≫ MQ.hom) ▷ (p₁ ≫ A) ⊗≫
        K ◁ νO.inv ▷ (Q₂ ≫ p₁ ≫ A) ⊗≫
        (K ≫ T) ◁ νQ.inv ▷ (p₁ ≫ A) ⊗≫
        K ◁ MQ.inv ▷ (s ≫ p₁ ≫ A) ⊗≫
        (K ≫ T₂) ◁ pc.inv ⊗≫
        K ◁ MQ.hom ▷ (A₁ ≫ p) ⊗≫
        (K ≫ T) ◁ J.inv ▷ p ⊗≫
        N.hom ▷ (G ≫ p) ⊗≫
        (U₁ ≫ KX) ◁ (J.hom ▷ p ⊗≫ Q₂ ◁ pc.hom ⊗≫ νQ.hom ▷ (p₁ ≫ A) ⊗≫ SX' ◁ P.hom ▷ A) ⊗≫
        U₁ ◁ slX.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ =
      slL.hom ▷ (F' ≫ A) ⊗≫ k ◁ cq.hom ▷ A ⊗≫ k ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        nO.inv ▷ (p₂ ≫ Q ≫ A) ⊗≫ U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 ((U₁ ≫ p) ≫ kX ≫ Q ≫ A) := by
  calc
    _ = 𝟙 _ ⊗≫ K ◁ S' ◁ (S ◁ cq.hom) ▷ A ⊗≫
        (K ≫ S' ≫ S) ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        (K ≫ S') ◁ E.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        ((K ≫ S' ≫ T) ◁ (P.inv ▷ A) ≫ (K ◁ νO.inv) ▷ ((Q₂ ≫ p₁) ≫ A)) ⊗≫
        (K ≫ T) ◁ νQ.inv ▷ (p₁ ≫ A) ⊗≫
        K ◁ (MQ.inv ▷ ((s ≫ p₁) ≫ A) ≫ T₂ ◁ pc.inv) ⊗≫
        K ◁ MQ.hom ▷ (A₁ ≫ p) ⊗≫
        (K ≫ T) ◁ J.inv ▷ p ⊗≫
        (N.hom ▷ (G ≫ p) ≫
          (U₁ ≫ KX) ◁ (J.hom ▷ p ⊗≫ Q₂ ◁ pc.hom ⊗≫ νQ.hom ▷ (p₁ ≫ A) ⊗≫
            SX' ◁ P.hom ▷ A)) ⊗≫
        U₁ ◁ slX.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id MQ]; bicategory
    _ = 𝟙 _ ⊗≫ K ◁ S' ◁ (S ◁ cq.hom) ▷ A ⊗≫
        (K ≫ S' ≫ S) ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        (K ≫ S') ◁ E.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        K ◁ νO.inv ▷ (SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ P.inv ▷ A ⊗≫
        (K ≫ T) ◁ νQ.inv ▷ (p₁ ≫ A) ⊗≫
        (K ≫ T ≫ Q₂) ◁ pc.inv ⊗≫
        K ◁ (MQ.inv ≫ MQ.hom) ▷ (A₁ ≫ p) ⊗≫
        (K ≫ T) ◁ (J.inv ≫ J.hom) ▷ p ⊗≫
        (K ≫ T ≫ Q₂) ◁ pc.hom ⊗≫
        (K ≫ T) ◁ νQ.hom ▷ (p₁ ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ P.hom ▷ A ⊗≫
        N.hom ▷ (SX' ≫ SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ slX.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange N.hom, whisker_exchange (K ◁ νO.inv) (P.inv ▷ A),
        ← whisker_exchange MQ.inv pc.inv]
      bicategory
    _ = 𝟙 _ ⊗≫ K ◁ S' ◁ (S ◁ cq.hom) ▷ A ⊗≫
        (K ≫ S' ≫ S) ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        (K ≫ S') ◁ E.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        K ◁ νO.inv ▷ (SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ P.inv ▷ A ⊗≫
        (K ≫ T) ◁ νQ.inv ▷ (p₁ ≫ A) ⊗≫
        (K ≫ T ≫ Q₂) ◁ (pc.inv ≫ pc.hom) ⊗≫
        (K ≫ T) ◁ νQ.hom ▷ (p₁ ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ P.hom ▷ A ⊗≫
        N.hom ▷ (SX' ≫ SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ slX.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id MQ, Iso.inv_hom_id J]; bicategory
    _ = 𝟙 _ ⊗≫ K ◁ S' ◁ (S ◁ cq.hom) ▷ A ⊗≫
        (K ≫ S' ≫ S) ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        (K ≫ S') ◁ E.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        K ◁ νO.inv ▷ (SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ P.inv ▷ A ⊗≫
        (K ≫ T) ◁ (νQ.inv ≫ νQ.hom) ▷ (p₁ ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ P.hom ▷ A ⊗≫
        N.hom ▷ (SX' ≫ SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ slX.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id pc]; bicategory
    _ = 𝟙 _ ⊗≫ K ◁ S' ◁ (S ◁ cq.hom) ▷ A ⊗≫
        (K ≫ S' ≫ S) ◁ Mp.hom ▷ (Q ≫ A) ⊗≫
        (K ≫ S') ◁ E.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        K ◁ νO.inv ▷ (SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        (K ≫ T ≫ SX') ◁ (P.inv ≫ P.hom) ▷ A ⊗≫
        N.hom ▷ (SX' ≫ SX ≫ p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ slX.hom ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id νQ]; bicategory
    _ = 𝟙 _ ⊗≫ (K ≫ S' ≫ S) ◁ (cq.hom ▷ A ⊗≫ Mp.hom ▷ (Q ≫ A)) ⊗≫
        (𝟙 ((K ≫ S' ≫ S) ≫ T) ⊗≫ (K ≫ S') ◁ E.hom ⊗≫ K ◁ νO.inv ▷ SX ⊗≫ N.hom ▷ (SX' ≫ SX) ⊗≫
          U₁ ◁ slX.hom) ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id P]; bicategory
    _ = 𝟙 ((K ≫ S' ≫ S) ≫ F' ≫ A) ⊗≫ ((K ≫ S' ≫ S) ◁ (cq.hom ▷ A ⊗≫ Mp.hom ▷ (Q ≫ A)) ≫
          slL.hom ▷ ((T ≫ p₂) ≫ Q ≫ A)) ⊗≫
        nO.inv ▷ (p₂ ≫ Q ≫ A) ⊗≫
        U₁ ◁ np.inv ▷ (Q ≫ A) ⊗≫ 𝟙 _ := by
      rw [hs]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable (Φ : B ⥤ᵖ B)

/-- A letter past a pair, in any bicategory with an endofunctor putting a letter in front. -/
theorem pairLetter_eq {L X : B} {O : L ⟶ X} {p A Q : Φ.obj X ⟶ X} {kL : L ⟶ Φ.obj (Φ.obj L)}
    {kX : X ⟶ Φ.obj (Φ.obj X)} {kL' : Φ.obj L ⟶ Φ.obj (Φ.obj (Φ.obj L))}
    {kX' : Φ.obj X ⟶ Φ.obj (Φ.obj (Φ.obj X))} {sL : Φ.obj (Φ.obj L) ⟶ Φ.obj (Φ.obj L)}
    {sX : Φ.obj (Φ.obj X) ⟶ Φ.obj (Φ.obj X)}
    {sL' : Φ.obj (Φ.obj (Φ.obj L)) ⟶ Φ.obj (Φ.obj (Φ.obj L))}
    {sX' : Φ.obj (Φ.obj (Φ.obj X)) ⟶ Φ.obj (Φ.obj (Φ.obj X))}
    (νO : Φ.map (Φ.map O) ≫ sX ≅ sL ≫ Φ.map (Φ.map O))
    (νQ : Φ.map (Φ.map Q) ≫ sX ≅ sX' ≫ Φ.map (Φ.map Q))
    (νO' : Φ.map (Φ.map (Φ.map O)) ≫ sX' ≅ sL' ≫ Φ.map (Φ.map (Φ.map O)))
    (νOQ : Φ.map (Φ.map (Φ.map O ≫ Q)) ≫ sX ≅ sL' ≫ Φ.map (Φ.map (Φ.map O ≫ Q)))
    (n : O ≫ kX ≅ kL ≫ Φ.map (Φ.map O)) (nO : Φ.map O ≫ kX' ≅ kL' ≫ Φ.map (Φ.map (Φ.map O)))
    (np : p ≫ kX ≅ kX' ≫ Φ.map (Φ.map p))
    (nOp : (Φ.map O ≫ p) ≫ kX ≅ kL' ≫ Φ.map (Φ.map (Φ.map O ≫ p)))
    (pc : Φ.map A ≫ p ≅ (sX ≫ Φ.map p) ≫ A) (pd : Φ.map Q ≫ p ≅ (sX ≫ Φ.map p) ≫ Q)
    (slL : Φ.map kL ≫ sL' ≫ Φ.map sL ≅ kL') (slX : Φ.map kX ≫ sX' ≫ Φ.map sX ≅ kX')
    (hQ : νOQ = Canon.BicatSquare.changeSides
      ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (Φ.mapComp (Φ.map O) Q).symm)
      ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (Φ.mapComp (Φ.map O) Q).symm)
      (Canon.BicatSquare.comp νO' νQ))
    (hp : nOp = Canon.BicatSquare.changeSides (Iso.refl _)
      ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (Φ.mapComp (Φ.map O) p).symm)
      (Canon.BicatSquare.comp nO np))
    (hs : Φ.map O ◁ slX.hom ≫ nO.hom =
      ((α_ _ _ _).symm ≪≫
          whiskerRightIso ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso n ≪≫ Φ.mapComp _ _)
            (sX' ≫ Φ.map sX) ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso νO' _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso νO ≪≫ Φ.mapComp _ _) ≪≫
            (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm).hom ≫
        slL.hom ▷ Φ.map (Φ.map (Φ.map O))) :
    let e₂ : sL ≫ Φ.map (Φ.map O ≫ p) ≫ Q ≅ Φ.map (Φ.map O ≫ Q) ≫ p :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ (Φ.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso νO.symm _ ≪≫ α_ _ _ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ pd.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Φ.mapComp _ _).symm _
    let e₁ : sL' ≫ Φ.map (Φ.map (Φ.map O ≫ Q) ≫ p) ≫ A ≅
        Φ.map (Φ.map (Φ.map O ≫ Q) ≫ A) ≫ p :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ (Φ.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso νOQ.symm _ ≪≫ α_ _ _ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ pc.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Φ.mapComp _ _).symm _
    let both : (sL' ≫ Φ.map sL) ≫ Φ.map (Φ.map (Φ.map O ≫ p) ≫ Q) ≫ A ≅
        Φ.map (Φ.map (Φ.map O ≫ Q) ≫ A) ≫ p :=
      α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso e₂) _) ≪≫ e₁
    let π₁ : kL ≫ Φ.map (Φ.map O ≫ Q) ≫ A ≅ O ≫ kX ≫ Φ.map Q ≫ A :=
      whiskerLeftIso _ (whiskerRightIso (Φ.mapComp _ _) _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _
    let shifted : Φ.map kX ≫ (sX' ≫ Φ.map (sX ≫ Φ.map p)) ≅ p ≫ kX :=
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (Φ.mapComp _ _).symm).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso slX _ ≪≫ np.symm
    let pdShift : Φ.map (Φ.map Q) ≫ sX ≫ Φ.map p ≅ (sX' ≫ Φ.map (sX ≫ Φ.map p)) ≫ Φ.map Q :=
      (α_ _ _ _).symm ≪≫ whiskerRightIso νQ _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso pd ≪≫ Φ.mapComp _ _) ≪≫
          (α_ _ _ _).symm
    let carried : Φ.map (kX ≫ Φ.map Q ≫ A) ≫ p ≅ p ≫ kX ≫ Φ.map Q ≫ A :=
      whiskerRightIso (Φ.mapComp _ _).symm.symm p ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso _
            (whiskerRightIso (Φ.mapComp _ _).symm.symm p ≪≫
              (α_ _ _ _ ≪≫ whiskerLeftIso _ pc ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso pdShift _ ≪≫ α_ _ _ _) ≪≫
              whiskerLeftIso (sX' ≫ Φ.map (sX ≫ Φ.map p)) (Iso.refl (Φ.map Q ≫ A))) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso shifted _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso p (Iso.refl (kX ≫ Φ.map Q ≫ A))
    let lifted : Φ.map kL ≫ Φ.map (Φ.map (Φ.map O ≫ Q) ≫ A) ≫ p ≅
        (Φ.map O ≫ p) ≫ kX ≫ Φ.map Q ≫ A :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso π₁ ≪≫ Φ.mapComp _ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ carried ≪≫ (α_ _ _ _).symm
    (α_ _ _ _ ≪≫ whiskerLeftIso _ both ≪≫ lifted).hom =
      (whiskerRightIso slL _ ≪≫
        whiskerLeftIso _ (whiskerRightIso (Φ.mapComp _ _) _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso nOp.symm _ ≪≫ α_ _ _ _).hom := by
  intro e₂ e₁ both π₁ shifted pdShift carried lifted
  dsimp only [e₂, e₁, both, π₁, shifted, pdShift, carried, lifted]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator,
    Canon.BicatSquare.map₂_associator_inv, Category.assoc, Iso.refl_hom,
    Bicategory.whiskerLeft_id, Category.comp_id]
  simp only [Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
  let MQ : Φ.map (Φ.map (Φ.map O ≫ Q)) ≅ Φ.map (Φ.map (Φ.map O)) ≫ Φ.map (Φ.map Q) :=
    Φ.map₂Iso (Φ.mapComp (Φ.map O) Q) ≪≫ Φ.mapComp _ _
  let Mp : Φ.map (Φ.map (Φ.map O ≫ p)) ≅ Φ.map (Φ.map (Φ.map O)) ≫ Φ.map (Φ.map p) :=
    Φ.map₂Iso (Φ.mapComp (Φ.map O) p) ≪≫ Φ.mapComp _ _
  let E : Φ.map sL ≫ Φ.map (Φ.map (Φ.map O)) ≅ Φ.map (Φ.map (Φ.map O)) ≫ Φ.map sX :=
    (Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso νO.symm ≪≫ Φ.mapComp _ _
  let N : Φ.map kL ≫ Φ.map (Φ.map (Φ.map O)) ≅ Φ.map O ≫ Φ.map kX :=
    (Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso n.symm ≪≫ Φ.mapComp _ _
  have hQ' : νOQ.inv = sL' ◁ MQ.hom ⊗≫ νO'.inv ▷ Φ.map (Φ.map Q) ⊗≫
      Φ.map (Φ.map (Φ.map O)) ◁ νQ.inv ⊗≫ MQ.inv ▷ sX := by
    rw [hQ]
    simp only [MQ, Canon.BicatSquare.changeSides, Canon.BicatSquare.comp, Iso.trans_inv,
      Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
    bicategory
  have hp' : nOp.inv = kL' ◁ Mp.hom ⊗≫ nO.inv ▷ Φ.map (Φ.map p) ⊗≫ Φ.map O ◁ np.inv ⊗≫
      𝟙 _ := by
    rw [hp]
    simp only [Mp, Canon.BicatSquare.changeSides, Canon.BicatSquare.comp, Iso.trans_inv,
      Iso.symm_inv, Iso.refl_hom, Iso.trans_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv]
    bicategory
  have hs' : 𝟙 _ ⊗≫ (Φ.map kL ≫ sL') ◁ E.hom ⊗≫ Φ.map kL ◁ νO'.inv ▷ Φ.map sX ⊗≫
      N.hom ▷ (sX' ≫ Φ.map sX) ⊗≫ Φ.map O ◁ slX.hom =
        slL.hom ▷ Φ.map (Φ.map (Φ.map O)) ⊗≫ nO.inv := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at hs
    refine Eq.trans (Eq.trans ?_ hs) ?_
    · simp only [E, N, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
        PrelaxFunctor.map₂Iso_inv]
      bicategory
    · bicategory
  rw [hQ', hp']
  let P : Φ.map (Φ.map Q) ≫ Φ.map p ≅ (Φ.map sX ≫ Φ.map (Φ.map p)) ≫ Φ.map Q :=
    (Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso pd ≪≫ Φ.mapComp _ _ ≪≫
      whiskerRightIso (Φ.mapComp _ _) _
  refine Eq.trans ?_ ((pairLetter_atoms (U₁ := Φ.map O) (p := p) (A := A) (kX := kX)
    (Φ.mapComp (Φ.map (Φ.map O ≫ p)) Q) Mp MQ E
    νO' νQ P pc (Φ.mapComp (Φ.map Q) A) N slL slX nO np hs').trans ?_)
  · calc
      _ = 𝟙 _ ⊗≫ Φ.map kL ◁ sL' ◁ (Φ.map sL ◁ (Φ.mapComp (Φ.map (Φ.map O ≫ p)) Q).hom) ▷ A ⊗≫
          (Φ.map kL ≫ sL' ≫ Φ.map sL) ◁ Mp.hom ▷ (Φ.map Q ≫ A) ⊗≫
          (Φ.map kL ≫ sL') ◁ E.hom ▷ (Φ.map (Φ.map p) ≫ Φ.map Q ≫ A) ⊗≫
          (Φ.map kL ≫ sL' ≫ Φ.map (Φ.map (Φ.map O))) ◁ P.inv ▷ A ⊗≫
          (Φ.map kL ≫ sL') ◁ MQ.inv ▷ (Φ.map p ≫ A) ⊗≫
          (Φ.map kL ≫ sL') ◁ ((Φ.mapComp (Φ.map (Φ.map O ≫ Q)) p).inv ≫
            (Φ.mapComp (Φ.map (Φ.map O ≫ Q)) p).hom) ▷ A ⊗≫
          (Φ.map kL ≫ sL') ◁ MQ.hom ▷ (Φ.map p ≫ A) ⊗≫
          Φ.map kL ◁ νO'.inv ▷ (Φ.map (Φ.map Q) ≫ Φ.map p ≫ A) ⊗≫
          (Φ.map kL ≫ Φ.map (Φ.map (Φ.map O))) ◁ νQ.inv ▷ (Φ.map p ≫ A) ⊗≫
          Φ.map kL ◁ MQ.inv ▷ (sX ≫ Φ.map p ≫ A) ⊗≫
          (Φ.map kL ≫ Φ.map (Φ.map (Φ.map O ≫ Q))) ◁ pc.inv ⊗≫
          Φ.map kL ◁ ((Φ.mapComp (Φ.map (Φ.map O ≫ Q)) A).inv ≫
            (Φ.mapComp (Φ.map (Φ.map O ≫ Q)) A).hom) ▷ p ⊗≫
          Φ.map kL ◁ MQ.hom ▷ (Φ.map A ≫ p) ⊗≫
          (Φ.map kL ≫ Φ.map (Φ.map (Φ.map O))) ◁ (Φ.mapComp (Φ.map Q) A).inv ▷ p ⊗≫
          N.hom ▷ (Φ.map (Φ.map Q ≫ A) ≫ p) ⊗≫
          Φ.map O ◁ ((Φ.mapComp kX (Φ.map Q ≫ A)).inv ≫
            (Φ.mapComp kX (Φ.map Q ≫ A)).hom) ▷ p ⊗≫
          (Φ.map O ≫ Φ.map kX) ◁ ((Φ.mapComp (Φ.map Q) A).hom ▷ p ⊗≫
            Φ.map (Φ.map Q) ◁ pc.hom ⊗≫ νQ.hom ▷ (Φ.map p ≫ A) ⊗≫ sX' ◁ P.hom ▷ A) ⊗≫
          Φ.map O ◁ slX.hom ▷ (Φ.map (Φ.map p) ≫ Φ.map Q ≫ A) ⊗≫
          Φ.map O ◁ np.inv ▷ (Φ.map Q ≫ A) ⊗≫ 𝟙 _ := by
        simp only [MQ, Mp, E, N, P, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
          PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, whiskerRightIso_hom,
          whiskerRightIso_inv]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id (Φ.mapComp (Φ.map (Φ.map O ≫ Q)) p),
          Iso.inv_hom_id (Φ.mapComp (Φ.map (Φ.map O ≫ Q)) A),
          Iso.inv_hom_id (Φ.mapComp kX (Φ.map Q ≫ A))]
        clear_value MQ Mp E N P
        bicategory
  · clear_value MQ E N P
    simp only [Mp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom]
    bicategory

end Abstract

section Letters

open Canon Canon.SymmetricMonoidalBicategoryData
open SymmetricMonoidalHomomorphism (leftTensoring)

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q : ℕ}
  (k : Canon.SymmetricMonoidalBicategoryData.unit ⟶ tensorObj a a) {x c d : Fin q}
  {L : List PUnit.{o + 1}} (cs : NestColouring q L)

/-- The square of an exchange at a composite behind both of its factors. -/
theorem swapHeadNat_compTensorLeft {b u v z : M} (f : u ⟶ v) (g : v ⟶ z) :
    swapHeadNat (𝟙 a) (𝟙 b) (f ≫ g) =
      BicatSquare.changeSides (compTensorLeftTwice a b f g) (compTensorLeftTwice b a f g)
        (BicatSquare.comp (swapHeadNat (𝟙 a) (𝟙 b) f) (swapHeadNat (𝟙 a) (𝟙 b) g)) := by
  rw [BicatSquare.eq_changeSides (p := tensorIso (λ_ (𝟙 a)) (tensorIso (λ_ (𝟙 b)) (Iso.refl _)))
      (q := tensorIso (λ_ (𝟙 b)) (tensorIso (λ_ (𝟙 a)) (Iso.refl _)))
      (swapHeadNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (𝟙 (f ≫ g))),
    swapHeadNat_comp, BicatSquare.changeSides_changeSides]
  congr 1 <;> simp only [compTensorLeftTwice, compTensorLeft, Iso.trans_assoc,
    Forest.tensorIso_trans_tensorIso, Iso.refl_trans, Iso.trans_refl]

/-- **A letter passes a pair.** -/
theorem agrees_pairPast
    (pc : Forest.Carries (Forest.shift (Forest.act m q x)) (Forest.act m q x) (Forest.act m q c))
    (pd : Forest.Carries (Forest.shift (Forest.act m q x)) (Forest.act m q x) (Forest.act m q d)) :
    Move.Agrees
      ((((Move.exchange (Forest.openForest m i q cs) pd).lift (p := Forest.act m q c)).comp
          (Move.exchange (cons (Forest.act m q d) (Forest.openForest m i q cs)) pc)).comp
        ⟨tensorHom (𝟙 a) (coevHead k (nest (Forest.letterObj a) L)),
          Forest.liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (c, d, cs))
            (cs' := cs) x (Forest.pairCarriesOf k pc pd) (Forest.pairCell (i := i) k c d cs)⟩)
      ⟨coevHead k (nest (Forest.letterObj a) (PUnit.unit :: L)),
        Forest.pairCell (i := i) (L := PUnit.unit :: L) k c d (x, cs)⟩ := by
  refine ⟨coevHeadSlide k a (nest (Forest.letterObj a) L), Iso.ext ?_⟩
  simp only [Move.comp, Move.lift, Move.exchange, Forest.liftCellMap, Forest.pairCell,
    Forest.pairCarriesOf, Forest.pairShiftCarries, Forest.shiftTwice, Forest.Carries.comp,
    Forest.Carries.shift,
    BicatSquare.changeSides, BicatSquare.comp, BicatSquare.paste,
    Forest.tensor_id_eq_leftTensoring, BicatSquare.mapPseudofunctor,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  refine pairLetter_eq (leftTensoring a)
    (swapHeadNat (𝟙 a) (𝟙 a) (Forest.openForest m i q cs))
    (swapHeadNat (𝟙 a) (𝟙 a) (Forest.act m q d))
    (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) (Forest.openForest m i q cs)))
    (swapHeadNat (𝟙 a) (𝟙 a) (cons (Forest.act m q d) (Forest.openForest m i q cs)))
    (coevHeadNat k (Forest.openForest m i q cs))
    (coevHeadNat k (tensorHom (𝟙 a) (Forest.openForest m i q cs)))
    (coevHeadNat k (Forest.act m q x))
    (coevHeadNat k (cons (Forest.act m q x) (Forest.openForest m i q cs))) pc pd
    (coevHeadSlide k a (nest (Forest.letterObj a) L)) (coevHeadSlide k a (Forest.slots a q))
    ?hQ ?hp ?hs
  case hQ =>
    rw [swapHeadNat_compTensorLeft (tensorHom (𝟙 a) (Forest.openForest m i q cs))
      (Forest.act m q d)]
    simp only [compTensorLeftTwice, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  case hp =>
    rw [coevHeadNat_comp, ← compTensorLeft_eq]
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  case hs =>
    have h := coevHeadSlide_natural k (𝟙 a) (Forest.openForest m i q cs)
    simp only [BicatSquare.IsCompatible, BicatSquare.paste, Forest.tensor_id_eq_leftTensoring,
      BicatSquare.mapPseudofunctor] at h
    exact h

end Letters

end BordismPresentation.Push
