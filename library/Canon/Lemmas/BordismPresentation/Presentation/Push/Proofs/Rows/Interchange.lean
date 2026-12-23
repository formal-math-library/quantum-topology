/-
The two reorders of two pairs of different colours cancel.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BlockSlides
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.OpenDetects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.PairCubes
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitInvolution

/-!
# Two pairs of different colours change places twice

A pair behind two letters is the pair at the head with the exchange of the pairs of letters, and
two exchanges absorbed by inserted pairs cancel by coherence.  So the two reorders of neighbouring
pairs of different colours cancel on the added colours, and, when the pairs are natural maps of
colours, already as cells of the slots.

## Main results

* `Push.addAll_pairNat_cancel`: the two passages cancel on the added colours.
* `Push.pairNat_cancel`: the two passages cancel, for natural pairs.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- Two interchanges of inserted pairs which absorb two exchanges cancel. -/
theorem cancel_interchanges {B : Type*} [Bicategory B] {W W₂ W₄ Q : B} {cL : W ⟶ W₂}
    {cN cH : W₂ ⟶ W₄} {s : W₄ ⟶ W₄} {O : W ⟶ Q} {A A' : W₄ ⟶ Q} {Y Z : Q ⟶ Q}
    (K : cL ≫ cN ≅ cL ≫ cH) (R : cH ≫ s ≅ cN) (E : s ≫ A' ≅ A) (F : s ≫ A ≅ A')
    (I : s ≫ s ≅ 𝟙 W₄) (φ : (cL ≫ cN) ≫ A ≅ O ≫ Y) (φ' : (cL ≫ cN) ≫ A' ≅ O ≫ Z)
    (π : Y ⟶ Z) (π' : Z ⟶ Y)
    (h : K.hom ▷ A ≫ (α_ _ _ _).hom ≫ cL ◁ (cH ◁ E.inv ≫ (α_ _ _ _).inv ≫ R.hom ▷ A') ≫
        (α_ _ _ _).inv ≫ φ'.hom = φ.hom ≫ O ◁ π)
    (h' : K.hom ▷ A' ≫ (α_ _ _ _).hom ≫ cL ◁ (cH ◁ F.inv ≫ (α_ _ _ _).inv ≫ R.hom ▷ A) ≫
        (α_ _ _ _).inv ≫ φ.hom = φ'.hom ≫ O ◁ π')
    (hI : s ◁ F.hom ≫ E.hom = (α_ _ _ _).inv ≫ I.hom ▷ A ≫ (λ_ _).hom)
    (hT : cL ◁ (cN ◁ I.hom ≫ (ρ_ _).hom) = (whiskerLeftIso cL (α_ cN s s).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso K s ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso cL R) s ≪≫ α_ _ _ _ ≪≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso K s ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso cL R)).hom) :
    O ◁ π ≫ O ◁ π' = 𝟙 (O ≫ Y) := by
  let T : cL ≫ cN ≫ s ⟶ cL ≫ cN :=
    (α_ _ _ _).inv ≫ K.hom ▷ s ≫ (α_ _ _ _).hom ≫ cL ◁ R.hom
  have hI' : s ◁ F.inv = E.hom ≫ (λ_ _).inv ≫ I.inv ▷ A ≫ (α_ _ _ _).hom := by
    have e : (whiskerLeftIso s F ≪≫ E).inv =
        ((α_ _ _ _).symm ≪≫ whiskerRightIso I A ≪≫ λ_ _).inv := by
      congr 1
      exact Iso.ext hI
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
      Category.assoc] at e
    rw [← Iso.inv_comp_eq]
    exact e
  rw [← cancel_epi φ.hom, ← Category.assoc, ← h, Category.comp_id]
  simp only [Category.assoc]
  rw [← h']
  calc
    _ = 𝟙 _ ⊗≫ (K.hom ▷ A ≫ (cL ≫ cH) ◁ E.inv) ⊗≫ cL ◁ R.hom ▷ A' ⊗≫
          (K.hom ▷ A' ≫ (cL ≫ cH) ◁ F.inv) ⊗≫ cL ◁ R.hom ▷ A ⊗≫ φ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (cL ≫ cN) ◁ E.inv ⊗≫
          (T ▷ A' ≫ (cL ≫ cN) ◁ F.inv) ⊗≫ T ▷ A ⊗≫ φ.hom := by
      rw [← whisker_exchange, ← whisker_exchange]; dsimp [T]; bicategory
    _ = 𝟙 _ ⊗≫ (cL ≫ cN) ◁ (E.inv ≫ s ◁ F.inv) ⊗≫ T ▷ (s ≫ A) ⊗≫ T ▷ A ⊗≫ φ.hom := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (cL ≫ cN) ◁ I.inv ▷ A ⊗≫
          (whiskerLeftIso cL (α_ cN s s).symm ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso K s ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso cL R) s ≪≫ α_ _ _ _ ≪≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso K s ≪≫
                α_ _ _ _ ≪≫ whiskerLeftIso cL R)).hom ▷ A ⊗≫ φ.hom := by
      rw [hI', Iso.inv_hom_id_assoc]
      dsimp [T, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ (cL ≫ cN) ◁ (I.inv ≫ I.hom) ▷ A ⊗≫ φ.hom := by rw [← hT]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- An inserted pair absorbs the exchange of the pairs of letters by the two slides. -/
theorem coevHeadTwiceBlockSwap_slides (k : unit ⟶ tensorObj D.obj D.obj)
    (L : List PUnit.{u + 1}) :
    coevHeadTwiceBlockSwap (letterValue D) k (a := PUnit.unit) (b := PUnit.unit) L =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadNat k (coevHead k (nest (letterValue D) L))) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (whiskerLeftIso _
              (passesBlockSwap D.obj D.obj (nest (letterValue D) L)).symm ≪≫
            Forest.slideTwice k (nest (letterValue D) L)) := by
  simp only [coevHeadTwiceBlockSwap, passesBlockSwap, comp₃TensorLeft, Forest.slideTwice]
  generalize coevHeadNat k (coevHead k (nest (letterValue D) L)) = K
  generalize swapHeadNat (𝟙 D.obj) (𝟙 D.obj)
    (swapHead D.obj D.obj (nest (letterValue D) L)) = σ
  generalize compTensorLeft D.obj (tensorHom (𝟙 D.obj) (coevHead k (nest (letterValue D) L)))
    (swapHead D.obj D.obj (tensorObj D.obj (nest (letterValue D) L)) ≫
      tensorHom (𝟙 D.obj) (swapHead D.obj D.obj (nest (letterValue D) L))) = C
  generalize compTensorLeft D.obj (swapHead D.obj D.obj (tensorObj D.obj (nest (letterValue D) L)))
    (tensorHom (𝟙 D.obj) (swapHead D.obj D.obj (nest (letterValue D) L))) = C₀
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv]
  bicategory

/-- A pair behind two letters of another colour is the pair in front, with the exchanges. -/
theorem pairBehind_eq {L : List PUnit.{u + 1}} {a c : Fin q} (cs : NestColouring q L) :
    pairBehind D a a c c cs =
      whiskerLeftIso _ (whiskerRightIso
          (passesBlockSwap D.obj D.obj (nest (letterValue D) L)).symm _ ≪≫
            Forest.exchangePairTwice (Forest.pass D.mul D.assoc D.braid q c a) cs).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _
            (passesBlockSwap D.obj D.obj (nest (letterValue D) L)).symm ≪≫
          Forest.slideTwice (D.unit ≫ D.comul) (nest (letterValue D) L)) _ ≪≫
        Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a a
          (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs) := by
  simp only [pairBehind]
  erw [Forest.liftCellMap_twice]
  generalize Forest.exchangePairTwice (Forest.pass D.mul D.assoc D.braid q c a) cs = E
  generalize passesBlockSwap D.obj D.obj (nest (letterValue D) L) = P
  generalize Forest.slideTwice (D.unit ≫ D.comul) (nest (letterValue D) L) = S
  generalize Forest.pairCell (i := D.unit) (m := D.mul) (D.unit ≫ D.comul) a a
    (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs) = C
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerRightIso_inv]
  dsimp only [nest, letterValue, Forest.letterObj]
  simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← Bicategory.whiskerLeft_comp,
    Iso.hom_inv_id, Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- Two inserted pairs absorb the cancellation of two exchanges as they absorb each exchange. -/
theorem absorbTwice_slides (k : unit ⟶ tensorObj D.obj D.obj) :
    coevHead k (nest (letterValue D) ([] : List PUnit.{u + 1})) ◁
        (coevHead k (nest (letterValue D) [PUnit.unit, PUnit.unit]) ◁
          ((blockSwapInvolution PUnit.unit PUnit.unit []).eval (letterValue D)).hom ≫ (ρ_ _).hom) =
      (absorbTwice PUnit.unit PUnit.unit k ([] : List PUnit.{u + 1})
        (obj := letterValue D)).hom := by
  have h₀ := respectsGauge_involution_nil (obj := letterValue D) (a := PUnit.unit)
    (b := PUnit.unit) k isCompatible_unitsSquare_twice
  simp only [RespectsGauge, pairsGauge, pairsHom, pairList, SwapWord.double] at h₀
  simp only [absorbTwice]
  generalize coevHeadTwiceBlockSwap (letterValue D) k ([] : List PUnit.{u + 1}) = T at h₀ ⊢
  generalize (blockSwapInvolution PUnit.unit PUnit.unit ([] : List PUnit.{u + 1})).eval
    (letterValue D) = θ at h₀ ⊢
  refine Canon.whiskerLeft_injective_of_iso
    (λ_ (𝟙 (nest (letterValue D) ([] : List PUnit.{u + 1})))) ?_
  dsimp [whiskerLeftIso, whiskerRightIso] at h₀ ⊢
  refine Eq.trans ?_ (Eq.trans (congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _) h₀) ?_) <;> bicategory

/-- The passages of two different colours are flips of one another. -/
theorem pass_eq_flip {c d : Fin q} (h : c ≠ d) :
    Forest.pass D.mul D.assoc D.braid q d c = (Forest.pass D.mul D.assoc D.braid q c d).flip := by
  simp only [Forest.pass, dif_neg h, dif_neg h.symm]
  exact Forest.passDistinct_symm D.mul c d h

/-- **Two pairs of different colours put into the added colours change places twice by nothing.** -/
theorem addAll_pairNat_cancel {a c : Fin q} (h : c ≠ a) :
    Forest.addAll D.unit q ◁ ((ColourMap.pair D a a).pairNat c c).hom ≫
        Forest.addAll D.unit q ◁ ((ColourMap.pair D c c).pairNat a a).hom = 𝟙 _ := by
  let k := D.unit ≫ D.comul
  let cs : NestColouring q ([] : List PUnit.{1}) := PUnit.unit
  let p := Forest.pass D.mul D.assoc D.braid q c a
  let W := nest (letterValue D) ([] : List PUnit.{1})
  let R := whiskerLeftIso (tensorHom (𝟙 D.obj) (tensorHom (𝟙 D.obj) (coevHead k W)))
    (passesBlockSwap D.obj D.obj W).symm ≪≫ Forest.slideTwice k W
  have h₁ := pairCell_interchange D a a c c cs
  have h₂ := pairCell_interchange D c c a a cs
  simp only [twoPairsBehind, pairBehind_eq] at h₁ h₂
  erw [Forest.exchangePairTwice_eq] at h₁ h₂
  have hI := congrArg Iso.hom (Forest.blockExchangeCell_flip (i := D.unit) p cs)
  have hT := absorbTwice_slides D k
  simp only [absorbTwice, coevHeadTwiceBlockSwap_slides] at hT
  rw [pass_eq_flip D h] at h₂
  refine cancel_interchanges (coevHeadNat k (coevHead k W)) R
    (Forest.blockExchangeCell (i := D.unit) p cs)
    (Forest.blockExchangeCell (i := D.unit) p.flip cs)
    ((blockSwapInvolution PUnit.unit PUnit.unit []).eval (letterValue D))
    (twoPairsFront D a a c c cs) (twoPairsFront D c c a a cs) _ _ ?_ ?_ hI hT
  · refine Eq.trans ?_ h₁
    simp only [twoPairsFront, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc]
    dsimp only [k, W, R, p]
    simp [nest, letterValue]
  · refine Eq.trans ?_ h₂
    simp only [twoPairsFront, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc]
    dsimp only [k, W, R, p]
    simp [nest, letterValue]

/-- The passage of two pairs of single colours respects what each colour carries. -/
theorem respects_pairNat {a c : Fin q} (hc : (ColourMap.pair D c c).IsNatural D.assoc D.leftUnit)
    (y : Fin q) :
    Forest.Respects ((ColourMap.pair D c c).pairNat a a)
      (((ColourMap.pair D c c).carries y).comp ((ColourMap.pair D a a).carries y))
      (((ColourMap.pair D a a).carries y).comp ((ColourMap.pair D c c).carries y)) := by
  refine Forest.respects_of_isCompatible ?_
  have h := Forest.isCompatible_pairCarriesOf (D.unit ≫ D.comul)
    (hc.isCompatible_pass D.braid y a (fun e => e)) (hc.isCompatible_pass D.braid y a (fun e => e))
  rw [← pairPass_eq] at h
  exact h

/-- **The passages of two pairs of different colours, one way and back, cancel.** -/
theorem pairNat_cancel {a c : Fin q} (h : c ≠ a)
    (ha : (ColourMap.pair D a a).IsNatural D.assoc D.leftUnit)
    (hc : (ColourMap.pair D c c).IsNatural D.assoc D.leftUnit) :
    (ColourMap.pair D a a).pairNat c c ≪≫ (ColourMap.pair D c c).pairNat a a = Iso.refl _ := by
  refine Forest.eq_refl_of_respects D.rightUnit
    (fun y => ((ColourMap.pair D a a).carries y).comp ((ColourMap.pair D c c).carries y))
    (fun y => (respects_pairNat D ha y).trans (respects_pairNat D hc y)) ?_
  exact (Bicategory.whiskerLeft_comp _ _ _).trans (addAll_pairNat_cancel D h)

end BordismPresentation.Push
