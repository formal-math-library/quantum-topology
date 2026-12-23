/-
Two births transposed are two births.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.DropMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange

/-!
# Two births transposed

Transposing the two newest colours keeps births: the cap of the older and the cup of the newer
pass each other as their squares say.

## Main results

* `Push.keepsBirths_transpose`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- Two born cells transposed are two born cells, given the cube of their squares. -/
theorem born_transpose {Z X Y Y₂ I : B} {A : Z ⟶ X} {Dr : X ⟶ I} {O : Z ⟶ I} {U : X ⟶ Y}
    {C : Y ⟶ X} {U' : Y ⟶ Y₂} {C' : Y₂ ⟶ Y} {TU : Y ⟶ Y₂} {TC : Y₂ ⟶ Y} {S : Y₂ ⟶ Y₂}
    (mC : BicatSquare U' U C TC) (nC : BicatSquare C' C TC C) (mU : BicatSquare U U' U TU)
    (nU : BicatSquare C C' TU U) (σc : S ≫ C' ≅ TC ≫ 𝟙 Y) (σu : U' ≫ S ≅ TU)
    (b : 𝟙 X ⟶ U ≫ C) (b' : 𝟙 Y ⟶ U' ≫ C')
    (hbC : C ◁ b ≫ (BicatSquare.paste mC nC).hom = (BicatSquare.id C).hom ≫ b' ▷ C)
    (hbU : U ◁ b' ≫ (BicatSquare.paste mU nU).hom = (BicatSquare.id U).hom ≫ b ▷ U)
    (hΦ : mC ≪≫ whiskerLeftIso U' ((ρ_ TC).symm ≪≫ σc.symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso σu C' = nU.symm)
    (w : O ⟶ A ≫ Dr) (d : C' ≫ C ≫ Dr ≅ S ≫ C' ≫ C ≫ Dr)
    (hd : d = (α_ _ _ _).symm ≪≫ whiskerRightIso (nC.symm ≪≫
      whiskerRightIso ((ρ_ TC).symm ≪≫ σc.symm) C ≪≫ α_ _ _ _) Dr ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso S (α_ _ _ _)) :
    ((w ≫ A ◁ ((λ_ Dr).inv ≫ b ▷ Dr ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (A ≫ U) ◁ ((λ_ (C ≫ Dr)).inv ≫ b' ▷ (C ≫ Dr) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
      ((A ≫ U) ≫ U') ◁ d.hom ≫ (α_ _ _ _).inv ≫
        (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso A (whiskerLeftIso U σu ≪≫ mU.symm) ≪≫
          (α_ _ _ _).symm).hom ▷ (C' ≫ C ≫ Dr) =
    (w ≫ A ◁ ((λ_ Dr).inv ≫ b ▷ Dr ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
        (A ≫ U) ◁ ((λ_ (C ≫ Dr)).inv ≫ b' ▷ (C ≫ Dr) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
  subst hd
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hbC hbU
  have hb₁ : b' ▷ C ⊗≫ U' ◁ nC.inv ⊗≫ 𝟙 ((U' ≫ TC) ≫ C) =
      𝟙 (𝟙 Y ≫ C) ⊗≫ C ◁ b ⊗≫ mC.hom ▷ C ⊗≫ 𝟙 ((U' ≫ TC) ≫ C) := by
    calc
      _ = 𝟙 (𝟙 Y ≫ C) ⊗≫ (((ρ_ C).hom ≫ (λ_ C).inv) ≫ b' ▷ C) ⊗≫ U' ◁ nC.inv ⊗≫
            𝟙 ((U' ≫ TC) ≫ C) := by bicategory
      _ = 𝟙 (𝟙 Y ≫ C) ⊗≫ C ◁ b ⊗≫ mC.hom ▷ C ⊗≫ U' ◁ (nC.hom ≫ nC.inv) ⊗≫
            𝟙 ((U' ≫ TC) ≫ C) := by
        rw [← hbC]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hb₂ : b ▷ U ⊗≫ U ◁ nU.inv ⊗≫ mU.inv ▷ C' ⊗≫ 𝟙 (U ≫ U' ≫ C') =
      𝟙 (𝟙 X ≫ U) ⊗≫ U ◁ b' ⊗≫ 𝟙 (U ≫ U' ≫ C') := by
    calc
      _ = 𝟙 (𝟙 X ≫ U) ⊗≫ (((ρ_ U).hom ≫ (λ_ U).inv) ≫ b ▷ U) ⊗≫ U ◁ nU.inv ⊗≫
            mU.inv ▷ C' ⊗≫ 𝟙 (U ≫ U' ≫ C') := by bicategory
      _ = 𝟙 (𝟙 X ≫ U) ⊗≫ U ◁ b' ⊗≫ mU.hom ▷ C' ⊗≫ U ◁ (nU.hom ≫ nU.inv) ⊗≫
            mU.inv ▷ C' ⊗≫ 𝟙 (U ≫ U' ≫ C') := by
        rw [← hbU]; bicategory
      _ = 𝟙 (𝟙 X ≫ U) ⊗≫ U ◁ b' ⊗≫ (mU.hom ≫ mU.inv) ▷ C' ⊗≫ 𝟙 (U ≫ U' ≫ C') := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hΦ' : mC.hom ⊗≫ U' ◁ σc.inv ⊗≫ σu.hom ▷ C' = 𝟙 (C ≫ U) ⊗≫ nU.inv := by
    calc
      _ = 𝟙 (C ≫ U) ⊗≫ (mC ≪≫ whiskerLeftIso U' ((ρ_ TC).symm ≪≫ σc.symm) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso σu C').hom := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
      _ = _ := by rw [hΦ, Iso.symm_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = w ⊗≫ A ◁ b ▷ Dr ⊗≫ A ◁ U ◁ (b' ▷ C ⊗≫ U' ◁ nC.inv ⊗≫ 𝟙 ((U' ≫ TC) ≫ C)) ▷ Dr ⊗≫
          A ◁ U ◁ U' ◁ σc.inv ▷ (C ≫ Dr) ⊗≫ A ◁ U ◁ σu.hom ▷ (C' ≫ C ≫ Dr) ⊗≫
            A ◁ mU.inv ▷ (C' ≫ C ≫ Dr) ⊗≫ 𝟙 _ := by bicategory
    _ = w ⊗≫ A ◁ b ▷ Dr ⊗≫ A ◁ U ◁ C ◁ b ▷ Dr ⊗≫
          A ◁ U ◁ (mC.hom ⊗≫ U' ◁ σc.inv ⊗≫ σu.hom ▷ C') ▷ (C ≫ Dr) ⊗≫
            A ◁ mU.inv ▷ (C' ≫ C ≫ Dr) ⊗≫ 𝟙 _ := by rw [hb₁]; bicategory
    _ = w ⊗≫ A ◁ (b ▷ 𝟙 X ≫ (U ≫ C) ◁ b) ▷ Dr ⊗≫ A ◁ U ◁ nU.inv ▷ (C ≫ Dr) ⊗≫
          A ◁ mU.inv ▷ (C' ≫ C ≫ Dr) ⊗≫ 𝟙 _ := by rw [hΦ']; bicategory
    _ = w ⊗≫ A ◁ b ▷ Dr ⊗≫ A ◁ (b ▷ U ⊗≫ U ◁ nU.inv ⊗≫ mU.inv ▷ C' ⊗≫ 𝟙 (U ≫ U' ≫ C')) ▷
          (C ≫ Dr) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [hb₂]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The transposition of the two newest colours keeps births. -/
theorem keepsBirths_transpose (q : ℕ) :
    (DropMove.ofMove (Forest.ColourMap.transpose D.mul q) (Forest.addTranspose D.unit q)
      (Forest.transposeDrop D.counit q).hom).KeepsBirths :=
  born_transpose (Forest.cupHeadNat D.unit (Forest.capHead D.counit (Forest.slots D.obj q)))
    (Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q)))
    (Forest.cupHeadNat D.unit (Forest.cupHead D.unit (Forest.slots D.obj q)))
    (Forest.capHeadNat D.counit (Forest.cupHead D.unit (Forest.slots D.obj q)))
    (Forest.capSlide D.counit (Forest.slots D.obj q))
    (Forest.cupSwap D.unit (Forest.slots D.obj q))
    (Forest.bornCell D.nu _) (Forest.bornCell D.nu _)
    (Forest.bornCell_natural D.nu _) (Forest.bornCell_natural D.nu _)
    (Forest.exchangeCupCap_eq D.unit D.counit _) (births D q) _ rfl

end BordismPresentation.Push
