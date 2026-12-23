/-
Two cups exchanged with the slots they act on.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange

/-!
# Two cups in either order

A cup followed by a second one is the second followed by the first, in two ways: by the square of
the second cup, and by that of the first and the exchanges past both.  These agree: between units
they are structural cells, and both are natural in the two cups.

## Main results

* `Push.Forest.exchangeCupCup_eq`: the two ways agree.
* `Push.Forest.isCompatible_cupSlide_cupSwap`, `Push.Forest.isCompatible_capSlide_cupSwap`: a cup
  and a cap past another cup by the exchange.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b a' b' c : M}

/-- Two cups exchanged by the square of the first and the exchange of the factors. -/
def exchangeCupCup (i : unit ⟶ a) (z : unit ⟶ b) (c : M) :
    cupHead z c ≫ cupHead i (tensorObj b c) ≅ cupHead i c ≫ tensorHom (𝟙 a) (cupHead z c) :=
  whiskerLeftIso _ ((λ_ _).symm ≪≫ cupPassing i b c) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (cupHeadNat z (cupHead i c)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerRightIso ((λ_ _).symm ≪≫ cupPassing z a c) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (swapHeadInvolution a b c) ≪≫ ρ_ _)

section Natural

variable {X Y : M} {i : unit ⟶ a} {i' : unit ⟶ a'} {z : unit ⟶ b} {z' : unit ⟶ b'}
  {g : a ⟶ a'} {f : b ⟶ b'} (sI : BicatSquare i i' (𝟙 (unit : M)) g)
  (sZ : BicatSquare z z' (𝟙 (unit : M)) f)

/-- The exchange of two cups is natural in both. -/
theorem exchangeCupCup_natural (F : X ⟶ Y) :
    IsCompatible (BicatSquare.paste (cupNat sZ F) (cupNat sI (tensorHom f F)))
      (BicatSquare.paste (cupNat sI F) (BicatSquare.tensor (BicatSquare.id g) (cupNat sZ F)))
      (exchangeCupCup i z X) (exchangeCupCup i' z' Y) := by
  dsimp only [exchangeCupCup]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupPassing_natural sI f F
      | exact cupPassing_natural sZ g F
      | exact (isCompatible_cupNat sZ (cupNat sI F)).symm
      | exact swapHeadInvolution_natural _ _ _
      | exact isCompatible_paste_id _
      | exact (isCompatible_paste_id _).symm
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

end Natural

/-- Between units the two exchanges agree, as structural cells do. -/
theorem exchangeCupCup_unit (c : M) :
    exchangeCupCup (𝟙 (unit : M)) (𝟙 (unit : M)) c =
      cupHeadNat (𝟙 (unit : M)) (cupHead (𝟙 (unit : M)) c) := by
  let c' := CobordismLow.Named.letter (fun _ : Unit => c) ()
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (exchangeCupCup (𝟙 unit) (𝟙 unit) c')
    (cupHeadNat (𝟙 unit) (cupHead (𝟙 unit) c'))))

/-- **Two cups exchanged by either square agree.** -/
theorem exchangeCupCup_eq (i : unit ⟶ a) (z : unit ⟶ b) (c : M) :
    exchangeCupCup i z c = cupHeadNat i (cupHead z c) := by
  have h₁ : exchangeCupCup (𝟙 (unit : M)) z c =
      cupHeadNat (𝟙 (unit : M)) (cupHead z c) := by
    let sZ : BicatSquare (𝟙 (unit : M)) z (𝟙 (unit : M)) z := Iso.refl _
    let sI := BicatSquare.idSides (𝟙 (unit : M))
    have h := exchangeCupCup_natural sI sZ (𝟙 c)
    rw [exchangeCupCup_unit] at h
    exact isCompatible_eq_snd (Iso.refl _) h (isCompatible_cupNat sI (cupNat sZ (𝟙 c)))
  let sI : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i := Iso.refl _
  let sZ := BicatSquare.idSides z
  have h := exchangeCupCup_natural sI sZ (𝟙 c)
  rw [h₁] at h
  exact isCompatible_eq_snd (Iso.refl _) h (isCompatible_cupNat sI (cupNat sZ (𝟙 c)))

/-- A cup passes another as the exchange of their slots says. -/
theorem isCompatible_cupSlide_cupSwap (i z : unit ⟶ a) (X : M) :
    IsCompatible
      (BicatSquare.paste (cupHeadNat z (cupHead i X))
        (Iso.symm (cupSlide i X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
            (cupHead i (tensorObj a X))))
      (Iso.symm (cupHeadNat i (cupHead z X)) :
        BicatSquare (cupHead z X) (tensorHom (𝟙 a) (cupHead z X)) (cupHead i X)
          (cupHead i (tensorObj a X)))
      (ρ_ _) (cupSwap z X) := by
  have e : exchangeCupCup i z X = whiskerLeftIso _ ((λ_ _).symm ≪≫ cupSlide i X) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (cupHeadNat z (cupHead i X)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (cupSwap z X) := rfl
  rw [show cupHeadNat i (cupHead z X) = exchangeCupCup i z X from
    (exchangeCupCup_eq i z X).symm, e]
  simp only [IsCompatible]
  generalize cupHeadNat z (cupHead i X) = N, cupSlide i X = C, cupSwap z X = S
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ cupHead i X ◁ (S.hom ≫ S.inv) ⊗≫ N.hom ▷ swapHead a a X ⊗≫
          cupHead z X ◁ C.inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A cap passes a cup as the exchange of their slots says. -/
theorem isCompatible_capSlide_cupSwap (e : a ⟶ unit) (z : unit ⟶ a) (X : M) :
    IsCompatible
      (BicatSquare.paste (cupHeadNat z (capHead e X))
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X))))
      (Iso.symm (capHeadNat e (cupHead z X)) :
        BicatSquare (tensorHom (𝟙 a) (cupHead z X)) (cupHead z X) (capHead e X)
          (capHead e (tensorObj a X)))
      (cupSwap z X) (ρ_ _) := by
  have h : exchangeCupCap z e X = cupHeadNat z (capHead e X) ≪≫
      whiskerLeftIso _ ((ρ_ _).symm ≪≫ (capSlide e X).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (cupSwap z X) _ := rfl
  rw [show Iso.symm (capHeadNat e (cupHead z X)) = exchangeCupCap z e X from
    (exchangeCupCap_eq z e X).symm, h]
  simp only [IsCompatible]
  generalize cupHeadNat z (capHead e X) = N, capSlide e X = C, cupSwap z X = S
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  bicategory

end BordismPresentation.Push.Forest
