/-
Two cups at the head in either order.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPantsPass

/-!
# Two cups in either order

Two new slots exchanged are the two cups in the other order, in two ways: the later cup moved
behind the earlier one, or the earlier one slid past the later.  These agree: between units they
are structural cells, and both are natural in the two cups.

## Main results

* `Push.Forest.twoCups_eq`: the two ways agree.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- Two cups exchanged, the later moved behind the earlier. -/
def twoCupsMoved (i : unit ⟶ a) (j : unit ⟶ b) (c : M) :
    (cupHead j c ≫ cupHead i (tensorObj b c)) ≫ swapHead a b c ≅
      cupHead i c ≫ cupHead j (tensorObj a c) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (cupMoved i b c) ≪≫ (cupHeadNat j (cupHead i c)).symm

/-- Two cups exchanged, the earlier slid past the later. -/
def twoCupsPassed (i : unit ⟶ a) (j : unit ⟶ b) (c : M) :
    (cupHead j c ≫ cupHead i (tensorObj b c)) ≫ swapHead a b c ≅
      cupHead i c ≫ cupHead j (tensorObj a c) :=
  whiskerRightIso (cupHeadNat i (cupHead j c)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((cupPassing j a c).symm ≪≫ λ_ _)

section Natural

variable {a' b' X Y : M} {i : unit ⟶ a} {i' : unit ⟶ a'} {j : unit ⟶ b} {j' : unit ⟶ b'}
  {g : a ⟶ a'} {f : b ⟶ b'} (sI : BicatSquare i i' (𝟙 (unit : M)) g)
  (sJ : BicatSquare j j' (𝟙 (unit : M)) f)

/-- The cups exchanged by moving the later one are natural in both. -/
theorem twoCupsMoved_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.paste (cupNat sJ F) (cupNat sI (tensorHom f F)))
        (swapHeadNat g f F))
      (BicatSquare.paste (cupNat sI F) (cupNat sJ (tensorHom g F)))
      (twoCupsMoved i j X) (twoCupsMoved i' j' Y) := by
  dsimp only [twoCupsMoved]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupMoved_natural sI f F
      | exact (isCompatible_cupNat sJ (cupNat sI F)).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _

/-- The cups exchanged by sliding the earlier one are natural in both. -/
theorem twoCupsPassed_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.paste (cupNat sJ F) (cupNat sI (tensorHom f F)))
        (swapHeadNat g f F))
      (BicatSquare.paste (cupNat sI F) (cupNat sJ (tensorHom g F)))
      (twoCupsPassed i j X) (twoCupsPassed i' j' Y) := by
  dsimp only [twoCupsPassed]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (cupPassing_natural sJ g F).symm
      | exact isCompatible_cupNat sI (cupNat sJ F)
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _

end Natural

/-- Between units the two ways agree, as structural cells do. -/
theorem twoCups_unit (c : M) :
    twoCupsMoved (𝟙 (unit : M)) (𝟙 (unit : M)) c =
      twoCupsPassed (𝟙 (unit : M)) (𝟙 (unit : M)) c := by
  let c' := CobordismLow.Named.letter (fun _ : Unit => c) ()
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (twoCupsMoved (𝟙 unit) (𝟙 unit) c')
    (twoCupsPassed (𝟙 unit) (𝟙 unit) c')))

/-- **Two cups are exchanged in one way.** -/
theorem twoCups_eq (i : unit ⟶ a) (j : unit ⟶ b) (c : M) :
    twoCupsMoved i j c = twoCupsPassed i j c := by
  have h₁ : twoCupsMoved (𝟙 (unit : M)) j c = twoCupsPassed (𝟙 (unit : M)) j c := by
    let sI := BicatSquare.idSides (𝟙 (unit : M))
    let sJ : BicatSquare (𝟙 (unit : M)) j (𝟙 (unit : M)) j := Iso.refl _
    have h := twoCupsMoved_natural sI sJ (𝟙 c)
    rw [twoCups_unit] at h
    exact isCompatible_eq_snd (Iso.refl _) h (twoCupsPassed_natural sI sJ (𝟙 c))
  let sI : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i := Iso.refl _
  let sJ := BicatSquare.idSides j
  have h := twoCupsMoved_natural sI sJ (𝟙 c)
  rw [h₁] at h
  exact isCompatible_eq_snd (Iso.refl _) h (twoCupsPassed_natural sI sJ (𝟙 c))

end BordismPresentation.Push.Forest
