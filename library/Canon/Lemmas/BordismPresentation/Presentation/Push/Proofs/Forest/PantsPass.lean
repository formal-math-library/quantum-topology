/-
Two multiplications pass each other naturally in both.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassLayers

/-!
# Two multiplications pass each other

A multiplication acting on one of two slots passes one acting on the other by the square of the
first, behind a slide.  Moving both to the other slots, or passing in the other order, gives two
cells, natural in the two multiplications.

## Main definitions

* `Push.Forest.passBack`, `Push.Forest.passAct`, `Push.Forest.passFlip`.
* `Push.Forest.passPairFirst`, `Push.Forest.passPairLast`: the two cells.

## Main results

* `Push.Forest.passPair_eq`: the two cells are equal.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.ArrowPair Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Defs

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] {b c d x y z : M}

/-- A multiplication moved back past a factor. -/
def passBack (m : tensorObj b c ⟶ d) (x X : M) :
    BicatSquare (swapHead b x (tensorObj c X) ≫ tensorHom (𝟙 x) (pantsOf m X))
      (pantsOf m (tensorObj x X)) (tensorHom (𝟙 b) (swapHead x c X)) (swapHead x d X) :=
  (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution b x _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ passSlide m x X) ≪≫ (α_ _ _ _).symm

/-- A multiplication on the newest slot carries one on the second slot. -/
def passAct (m : tensorObj b c ⟶ d) (n : tensorObj x y ⟶ z) (X : M) :
    BicatSquare (swapHead b x (tensorObj c (tensorObj y X)) ≫
        tensorHom (𝟙 x) (pantsOf m (tensorObj y X)))
      (pantsOf m (tensorObj z X))
      (tensorHom (𝟙 b) (swapHead x c (tensorObj y X) ≫ tensorHom (𝟙 c) (pantsOf n X)))
      (swapHead x d (tensorObj y X) ≫ tensorHom (𝟙 d) (pantsOf n X)) :=
  BicatSquare.changeSides (compTensorLeft b _ _) (Iso.refl _)
    (BicatSquare.comp (passBack m x (tensorObj y X)) (pantsOfNat m (pantsOf n X)))

/-- A passage read in the other order. -/
def passFlip {B B' C D : M} {P : tensorObj x (tensorObj b C) ⟶ B} {F : B ⟶ D}
    {Q : tensorObj b (tensorObj x C) ⟶ B'} {G : B' ⟶ D}
    (e : BicatSquare (swapHead x b C ≫ Q) F P G) :
    BicatSquare (swapHead b x C ≫ P) G Q F :=
  (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution b x _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ e.symm) ≪≫ (α_ _ _ _).symm

/-- Both multiplications move to the other slots, then pass. -/
def passPairFirst (m : tensorObj b c ⟶ d) (n : tensorObj x y ⟶ z) (X : M) :=
  whiskerLeftIso (tensorHom (𝟙 b) (tensorHom (𝟙 x) (swapHead c y X)))
      (passFlip (passAct n m X)) ≪≫
    BicatSquare.paste
      (BicatSquare.paste (swapHeadNat (𝟙 b) (𝟙 x) (swapHead c y X))
        (BicatSquare.tensor (BicatSquare.id (𝟙 x)) (passSwap m y X)))
      (passBack n d X)

/-- Both multiplications pass, then move to the other slots. -/
def passPairLast (m : tensorObj b c ⟶ d) (n : tensorObj x y ⟶ z) (X : M) :=
  BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 b)) (passBack n c X))
      (passSwap m z X) ≪≫
    whiskerRightIso (passAct m n X) (swapHead d z X)

end Defs

section Natural

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A multiplication moved back is compatible. -/
theorem isCompatiblePair_passBack {b c d : ArrowPair M} (m : tensorObj b c ⟶ d)
    (x X : ArrowPair M) : IsCompatiblePair (passBack m x X).hom := by
  have := isCompatiblePair_passSlide m x X
  dsimp only [passBack]
  infer_instance

/-- A multiplication carrying another is compatible. -/
theorem isCompatiblePair_passAct {b c d x y z : ArrowPair M} (m : tensorObj b c ⟶ d)
    (n : tensorObj x y ⟶ z) (X : ArrowPair M) : IsCompatiblePair (passAct m n X).hom := by
  have := isCompatiblePair_passBack m x (tensorObj y X)
  dsimp only [passAct, pantsOfNat, BicatSquare.paste, BicatSquare.tensor, BicatSquare.id,
    BicatSquare.comp, BicatSquare.changeSides]
  infer_instance

/-- Moving first is compatible. -/
theorem isCompatiblePair_passPairFirst {b c d x y z : ArrowPair M} (m : tensorObj b c ⟶ d)
    (n : tensorObj x y ⟶ z) (X : ArrowPair M) : IsCompatiblePair (passPairFirst m n X).hom := by
  have := isCompatiblePair_passAct n m X
  have := isCompatiblePair_passSwap m y X
  have := isCompatiblePair_passBack n d X
  dsimp only [passPairFirst, passFlip, BicatSquare.paste, BicatSquare.tensor, BicatSquare.id]
  infer_instance

/-- Passing first is compatible. -/
theorem isCompatiblePair_passPairLast {b c d x y z : ArrowPair M} (m : tensorObj b c ⟶ d)
    (n : tensorObj x y ⟶ z) (X : ArrowPair M) : IsCompatiblePair (passPairLast m n X).hom := by
  have := isCompatiblePair_passAct m n X
  have := isCompatiblePair_passSwap m z X
  have := isCompatiblePair_passBack n c X
  dsimp only [passPairLast, BicatSquare.paste, BicatSquare.tensor, BicatSquare.id]
  infer_instance

/-- At identities the two cells agree, as structural cells do. -/
theorem passPair_id (b c x y X : M) :
    passPairFirst (𝟙 (tensorObj b c)) (𝟙 (tensorObj x y)) X =
      passPairLast (𝟙 (tensorObj b c)) (𝟙 (tensorObj x y)) X := by
  let l := CobordismLow.Named.letter fun o : Option (Bool × Bool) =>
    o.elim X fun t => cond t.1 (cond t.2 b c) (cond t.2 x y)
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (passPairFirst (𝟙 (tensorObj (l (some (true, true))) (l (some (true, false)))))
      (𝟙 (tensorObj (l (some (false, true))) (l (some (false, false))))) (l none))
    (passPairLast (𝟙 (tensorObj (l (some (true, true))) (l (some (true, false)))))
      (𝟙 (tensorObj (l (some (false, true))) (l (some (false, false))))) (l none))))

/-- Five nested identities are the identity. -/
def tensorIdFive (b x c y X : M) :
    tensorHom (𝟙 b) (tensorHom (𝟙 x) (tensorHom (𝟙 c) (tensorHom (𝟙 y) (𝟙 X)))) ≅
      𝟙 (tensorObj b (tensorObj x (tensorObj c (tensorObj y X)))) :=
  tensorIso (Iso.refl _) (tensorIdThree x c y X) ≪≫ tensorId b _

set_option maxHeartbeats 2000000 in
-- The components of the pairs unfold to the cells.
/-- **Two multiplications pass in one way**, whether they move before or after. -/
theorem passPair_eq {b c d x y z : M} (m : tensorObj b c ⟶ d) (n : tensorObj x y ⟶ z) (X : M) :
    passPairFirst m n X = passPairLast m n X := by
  let B : ArrowPair M := ⟨b, b, 𝟙 b⟩
  let C : ArrowPair M := ⟨c, c, 𝟙 c⟩
  let P : ArrowPair M := ⟨x, x, 𝟙 x⟩
  let Q : ArrowPair M := ⟨y, y, 𝟙 y⟩
  let X' : ArrowPair M := ⟨X, X, 𝟙 X⟩
  let m' : tensorObj B C ⟶ (⟨tensorObj b c, d, m⟩ : ArrowPair M) :=
    ⟨𝟙 (tensorObj b c), m, whiskerRightIso (tensorId b c) m⟩
  let n' : tensorObj P Q ⟶ (⟨tensorObj x y, z, n⟩ : ArrowPair M) :=
    ⟨𝟙 (tensorObj x y), n, whiskerRightIso (tensorId x y) n⟩
  have := isCompatiblePair_passPairFirst m' n' X'
  have := isCompatiblePair_passPairLast m' n' X'
  refine Iso.ext (right_eq_of_left_eq (η := passPairFirst m' n' X')
    (θ := passPairLast m' n' X') ?_ (k := 𝟙 _) (λ_ _ ≪≫ tensorIdFive b x c y X))
  exact congrArg Iso.hom (passPair_id b c x y X)

end Natural

end BordismPresentation.Push.Forest
