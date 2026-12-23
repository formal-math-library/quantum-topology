/-
Exchanges of two of three slots carrying a triply shifted action.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CellNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeComposites

/-!
# Exchanges of slots and a triply shifted action

A triply shifted action is a word of three exchanges followed by the action.  The two exchanges
of neighbours among the three new slots carry it to itself by a square of the word pasted with the
square of the exchange past the action.

## Main definitions

* `Push.Forest.shiftWord`, `Push.Forest.shiftThrice`, `Push.Forest.swapOuter`,
  `Push.Forest.swapInner`.

## Main results

* `Push.Forest.isCompatible_swapOuter`, `Push.Forest.isCompatible_swapInner`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}

variable (a X) in
/-- The exchanges which bring a factor past three slots. -/
abbrev shiftWord :
    tensorObj a (tensorObj a (tensorObj a (tensorObj a X))) ⟶
      tensorObj a (tensorObj a (tensorObj a (tensorObj a X))) :=
  swapHead a a (tensorObj a (tensorObj a X)) ≫ tensorHom (𝟙 a) (swapPair a a a X)

/-- A triply shifted action as a word of exchanges and the action. -/
def shiftThrice (p : tensorObj a X ⟶ X) :
    shiftWord a X ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) ≅
      Forest.shift (Forest.shift (Forest.shift p)) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (shiftTwice p))

variable (a X) in
/-- The word of exchanges regrouped. -/
def regroupWord :
    (swapHead a a (tensorObj a (tensorObj a X)) ≫
        tensorHom (𝟙 a) (swapHead a a (tensorObj a X))) ≫
      tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)) ≅ shiftWord a X :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _)

variable (a X) in
/-- The exchange of the two newest of three slots, at the word. -/
def swapOuter :
    BicatSquare (shiftWord a X) (shiftWord a X)
      (tensorHom (𝟙 a) (swapHead a a (tensorObj a X)))
      (swapHead a a (tensorObj a (tensorObj a X))) :=
  BicatSquare.changeEnds (regroupWord a X) (regroupWord a X)
    (BicatSquare.paste (swapPast a (tensorObj a X))
      (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X)).symm)

variable (a X) in
/-- The exchange of the two older of three slots, at the word. -/
abbrev swapInner :
    BicatSquare (shiftWord a X) (shiftWord a X)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)))
      (tensorHom (𝟙 a) (swapHead a a (tensorObj a X))) :=
  BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapPast a X))

/-- The two ways of reading a triply shifted action from its word agree. -/
theorem regroupWord_shiftThrice (p : tensorObj a X ⟶ X) :
    (whiskerRightIso (regroupWord a X) _ ≪≫ shiftThrice p).hom =
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeftTwice a a _ _) ≪≫
        shiftTwice (Forest.shift p)).hom := by
  have hA := compTensorLeft_assoc a (swapHead a a (tensorObj a X))
    (tensorHom (𝟙 a) (swapHead a a X)) (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
  have hN := HomFunctor.compTensorLeft_natural_right a (swapHead a a (tensorObj a X))
    (compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p)).hom
  simp only [regroupWord, shiftThrice, shiftTwice, compTensorLeftTwice, swapPair] at hA hN ⊢
  generalize compTensorLeft a (swapHead a a (tensorObj a X))
    (tensorHom (𝟙 a) (swapHead a a X)) = C₁ at hA ⊢
  generalize compTensorLeft a (swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X))
    (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) = C₂ at hA ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) (swapHead a a X))
    (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) = C₃ at hA ⊢
  generalize compTensorLeft a (swapHead a a (tensorObj a X))
    (tensorHom (𝟙 a) (swapHead a a X) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) = C₄ at hA hN ⊢
  generalize compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p) = C₅ at hN ⊢
  generalize compTensorLeft a (swapHead a a (tensorObj a X))
    (tensorHom (𝟙 a) (Forest.shift p)) = C₆ at hN ⊢
  have split : ∀ {f g h : tensorObj a (tensorObj a (tensorObj a X)) ⟶ tensorObj a (tensorObj a X)}
      (η : f ≅ g) (θ : g ≅ h), (tensorIso (Iso.refl (𝟙 a)) (η ≪≫ θ)).hom =
        tensorHom₂ (𝟙 (𝟙 a)) η.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) θ.hom := fun η θ => by
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]; rfl
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, split,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  have hA' := congrArg (fun t => swapHead a a (tensorObj a (tensorObj a X)) ◁ t) hA
  have hN' := congrArg (fun t => swapHead a a (tensorObj a (tensorObj a X)) ◁ t) hN
  simp only [Bicategory.whiskerLeft_comp] at hA' hN'
  rw [associator_naturality_middle_assoc, reassoc_of% hA', ← hN']
  bicategory

/-- The exchange of the two newest of three slots carries a triply shifted action. -/
theorem isCompatible_swapOuter (p : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapOuter a X)
        (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) p)).symm)
      (swapCarries (Forest.shift p)) (shiftThrice p) (shiftThrice p) := by
  have h₁ := (((BicatSquare.isCompatible_changeEnds (regroupWord a X) (regroupWord a X)
    (BicatSquare.paste (swapPast a (tensorObj a X))
      (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X)).symm)).symm.pasteRight
        (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) p)).symm).trans
    ((isCompatible_paste_assoc _ _ _).trans
      (((swapHeadNat_symm_paste a a (swapHead a a X) (tensorHom (𝟙 a) p)).pasteLeft _).trans
        (BicatSquare.isCompatible_changeEnds (shiftTwice (Forest.shift p))
          (shiftTwice (Forest.shift p)) _))))
  have e : ∀ {A B C : tensorObj a (tensorObj a (tensorObj a (tensorObj a X))) ⟶
        tensorObj a (tensorObj a (tensorObj a X))} (x : A ≅ B) (y : B ≅ C) (z : A ≅ C),
      (x ≪≫ y).hom = z.hom → y = x.symm ≪≫ z := fun x y z h => by
    rw [← Iso.ext h]; simp
  have k := e _ _ _ (regroupWord_shiftThrice p)
  rw [k]
  exact h₁

/-- The exchange of the two older of three slots carries a triply shifted action. -/
theorem isCompatible_swapInner (p : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapInner a X)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) p).symm))
      (swapCarries p).shift (shiftThrice p) (shiftThrice p) :=
  (isCompatible_paste_assoc _ _ _).trans
    (((isCompatible_compTensorLeft _ _ _).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
        (BicatSquare.isCompatible_changeEnds (shiftTwice p) (shiftTwice p) _))).pasteLeft _)

end BordismPresentation.Push.Forest
