/-
Twists of the segments of three inputs of a multiplication.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Loops

/-!
# Twists of segments of three inputs

A multiplication `m : A ⊗ A → A` has on three inputs the product `(m ⊗ 1) ≫ m`.  A loop of `A`
acts on each input, on the product of the first two, on that of the last two (read through the
associator), on that of the first and third (read through the braiding of the first two) and on
the output.  The actions at the inputs and at the output commute with all 2-cells.

## Main definitions

* `BordismPresentation.Planar.leftProduct`: the product of three inputs.
* `BordismPresentation.Planar.leftInner`, `rightInner`, `rightOuter`: cells of `m` put in a place
  of a product of three inputs.
* `BordismPresentation.Planar.atLeft`, `skipFirst`: change of bracketing and of order.

## Main results

* `leftInner_firstLoop`, `atLeft_rightInner_firstLoop` and their companions: the loops of the
  inputs.
* `atLeft_rightOuter_secondLoop`: the loop at the product of the last two inputs.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {A : B}
  (m : S.tensorObj A A ⟶ A)

/-- The product of three inputs, bracketed to the left. -/
abbrev leftProduct : S.tensorObj (S.tensorObj A A) A ⟶ A := S.tensorHom m (𝟙 A) ≫ m

/-- The product of three inputs, bracketed to the right. -/
abbrev rightProduct : S.tensorObj A (S.tensorObj A A) ⟶ A := S.tensorHom (𝟙 A) m ≫ m

/-- A loop at the first input of `m`. -/
def firstLoop (x : 𝟙 A ⟶ 𝟙 A) : m ⟶ m := inLoop (pairLoop S x (𝟙 (𝟙 A))) m

/-- A loop at the second input of `m`. -/
def secondLoop (x : 𝟙 A ⟶ 𝟙 A) : m ⟶ m := inLoop (pairLoop S (𝟙 (𝟙 A)) x) m

/-- The loop at the first of three inputs. -/
def loop₁ (x : 𝟙 A ⟶ 𝟙 A) : leftProduct m ⟶ leftProduct m :=
  inLoop (pairLoop S (pairLoop S x (𝟙 (𝟙 A))) (𝟙 (𝟙 A))) _

/-- The loop at the second of three inputs. -/
def loop₂ (x : 𝟙 A ⟶ 𝟙 A) : leftProduct m ⟶ leftProduct m :=
  inLoop (pairLoop S (pairLoop S (𝟙 (𝟙 A)) x) (𝟙 (𝟙 A))) _

/-- The loop at the third of three inputs. -/
def loop₃ (x : 𝟙 A ⟶ 𝟙 A) : leftProduct m ⟶ leftProduct m :=
  inLoop (pairLoop S (pairLoop S (𝟙 (𝟙 A)) (𝟙 (𝟙 A))) x) _

/-- A cell of `m` on the first two inputs. -/
def leftInner (f : m ⟶ m) : leftProduct m ⟶ leftProduct m :=
  tensorMap₂ S.tensor f (𝟙 (𝟙 A)) ▷ m

/-- A cell of `m` on the last two inputs. -/
def rightInner (f : m ⟶ m) : rightProduct m ⟶ rightProduct m :=
  tensorMap₂ S.tensor (𝟙 (𝟙 A)) f ▷ m

/-- A cell of the outer `m` of the product bracketed to the right. -/
def rightOuter (f : m ⟶ m) : rightProduct m ⟶ rightProduct m := S.tensorHom (𝟙 A) m ◁ f

theorem leftInner_comp (f g : m ⟶ m) : leftInner m (f ≫ g) = leftInner m f ≫ leftInner m g := by
  rw [leftInner, leftInner, leftInner, ← comp_whiskerRight, ← tensorMap₂_comp, Category.comp_id]

theorem rightInner_comp (f g : m ⟶ m) :
    rightInner m (f ≫ g) = rightInner m f ≫ rightInner m g := by
  rw [rightInner, rightInner, rightInner, ← comp_whiskerRight, ← tensorMap₂_comp, Category.comp_id]

theorem rightOuter_comp (f g : m ⟶ m) :
    rightOuter m (f ≫ g) = rightOuter m f ≫ rightOuter m g :=
  whiskerLeft_comp _ f g

theorem leftInner_firstLoop (x : 𝟙 A ⟶ 𝟙 A) : leftInner m (firstLoop m x) = loop₁ m x := by
  rw [leftInner, firstLoop, tensorMap₂_inLoop_left, ← inLoop_comp₁]
  rfl

theorem leftInner_secondLoop (x : 𝟙 A ⟶ 𝟙 A) : leftInner m (secondLoop m x) = loop₂ m x := by
  rw [leftInner, secondLoop, tensorMap₂_inLoop_left, ← inLoop_comp₁]
  rfl

variable (α : leftProduct m ≅ S.assocApp A A A ≫ rightProduct m)

/-- A cell of the product bracketed to the right, read on the one bracketed to the left. -/
def atLeft (g : rightProduct m ⟶ rightProduct m) : leftProduct m ⟶ leftProduct m :=
  α.hom ≫ S.assocApp A A A ◁ g ≫ α.inv

theorem atLeft_comp (f g : rightProduct m ⟶ rightProduct m) :
    atLeft m α (f ≫ g) = atLeft m α f ≫ atLeft m α g := by
  simp [atLeft]

/-- A loop at the inputs is read through the associator as a loop at the inputs. -/
theorem atLeft_inLoop (x y z : 𝟙 A ⟶ 𝟙 A) :
    atLeft m α (inLoop (pairLoop S x (pairLoop S y z)) (rightProduct m)) =
      inLoop (pairLoop S (pairLoop S x y) z) (leftProduct m) := by
  rw [atLeft, ← outLoop_whiskerRight, ← inLoop_assocApp, ← inLoop_comp₁,
    inLoop_natural _ α.inv, Iso.hom_inv_id_assoc]

theorem atLeft_rightInner_firstLoop (x : 𝟙 A ⟶ 𝟙 A) :
    atLeft m α (rightInner m (firstLoop m x)) = loop₂ m x := by
  rw [rightInner, firstLoop, tensorMap₂_inLoop_right, ← inLoop_comp₁, atLeft_inLoop]
  rfl

theorem atLeft_rightInner_secondLoop (x : 𝟙 A ⟶ 𝟙 A) :
    atLeft m α (rightInner m (secondLoop m x)) = loop₃ m x := by
  rw [rightInner, secondLoop, tensorMap₂_inLoop_right, ← inLoop_comp₁, atLeft_inLoop]
  rfl

theorem atLeft_rightOuter_firstLoop (x : 𝟙 A ⟶ 𝟙 A) :
    atLeft m α (rightOuter m (firstLoop m x)) = loop₁ m x := by
  rw [rightOuter, firstLoop, ← outLoop_whiskerRight, outLoop_tensor_first, ← inLoop_comp₁,
    ← pairLoop_id S (X := A) (Y := A), atLeft_inLoop]
  rfl

theorem atLeft_rightOuter_secondLoop (x : 𝟙 A ⟶ 𝟙 A) :
    atLeft m α (rightOuter m (secondLoop m x)) = atLeft m α (rightInner m (outLoop m x)) := by
  rw [rightOuter, secondLoop, ← outLoop_whiskerRight, rightInner, tensorMap₂_outLoop_right]

theorem atLeft_rightOuter_outLoop (x : 𝟙 A ⟶ 𝟙 A) :
    atLeft m α (rightOuter m (outLoop m x)) = outLoop (leftProduct m) x := by
  rw [rightOuter, ← outLoop_comp₂, atLeft, ← outLoop_comp₂, outLoop_natural α.inv,
    Iso.hom_inv_id_assoc]

variable {β : Braiding S} (c : m ≅ β.bApp A A ≫ m)

/-- A braiding of `m` on the first two inputs. -/
def innerBraid : leftProduct m ≅ S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m :=
  whiskerRightIso (S.tensorHomIso c (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight (β.bApp A A) m A) m ≪≫
    α_ _ _ _

/-- A cell with the first input carried past the second. -/
def skipFirst (f : leftProduct m ⟶ leftProduct m) : leftProduct m ⟶ leftProduct m :=
  (innerBraid m c).hom ≫ S.tensorHom (β.bApp A A) (𝟙 A) ◁ f ≫ (innerBraid m c).inv

theorem skipFirst_comp (f g : leftProduct m ⟶ leftProduct m) :
    skipFirst m c (f ≫ g) = skipFirst m c f ≫ skipFirst m c g := by
  simp [skipFirst]

/-- A loop at the inputs with the first input carried past the second. -/
theorem skipFirst_inLoop (x y z : 𝟙 A ⟶ 𝟙 A) :
    skipFirst m c (inLoop (pairLoop S (pairLoop S x y) z) (leftProduct m)) =
      inLoop (pairLoop S (pairLoop S y x) z) (leftProduct m) := by
  have h : outLoop (S.tensorHom (β.bApp A A) (𝟙 A)) (pairLoop S (pairLoop S x y) z) =
      inLoop (pairLoop S (pairLoop S y x) z) (S.tensorHom (β.bApp A A) (𝟙 A)) := by
    rw [← tensorMap₂_outLoop, ← inLoop_bApp, outLoop_one, tensorMap₂_inLoop]
  rw [skipFirst, ← outLoop_whiskerRight, h, ← inLoop_comp₁, inLoop_natural _ (innerBraid m c).inv,
    Iso.hom_inv_id_assoc]

theorem skipFirst_loop₂ (x : 𝟙 A ⟶ 𝟙 A) : skipFirst m c (loop₂ m x) = loop₁ m x :=
  skipFirst_inLoop m c _ x _

theorem skipFirst_loop₃ (x : 𝟙 A ⟶ 𝟙 A) : skipFirst m c (loop₃ m x) = loop₃ m x :=
  skipFirst_inLoop m c _ _ x

end BordismPresentation.Planar
