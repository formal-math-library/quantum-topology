/-
Identities of turns in a pivotal category.
-/
import Canon.BordismPresentation.StringNet.Lines

/-!
# Turns

Straightening a zigzag, closing two half circles and rotating a turn, for the morphisms of
`BordismPresentation.StringNet.turnOn`, `turnOff`, `glueLines` and `rotateLine`.
-/

universe v u

namespace BordismPresentation.StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

set_option linter.unusedSimpArgs false

/-- A bend and its opposite straighten to the strand: the zigzag of a colour. -/
theorem glueLines_zigzag (X : C) :
    glueLines [(X, true)] [(X, false)] [(X, false)] (turnOn (X, true))
      (turnOn (X, true) ≫ castLine (by simp [oppositeLine, opposite])) ≫ castLine (by simp [opposite]) = turnOn (X, true) := by
  simp only [glueLines, contractLines, insertLine, removeLine, turnOn, turnOff, castLine]
  dsimp only [oppositeLine, opposite, lineObj, List.reverse, List.reverseAux, List.map, List.cons_append, List.nil_append, Bool.not_false, Bool.not_true, listObj, _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [_root_.StringNet.signed]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  repeat erw [eqToHom_refl]
  repeat erw [Category.id_comp]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  calc _ = η_ X Xᘁ ⊗≫ X ◁ (Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ) ⊗≫ 𝟙 (X ⊗ Xᘁ ⊗ 𝟙_ C) := by monoidal
    _ = η_ X Xᘁ ⊗≫ X ◁ ((ρ_ Xᘁ).hom ≫ (λ_ Xᘁ).inv) ⊗≫ 𝟙 (X ⊗ Xᘁ ⊗ 𝟙_ C) := by
      rw [ExactPairing.coevaluation_evaluation]
    _ = _ := by monoidal

/-- Two halves of a counterclockwise circle glue to the right trace of the identity of its colour. -/
theorem glueLines_circle (X : C) :
    glueLines [] [(X, true), (X, false)] [] (turnOn (X, true))
      (turnOn (X, true) ≫ castLine (by simp [oppositeLine, opposite])) = PivotalCategoryB.rightTrace (𝟙 X) := by
  simp only [glueLines, contractLines, insertLine, removeLine, turnOn, turnOff, castLine]
  dsimp only [oppositeLine, opposite, lineObj, List.reverse, List.reverseAux, List.map, List.cons_append, List.nil_append, Bool.not_false, Bool.not_true, listObj, _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [_root_.StringNet.signed]
  simp only [Category.assoc]
  repeat erw [eqToHom_refl]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  simp only [PivotalCategoryB.rightTrace, Category.id_comp]
  calc _ = η_ X Xᘁ ⊗≫ X ◁ (Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ) ⊗≫
      ((PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by monoidal
    _ = η_ X Xᘁ ⊗≫ X ◁ ((ρ_ Xᘁ).hom ≫ (λ_ Xᘁ).inv) ⊗≫
      ((PivotalCategoryB.pivotalIso X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
      rw [ExactPairing.coevaluation_evaluation]
    _ = _ := by monoidal

/-- Rotating the coevaluation of a colour gives the other coevaluation, through the pivotal
isomorphism. -/
theorem rotateLine_turnOn (X : C) :
    rotateLine (X, true) [(X, false)] (turnOn (X, true)) = turnOn (X, false) := by
  show turnOn (X, false) ≫ _ ≫ _ ≫ _ ≫ removeLine [] ([(X, false)] ++ [(X, true)]) (turnOff (X, false)) = _
  simp only [insertLine, removeLine, turnOn, turnOff, castLine]
  dsimp only [opposite, lineObj, List.map, List.cons_append, List.nil_append, Bool.not_false, Bool.not_true, listObj, _root_.StringNet.signed, appIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [_root_.StringNet.signed]
  simp only [Category.assoc]
  repeat erw [eqToHom_refl]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  simp only [Category.id_comp]
  change (_ : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X ⊗ 𝟙_ C) = _
  calc _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ⊗≫ Xᘁ ◁ (PivotalCategoryB.pivotalIso X).inv ⊗≫
      (Xᘁ ◁ η_ X Xᘁ ≫ (α_ Xᘁ X Xᘁ).inv ≫ ε_ X Xᘁ ▷ Xᘁ) ▷ X ⊗≫ 𝟙 (Xᘁ ⊗ X ⊗ 𝟙_ C) := by monoidal
    _ = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ⊗≫ Xᘁ ◁ (PivotalCategoryB.pivotalIso X).inv ⊗≫
      ((ρ_ Xᘁ).hom ≫ (λ_ Xᘁ).inv) ▷ X ⊗≫ 𝟙 (Xᘁ ⊗ X ⊗ 𝟙_ C) := by
      rw [ExactPairing.coevaluation_evaluation]
    _ = _ := by monoidal

end BordismPresentation.StringNet
