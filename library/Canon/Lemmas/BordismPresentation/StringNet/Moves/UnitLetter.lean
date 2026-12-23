import Canon.Lemmas.BordismPresentation.StringNet.Moves.DropEnds
import Canon.Lemmas.BordismPresentation.StringNet.Moves.DropLeg
import Canon.Lemmas.CategoryTheory.RightDualMonoidal
import Canon.Lemmas.StringNet.UnitPairing

/-!
# Letters coloured by the unit

A strand coloured by the unit object can be cut, and closing an end of such a strand is the
canonical isomorphism with the unit object.

## Main results

* `BordismPresentation.StringNets.glueLines_unitLetter`: the cut strand.
* `BordismPresentation.StringNets.dropLetter_unitLetter`: the closed end.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj glueLines turnOn turnOff opposite)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The end of a strand coloured by the unit object. -/
noncomputable abbrev unitEnd (b : Bool) : 𝟙_ C ⟶ lineObj [((𝟙_ C), b)] :=
  (_root_.StringNet.signedUnitIso b).inv ≫ (ρ_ _).inv

variable [PivotalCategoryB C]

/-- One leg on either side of a cut without legs. -/
theorem glueLines_singleton (a b : C × Bool) (f : 𝟙_ C ⟶ lineObj [a]) (g : 𝟙_ C ⟶ lineObj [b]) :
    glueLines [a] [] [b] f g = f ≫ lineLetter a ◁ g := by
  simp [glueLines, _root_.BordismPresentation.StringNet.insertLine,
    _root_.BordismPresentation.StringNet.contractLines]
  congr 1
  change _ ≫ _ ≫ _ ≫ lineLetter a ◁ (appIso lineLetter [b] []).inv ≫ 𝟙 _ = _
  simp
  monoidal

/-- A closed leg, in objects. -/
theorem dropLetter_eq (a : C × Bool) (k : 𝟙_ C ⟶ lineObj [opposite a]) :
    dropLetter a k = lineLetter a ◁ k ≫ turnOff a := by
  simp [dropLetter, LetterPairing.bend, LetterPairing.cap, inWord, onRight, onLeft, linePairing]
  monoidal

/-- A strand coloured by the unit object can be cut. -/
theorem glueLines_unitLetter :
    glueLines [((𝟙_ C), true)] [] [((𝟙_ C), false)] (unitEnd true) (unitEnd false) =
      turnOn ((𝟙_ C), true) := by
  rw [glueLines_singleton]
  have h := _root_.StringNet.coevaluation_comp_unitDualIso_hom (C := C)
  have hη : η_ (𝟙_ C) (_root_.StringNet.unitDual C) =
      (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (_root_.StringNet.unitDualIso C).inv := by
    rw [← h, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  change (𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv) ≫ 𝟙_ C ◁ ((_root_.StringNet.unitDualIso C).inv ≫
      (ρ_ (_root_.StringNet.unitDual C)).inv) =
    η_ (𝟙_ C) (_root_.StringNet.unitDual C) ≫ 𝟙_ C ◁ (ρ_ (_root_.StringNet.unitDual C)).inv
  rw [hη]
  monoidal

/-- An end of a strand coloured by the unit object closed. -/
theorem dropLetter_unitLetter : ∀ b : Bool,
    dropLetter ((𝟙_ C), b) (unitEnd (!b)) =
      (ρ_ _).hom ≫ (_root_.StringNet.signedUnitIso b).hom
  | true => by
    rw [dropLetter_eq, turnOff_eq]
    have h : letterEval ((𝟙_ C), true) =
        (λ_ _).hom ≫ (_root_.StringNet.unitDualIso C).hom :=
      _root_.StringNet.pivotalEvaluation_unit
    rw [h]
    change 𝟙_ C ◁ ((_root_.StringNet.unitDualIso C).inv ≫
        (ρ_ (_root_.StringNet.unitDual C)).inv) ≫
        𝟙_ C ◁ (ρ_ (_root_.StringNet.unitDual C)).hom ≫
          (λ_ (_root_.StringNet.unitDual C)).hom ≫ (_root_.StringNet.unitDualIso C).hom =
      (ρ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)
    simp [unitors_equal]
  | false => by
    rw [dropLetter_eq, turnOff_eq]
    have h : letterEval ((𝟙_ C), false) =
        (_root_.StringNet.unitDualIso C).hom ▷ 𝟙_ C ≫ (ρ_ _).hom :=
      _root_.StringNet.unitDualIso_hom_whiskerRight_comp.symm
    rw [h]
    change _root_.StringNet.unitDual C ◁ (𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).inv) ≫
        _root_.StringNet.unitDual C ◁ (ρ_ (𝟙_ C)).hom ≫
          (_root_.StringNet.unitDualIso C).hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom =
      (ρ_ (_root_.StringNet.unitDual C)).hom ≫ (_root_.StringNet.unitDualIso C).hom
    simp

end BordismPresentation.StringNets
