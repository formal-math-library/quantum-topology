import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Linearity of the operations on values with legs

Bending and composition along legs are linear in every value.

## Main results

* `BordismPresentation.StringNets.glueLines_add_left`, `glueLines_add_right`,
  `glueLines_smul_left`, `glueLines_smul_right`.
-/

open _root_.BordismPresentation.StringNet (lineObj oppositeLine glueLines)

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

section Letter

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {o : ι → C} {flip : ι → ι} (P : LetterPairing o flip)

namespace LetterPairing

/-- Bending is additive. -/
theorem bend_add (X : List ι) {V L : List ι} (h : L = revFlip flip X ++ V)
    (b b' : listObj o [] ⟶ listObj o L) :
    P.bend X h (b + b') = P.bend X h b + P.bend X h b' := by
  rw [bend, bend, bend, inWord_add, Preadditive.add_comp]

/-- Rotation is additive. -/
theorem turn_add (U V : List ι) {L L' : List ι} (h : L = U ++ V) (h' : L' = V ++ U)
    (a a' : listObj o [] ⟶ listObj o L) :
    P.turn U V h h' (a + a') = P.turn U V h h' a + P.turn U V h h' a' := by
  rw [turn, turn, turn, bend_add, inWord_add, Preadditive.comp_add]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Bending is homogeneous. -/
theorem bend_smul (X : List ι) {V L : List ι} (h : L = revFlip flip X ++ V) (c : k)
    (b : listObj o [] ⟶ listObj o L) : P.bend X h (c • b) = c • P.bend X h b := by
  rw [bend, bend, inWord_smul, Linear.smul_comp]

/-- Rotation is homogeneous. -/
theorem turn_smul (U V : List ι) {L L' : List ι} (h : L = U ++ V) (h' : L' = V ++ U) (c : k)
    (a : listObj o [] ⟶ listObj o L) : P.turn U V h h' (c • a) = c • P.turn U V h h' a := by
  rw [turn, turn, bend_smul, inWord_smul, Linear.comp_smul]

end LetterPairing

end Letter

section Line

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

omit [MonoidalPreadditive C] in
/-- Composition along legs is additive in the first value. -/
theorem glueLines_add_left (U X W : List (C × Bool)) (f f' : 𝟙_ C ⟶ lineObj (U ++ X))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) :
    glueLines U X W (f + f') g = glueLines U X W f g + glueLines U X W f' g := by
  simp only [glueLines, Preadditive.add_comp]

/-- Composition along legs is additive in the second value. -/
theorem glueLines_add_right (U X W : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (U ++ X))
    (g g' : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) :
    glueLines U X W f (g + g') = glueLines U X W f g + glueLines U X W f g' := by
  simp [glueLines, BordismPresentation.StringNet.insertLine]

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Composition along legs is homogeneous in the first value. -/
theorem glueLines_smul_left (U X W : List (C × Bool)) (c : k) (f : 𝟙_ C ⟶ lineObj (U ++ X))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) :
    glueLines U X W (c • f) g = c • glueLines U X W f g := by
  simp only [glueLines, Linear.smul_comp]

/-- Composition along legs is homogeneous in the second value. -/
theorem glueLines_smul_right (U X W : List (C × Bool)) (c : k) (f : 𝟙_ C ⟶ lineObj (U ++ X))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) :
    glueLines U X W f (c • g) = c • glueLines U X W f g := by
  simp [glueLines, BordismPresentation.StringNet.insertLine]

end Line

end BordismPresentation.StringNets
