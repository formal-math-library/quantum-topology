import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Values of sentences in a symmetric monoidal category

In a symmetric monoidal category the generators of a computad name objects and morphisms, and
then every word names an object and every sentence a morphism. The coherence cells join sentences
with equal values, so if the generating cells do, paragraphs do.

## Main definitions

* `CobordismLow.wordValue`, `CobordismLow.sentenceValue`: the values of words and sentences.

## Main results

* `CobordismLow.sentenceValue_eq_of_paragraph`: sentences joined by a paragraph have one value.
-/

namespace CobordismLow

open CategoryTheory MonoidalCategory Canon Canon.SymmetricMonoidalComputad

universe v u o

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {O : Type o} {H : Word O → Word O → Type o}

/-- The object named by a word. -/
@[reducible]
def wordValue (obj : O → C) : Word O → C
  | .unit => 𝟙_ C
  | .of a => obj a
  | .tensor u w => wordValue obj u ⊗ wordValue obj w

/-- The morphism named by a sentence. -/
@[reducible]
def sentenceValue {obj : O → C}
    (hom : ∀ {x y}, H x y → (wordValue obj x ⟶ wordValue obj y)) :
    ∀ {x y : Word O}, Sentence H x y → (wordValue obj x ⟶ wordValue obj y)
  | _, _, .of f => hom f
  | _, _, .id _ => 𝟙 _
  | _, _, .idInv _ => 𝟙 _
  | _, _, .assoc _ _ _ => (α_ _ _ _).hom
  | _, _, .assocInv _ _ _ => (α_ _ _ _).inv
  | _, _, .leftUnitor _ => (λ_ _).hom
  | _, _, .leftUnitorInv _ => (λ_ _).inv
  | _, _, .rightUnitor _ => (ρ_ _).inv
  | _, _, .rightUnitorInv _ => (ρ_ _).hom
  | _, _, .braiding x y => (β_ (wordValue obj x) (wordValue obj y)).hom
  | _, _, .braidingInv x y => (β_ (wordValue obj y) (wordValue obj x)).hom
  | _, _, .comp f g => sentenceValue hom f ≫ sentenceValue hom g
  | _, _, .tensor f g => sentenceValue hom f ⊗ₘ sentenceValue hom g

variable {G : SymmetricMonoidalComputad.{o}} {obj : G.Obj → C}
  (hom : ∀ {x y}, G.Hom x y → (wordValue obj x ⟶ wordValue obj y))

/-- Sentences joined by a coherence cell have one value. -/
theorem sentenceValue_eq_of_coherence {x y : Word G.Obj} {f g : Sentence G.Hom x y}
    (c : G.Coherence f g) : sentenceValue hom f = sentenceValue hom g := by
  cases c
  case tensorComp => simp [sentenceValue, tensorHom_comp_tensorHom]
  all_goals simp [sentenceValue, tensorHom_def, whisker_exchange]

/-- If the generating cells join sentences with equal values, so does every paragraph. -/
theorem sentenceValue_eq_of_paragraph
    (hgen : ∀ {x y : Word G.Obj} {f g : Sentence G.Hom x y},
      G.Hom₂ f g → sentenceValue hom f = sentenceValue hom g) :
    ∀ {x y : Word G.Obj} {f g : Sentence G.Hom x y}, G.Paragraph f g →
      sentenceValue hom f = sentenceValue hom g
  | _, _, _, _, .of η => hgen η
  | _, _, _, _, .id _ => rfl
  | _, _, _, _, .coh c => sentenceValue_eq_of_coherence hom c
  | _, _, _, _, .cohInv c => (sentenceValue_eq_of_coherence hom c).symm
  | _, _, _, _, .comp η θ =>
    (sentenceValue_eq_of_paragraph hgen η).trans (sentenceValue_eq_of_paragraph hgen θ)
  | _, _, _, _, .whiskerLeft _ η =>
    congrArg (_ ≫ ·) (sentenceValue_eq_of_paragraph hgen η)
  | _, _, _, _, .whiskerRight η _ =>
    congrArg (· ≫ _) (sentenceValue_eq_of_paragraph hgen η)
  | _, _, _, _, .tensor η θ =>
    congrArg₂ (· ⊗ₘ ·) (sentenceValue_eq_of_paragraph hgen η)
      (sentenceValue_eq_of_paragraph hgen θ)

end CobordismLow
