/-
Naturality of the two unit constraints of composition of sentences, after evaluation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# Evaluation and the unit constraints of composition

For a paragraph `ξ : f ⇒ f'`, the symbols that remove an identity sentence on either side of a
composition commute with `ξ` once evaluated.

## Main results

* `SymMonBicat.evalParagraph_rightUnitComp_natural`: removal of an identity composed on the
  right, that is, applied first;
* `SymMonBicat.evalParagraph_leftUnitComp_natural`: removal of an identity composed on the left.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b →
    Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- Removing an identity that is applied first commutes with every paragraph `ξ : f ⇒ f'`. -/
theorem evalParagraph_rightUnitComp_natural {a b : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a b} (ξ : Paragraph G₂ f f') :
    N.evalParagraph o m t (.cons (.word (.sym (.rightUnitComp f')))
        (.single (.hcomp ξ (.single (.word (.sym (.id (.word (.sym (.id a)))))))))) =
      N.evalParagraph o m t (ξ.append (.single (.word (.sym (.rightUnitComp f))))) := by
  rw [N.evalParagraph_append]
  show (𝟙 _ ▷ _ ≫ _ ◁ N.evalParagraph o m t ξ) ≫ (λ_ _).hom =
    (λ_ _).hom ≫ N.evalParagraph o m t ξ
  simp

/-- Removing an identity that is applied last commutes with every paragraph `ξ : f ⇒ f'`. -/
theorem evalParagraph_leftUnitComp_natural {a b : FreeMonoidalCategory G₀}
    {f f' : BinarySentence G₁ a b} (ξ : Paragraph G₂ f f') :
    N.evalParagraph o m t (.cons (.word (.sym (.leftUnitComp f')))
        (.single (.hcomp (.single (.word (.sym (.id (.word (.sym (.id b))))))) ξ))) =
      N.evalParagraph o m t (ξ.append (.single (.word (.sym (.leftUnitComp f))))) := by
  rw [N.evalParagraph_append]
  show (N.evalParagraph o m t ξ ▷ _ ≫ _ ◁ 𝟙 _) ≫ (ρ_ _).hom =
    (ρ_ _).hom ≫ N.evalParagraph o m t ξ
  simp

end CategoryTheory.Bicategory.SymMonBicat
