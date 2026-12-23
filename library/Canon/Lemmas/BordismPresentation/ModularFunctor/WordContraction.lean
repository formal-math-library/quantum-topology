/-
Products of words cut in two.
-/
import Canon.TensorCat.TensorWord

/-!
# Products of words

The product of a word `A ++ B` is the product of those of `A` and `B`, and the last letter of a
word splits off.

## Main definitions

* `BordismPresentation.ModularFunctor.appendIso`: the product of a concatenation.
* `BordismPresentation.ModularFunctor.lastIso`: the last letter split off.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismPresentation.ModularFunctor

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a word cut in two. -/
def appendIso : ∀ A B : List C, tensorWord (A ++ B) ≅ tensorWord A ⊗ tensorWord B
  | [], B => (λ_ (tensorWord B)).symm
  | U :: A, B => whiskerLeftIso U (appendIso A B) ≪≫ (α_ U (tensorWord A) (tensorWord B)).symm

/-- A letter more in the first word. -/
theorem appendIso_cons (U : C) (A B : List C) :
    appendIso (U :: A) B =
      whiskerLeftIso U (appendIso A B) ≪≫ (α_ U (tensorWord A) (tensorWord B)).symm := rfl

/-- The last letter of a word split off. -/
def lastIso (A : List C) (X : C) : tensorWord (A ++ [X]) ≅ tensorWord A ⊗ X :=
  appendIso A [X] ≪≫ whiskerLeftIso (tensorWord A) (ρ_ X)

end BordismPresentation.ModularFunctor
