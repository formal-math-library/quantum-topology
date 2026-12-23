/-
Associativity of a product that factors through an external product.
-/
import Mathlib.CategoryTheory.Functor.Trifunctor
import Mathlib.CategoryTheory.Whiskering

/-!
# Associativity of a product that factors through an external product

Let a product `T` be an external product `E₁` followed by a functor `P`.  If external products
are associative up to a functor `S` and commute with `P` in each variable, up to functors `Tₗ`
and `Tᵣ` with `S ⋙ Tₗ ⋙ P ≅ Tᵣ ⋙ P`, then `T` is associative, naturally in the three variables.

## Main results

* `CategoryTheory.associatorThroughExternal`
-/

namespace CategoryTheory

open Functor

variable {D D₂ D₃ D₃' : Type*} [Category D] [Category D₂] [Category D₃] [Category D₃']
  (E₁ : D ⥤ D ⥤ D₂) (E₁₂ : D₂ ⥤ D ⥤ D₃) (E₂₃ : D ⥤ D₂ ⥤ D₃') (P : D₂ ⥤ D)
  (S : D₃' ⥤ D₃) (Tₗ : D₃ ⥤ D₂) (Tᵣ : D₃' ⥤ D₂)

/-- **A product factoring through an associative external product is associative.** -/
def associatorThroughExternal
    (a : bifunctorComp₁₂ E₁ E₁₂ ≅
      bifunctorComp₂₃ (E₂₃ ⋙ (whiskeringRight _ _ _).obj S) E₁)
    (hl : E₁₂ ⋙ (whiskeringRight _ _ _).obj Tₗ ≅ P ⋙ E₁)
    (hr : E₂₃ ⋙ (whiskeringRight _ _ _).obj Tᵣ ≅ E₁ ⋙ (whiskeringLeft _ _ _).obj P)
    (c : S ⋙ Tₗ ⋙ P ≅ Tᵣ ⋙ P) :
    bifunctorComp₁₂ (E₁ ⋙ (whiskeringRight _ _ _).obj P) (E₁ ⋙ (whiskeringRight _ _ _).obj P) ≅
      bifunctorComp₂₃ (E₁ ⋙ (whiskeringRight _ _ _).obj P)
        (E₁ ⋙ (whiskeringRight _ _ _).obj P) :=
  let post (L : D₂ ⥤ D) := (whiskeringRight D _ _).obj
    ((whiskeringRight D _ _).obj ((whiskeringRight D _ _).obj L))
  (post P).mapIso ((bifunctorComp₁₂Functor.obj E₁).mapIso hl.symm) ≪≫
    ((whiskeringRight D _ _).obj ((whiskeringRight D _ _).obj
      ((whiskeringRight D _ _).obj (Tₗ ⋙ P)))).mapIso a ≪≫
    ((whiskeringRight D _ _).mapIso ((whiskeringRight D _ _).mapIso
      ((whiskeringRight D _ _).mapIso c))).app (bifunctorComp₂₃ E₂₃ E₁) ≪≫
    (post P).mapIso ((bifunctorComp₂₃Functor.mapIso hr).app E₁)

end CategoryTheory
