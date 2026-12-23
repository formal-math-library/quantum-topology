import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# A natural transformation that is not invertible

In the 2-category of categories, on the category `0 ≤ 1` of the order `Fin 2`, the inequalities
`i ≤ 1` form a natural transformation from the identity functor to the constant functor with
value `1`.  It has no inverse, as `1 ≤ 0` fails, so the 2-category of small categories is not
locally a groupoid.

## Main results

* `CategoryTheory.Cat.toConstOne`: the natural transformation, as a 2-morphism of `Cat`.
* `CategoryTheory.Cat.isEmpty_constOne_hom_id`: there is no 2-morphism back.
* `CategoryTheory.Cat.not_isLocallyGroupoid`: `Cat` is not locally a groupoid.
-/

namespace CategoryTheory.Cat

open Bicategory

/-- The category `0 ≤ 1`, as an object of the 2-category of small categories. -/
abbrev two : Cat.{0, 0} :=
  Cat.of (Fin 2)

/-- The constant functor with value `1` on the category `0 ≤ 1`, as a 1-morphism. -/
def constOne : two ⟶ two :=
  ((Functor.const (Fin 2)).obj (1 : Fin 2)).toCatHom

/-- The natural transformation from the identity functor of the category `0 ≤ 1` to the constant
functor with value `1`, with components the inequalities `i ≤ 1`, as a 2-morphism. -/
def toConstOne : 𝟙 two ⟶ constOne :=
  NatTrans.toCatHom₂
    { app := fun i : Fin 2 => (homOfLE (Fin.le_last i) : (i : Fin 2) ⟶ (1 : Fin 2)) }

/-- There is no 2-morphism from the constant functor with value `1` to the identity functor: its
component at `0` would be an inequality `1 ≤ 0`. -/
theorem isEmpty_constOne_hom_id : IsEmpty (constOne ⟶ 𝟙 two) :=
  ⟨fun θ => absurd (@leOfHom (Fin 2) _ 1 0 (θ.toNatTrans.app (0 : Fin 2))) (by decide)⟩

/-- The natural transformation `toConstOne` is not invertible. -/
theorem not_isIso_toConstOne : ¬ IsIso toConstOne :=
  fun _ => isEmpty_constOne_hom_id.false (inv toConstOne)

/-- The 2-category of small categories is not locally a groupoid. -/
theorem not_isLocallyGroupoid : ¬ IsLocallyGroupoid Cat.{0, 0} :=
  fun h => not_isIso_toConstOne ((h two two).all_isIso toConstOne)

end CategoryTheory.Cat
