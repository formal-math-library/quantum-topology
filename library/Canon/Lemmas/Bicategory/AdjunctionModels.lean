/-
Adjunctions in the test bicategories.
-/
import Canon.Lemmas.Bicategory.Examples
import Canon.Lemmas.Bicategory.Translation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Adjunctions in the one-object bicategory of a ring, in translation closures and in products

* `RingBicat.adjunction`: in the one-object bicategory of a commutative ring `R`, two elements
  with product `1` are the unit and the counit of an adjunction of the only 1-morphism with
  itself, and every adjunction is of this form (`RingBicat.unit_mul_counit`).
* `Translated.adjunction`, `Translated.adjunctionOfShift`: the adjunctions between the shifts
  `f{s}` and `g{t}` in the translation closure of a bicategory are the adjunctions between `f`
  and `g`.
* `prodAdjunction`, `adjunctionFst`, `adjunctionSnd`: the adjunctions in a product of two
  bicategories are the pairs of adjunctions in the factors.
-/

namespace CategoryTheory.Bicategory

universe w v u w' v' u'

open Bicategory

namespace RingBicat

variable {R : Type u} [CommRing R]

/-- In the one-object bicategory of `R`, two elements `r` and `s` with `r * s = 1` are the unit
and the counit of an adjunction of the 1-morphism with itself. -/
def adjunction {r s : R} (h : r * s = 1) : Adjunction (one R) (one R) where
  unit := r
  counit := s
  left_triangle := show r * (1 * 1 * s) = 1 * 1 by rw [mul_one, one_mul, h]
  right_triangle := show r * (1 * 1 * s) = 1 * 1 by rw [mul_one, one_mul, h]

/-- In the one-object bicategory of `R`, the product of the unit and the counit of an
adjunction is `1`. -/
theorem unit_mul_counit {a b : RingBicat R} {f : a ⟶ b} {g : b ⟶ a} (adj : Adjunction f g) :
    (adj.unit : R) * (adj.counit : R) = 1 := by
  have h : (adj.unit : R) * (1 * 1 * (adj.counit : R)) = 1 * 1 := adj.left_triangle
  rwa [mul_one, one_mul] at h

end RingBicat

namespace Translated

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjunction between `f` and `g` is an adjunction between the shifts `f{s}` and `g{t}` in
the translation closure, with the same unit and counit. -/
def adjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : Adjunction f g) (s t : ℤ) :
    Adjunction (shift f s) (shift g t) where
  unit := adj.unit
  counit := adj.counit
  left_triangle := adj.left_triangle
  right_triangle := adj.right_triangle

/-- An adjunction between the shifts `f{s}` and `g{t}` in the translation closure is an
adjunction between `f` and `g`, with the same unit and counit. -/
def adjunctionOfShift {a b : B} {f : a ⟶ b} {g : b ⟶ a} {s t : ℤ}
    (adj : Adjunction (shift f s) (shift g t)) : Adjunction f g where
  unit := adj.unit
  counit := adj.counit
  left_triangle := adj.left_triangle
  right_triangle := adj.right_triangle

end Translated

section Prod

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- A pair of adjunctions in two bicategories is an adjunction in their product. -/
def prodAdjunction {x y : B × C} {f : x ⟶ y} {g : y ⟶ x} (adj : Adjunction f.1 g.1)
    (adj' : Adjunction f.2 g.2) : Adjunction f g where
  unit := (adj.unit, adj'.unit)
  counit := (adj.counit, adj'.counit)
  left_triangle := Prod.ext adj.left_triangle adj'.left_triangle
  right_triangle := Prod.ext adj.right_triangle adj'.right_triangle

/-- The first component of an adjunction in a product of two bicategories. -/
def adjunctionFst {x y : B × C} {f : x ⟶ y} {g : y ⟶ x} (adj : Adjunction f g) :
    Adjunction f.1 g.1 where
  unit := adj.unit.1
  counit := adj.counit.1
  left_triangle := (Prod.ext_iff.1 adj.left_triangle).1
  right_triangle := (Prod.ext_iff.1 adj.right_triangle).1

/-- The second component of an adjunction in a product of two bicategories. -/
def adjunctionSnd {x y : B × C} {f : x ⟶ y} {g : y ⟶ x} (adj : Adjunction f g) :
    Adjunction f.2 g.2 where
  unit := adj.unit.2
  counit := adj.counit.2
  left_triangle := (Prod.ext_iff.1 adj.left_triangle).2
  right_triangle := (Prod.ext_iff.1 adj.right_triangle).2

end Prod

end CategoryTheory.Bicategory
