/-
The categories of 1-morphisms of a locally semisimple 2-category have zero objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.LocallySemisimple

/-!
# Locally semisimple 2-categories are locally pointed

A semisimple category has finite direct sums, in particular the direct sum of the empty family,
which is a zero object.  So each category of 1-morphisms of a locally semisimple 2-category has a
zero object, and the zero objects and simple objects of such a 2-category are defined.

## Main results

* `CategoryTheory.Bicategory.LocallySemisimple.locallyPointed`: the categories of 1-morphisms of
  a locally semisimple 2-category have zero objects.
-/

namespace CategoryTheory.Bicategory

universe w w' v u

/-- Each category of 1-morphisms of a locally semisimple 2-category has a zero object, the
direct sum of the empty family. -/
theorem LocallySemisimple.locallyPointed {k : Type w} [Field k] {B : Type u}
    [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [LocallyLinear k B] (h : LocallySemisimple k B) : LocallyPointed B :=
  ⟨fun a b => have := (h a b).toHasFiniteBiproducts; inferInstance⟩

end CategoryTheory.Bicategory
