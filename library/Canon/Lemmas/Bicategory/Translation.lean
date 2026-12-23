/-
Translation isomorphisms in the translation closure of a graded bicategory.
-/
import Canon.Bicategory.Translated

/-!
# Translation isomorphisms in the translation closure

In the translation closure `Translated B` of a bicategory `B` the identity 2-morphism of a
1-morphism `f` is an isomorphism from `f{t}` to `f{t'}` for all integers `t` and `t'`:
`Translated.shiftIso`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace Translated

variable {B : Type u} [Bicategory.{w, v} B]

/-- The translation of a shifted 1-morphism: the identity 2-morphism of `f`, as an isomorphism
from `f{t}` to `f{t'}` in the translation closure. -/
def shiftIso {a b : B} (f : a ⟶ b) (t t' : ℤ) : shift f t ≅ shift f t' where
  hom := 𝟙 f
  inv := 𝟙 f
  hom_inv_id := Category.id_comp _
  inv_hom_id := Category.id_comp _

end Translated

end CategoryTheory.Bicategory
