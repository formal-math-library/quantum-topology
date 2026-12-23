/-
The Karoubi envelope of a category.
-/
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Category.Cat

/-!
# The Karoubi envelope `Kar(C)`

The Karoubi envelope (idempotent completion) of a category `C` has the idempotents of `C` as
objects; an arrow from `(b, e)` to `(b', e')` is an arrow `f : b ⟶ b'` of `C` that absorbs `e'`
on one side and `e` on the other.  Mathlib has this category as `Idempotents.Karoubi C`, and
`CategoryTheory.KaroubiEnvelope C` is that category, as an object of `Cat`, under the source's
name.  The tests spell
out its objects, arrows, composition and identities, the full embedding of `C`, the splitting of
idempotents, and an example in the category of types.
-/

namespace CategoryTheory

universe v u

/-- The Karoubi envelope `Kar(C)` of a category `C`, also called its idempotent completion: the
category whose objects are the pairs `(b, e)` of an object `b` of `C` and an idempotent
`e : b ⟶ b`, and whose arrows `(b, e) ⟶ (b', e')` are the arrows `f : b ⟶ b'` of `C` with
`e' ∘ f = f` and `f ∘ e = f`, composed as in `C`; the identity of `(b, e)` is `e`.  It is
Mathlib's category `Idempotents.Karoubi C`, whose condition on arrows is the single equation
`f = e' ∘ f ∘ e`.

See more: lauda-categorification-quantum-sl2 p.72
See more: lauda-categorification-quantum-sl2 p.73
See more: muger-subfactors-categories-i p.5; lauda-categorification-quantum-sl2 p.72 ; muger-subfactors-categories-i p.5 -/
abbrev KaroubiEnvelope (C : Type u) [Category.{v} C] : Cat.{v, max u v} :=
  Cat.of (Idempotents.Karoubi C)

end CategoryTheory
