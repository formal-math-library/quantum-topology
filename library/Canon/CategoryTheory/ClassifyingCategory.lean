/-
Diagrams indexed by the classifying category of a group.
-/
import Mathlib.CategoryTheory.SingleObj

/-!
# The classifying category of a group and its diagrams

The classifying category `BG` of a group `G` has one object, whose endomorphisms are the elements
of `G`, composed by the multiplication of `G`.  Mathlib has it as `CategoryTheory.SingleObj G`: its
object is `SingleObj.star G`, the identity is `1`, and the composite `f ≫ g` (first `f`, then `g`)
is the product `g * f`.

* `CategoryTheory.BGDiagram G M` : the diagrams of shape `BG` in a category `M`, that is, the
  functors from `BG` to `M`.

Such a diagram is an object of `M` with a left action of `G`: the tests give the bijection with the
pairs of an object `X` and a monoid homomorphism from `G` to the endomorphisms of `X`.
-/

universe u v w

namespace CategoryTheory

/-- The `BG`-diagrams in a category `M`, for a group `G`: the functors to `M` from the classifying
category `BG`, which has a single object `SingleObj.star G` with the elements of `G` for its
endomorphisms, `1` for the identity and the product `g * f` for the composite of `f` followed by
`g`.  As functors they form a category, with the natural transformations for morphisms.

See more: dugger-hocolim-primer p.62
See more: dugger-hocolim-primer p.62 -/
abbrev BGDiagram (G : Type u) [Group G] (M : Type v) [Category.{w} M] : Type _ :=
  SingleObj G ⥤ M

end CategoryTheory
