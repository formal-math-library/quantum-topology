import Mathlib.CategoryTheory.Action

/-!
# The transformation groupoid of a group action

For a group `G` acting on a set `X`, the transformation groupoid (or action groupoid) has the
elements of `X` as objects, and a morphism from `x` to `y` is an element `g` of `G` with
`g • x = y`; morphisms compose by multiplication in `G`. Mathlib calls this the action category,
`CategoryTheory.ActionCategory G X`, and makes it a groupoid;
`CategoryTheory.TransformationGroupoid G X` is a name for it.
-/

universe v u

namespace CategoryTheory

/-- The transformation groupoid of a group `G` acting on a set `X`. Its objects are the elements
of `X`; a morphism from `x` to `y` is an element `g` of `G` with `g • x = y`; the composite of
`g : x ⟶ y` and `h : y ⟶ z` is `h * g`, the identity of `x` is `1`, and the inverse of `g` is
`g⁻¹`.

See more: egno-tensor-categories p.99
See more: moore-segal-dbranes-ktheory-2d-tft p.52 -/
abbrev TransformationGroupoid (G : Type v) [Group G] (X : Type u) [MulAction G X] : Type u :=
  ActionCategory G X

end CategoryTheory
