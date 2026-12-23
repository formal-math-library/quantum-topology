/-
String diagrams for the 2-morphisms of a bicategory with chosen right adjoints.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# String diagrams in a bicategory with chosen right adjoints

In a planar pivotal 2-category every 1-morphism `f : a ⟶ b` comes with a chosen right adjoint
`f* : b ⟶ a` and a chosen unit and counit.  Its 2-morphisms are drawn as diagrams of oriented
strings in the plane, read from bottom to top.  A string pointing upwards with the label `f`
stands for `f`, the same string pointing downwards has the label `f*` and stands for `f*`, a node
on a string is a 2-morphism from the label below it to the label above it, the unit is a cup and
the counit is a cap.  Diagrams are stacked and put side by side.

Only the chosen adjoints enter, so the diagrams are defined here for every bicategory `B` with
a choice `R` of a right adjoint, with its adjunction, of each 1-morphism.

## Main definitions

* `CategoryTheory.Bicategory.StringDiagram R α`: the string diagrams that stand for the
  2-morphism `α`.

## Implementation notes

Mathlib writes the composite of `f : a ⟶ b` and `g : b ⟶ c` as `f ≫ g`; it is the `g ∘ f` of
the literature on 2-categories.  A string labelled `g : b ⟶ c` has `c` on its left and `b` on
its right, so that in a row of strings the leftmost one is applied last.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The string diagram calculus of a bicategory `B` in which every 1-morphism `f` has a chosen
right adjoint `(R f).right`, with a chosen unit and counit: `StringDiagram R α` are the string
diagrams, read from bottom to top, that stand for the 2-morphism `α : f ⟶ g`; the strings at the
bottom of such a diagram make up `f` and those at its top make up `g`.  A diagram is

* a string with nothing on it, pointing upwards with the label `f`, or the string of `f` pointing
  downwards, whose label is the right adjoint of `f`: it stands for the identity of its label;
* a node marked `α` on a string, with the source of `α` below the node and its target above
  it: it stands for `α`;
* two diagrams stacked: the stack stands for the vertical composite, the lower diagram first;
* two diagrams side by side: they stand for the horizontal composite, the left diagram being
  the factor applied last;
* the cup of `f`, with the right adjoint of `f` pointing downwards on the left of `f` pointing
  upwards at its top: it stands for the unit `𝟙 ⟶ f ≫ (R f).right` of the chosen adjunction;
* the cap of `f`, with `f` pointing upwards on the left of its right adjoint pointing downwards
  at its bottom: it stands for the counit `(R f).right ≫ f ⟶ 𝟙`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.48
Convention: stated for every bicategory with a chosen right adjoint, unit and counit of each 1-morphism, the source's being the planar pivotal 2-categories; `f ≫ g` is the source's `g ∘ f`; in a bicategory that is not strict the bottom and top of a diagram are bracketed as it is built. -/
inductive StringDiagram (R : ∀ ⦃a b : B⦄ (f : a ⟶ b), RightAdjoint f) :
    ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) → Type max u v w
  /-- A string pointing upwards, with the label `f` and nothing on it: the identity of `f`. -/
  | up {a b : B} (f : a ⟶ b) : StringDiagram R (𝟙 f)
  /-- The string of `f` pointing downwards, with nothing on it: its label is the chosen right
  adjoint of `f`, and it stands for the identity of this adjoint. -/
  | down {a b : B} (f : a ⟶ b) : StringDiagram R (𝟙 (R f).right)
  /-- A node marked `α` on a string, with the label `f` below the node and `g` above it. -/
  | node {a b : B} {f g : a ⟶ b} (α : f ⟶ g) : StringDiagram R α
  /-- The diagram `upper` put on top of the diagram `lower`: the vertical composite, `lower`
  first. -/
  | stack {a b : B} {f g h : a ⟶ b} {α : f ⟶ g} {β : g ⟶ h} (lower : StringDiagram R α)
      (upper : StringDiagram R β) : StringDiagram R (α ≫ β)
  /-- The diagram `left` put on the left of the diagram `right`: the horizontal composite, in
  which the strings of `left` are applied after those of `right`. -/
  | beside {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {α : f ⟶ f'} {β : g ⟶ g'}
      (left : StringDiagram R β) (right : StringDiagram R α) : StringDiagram R (α ▷ g ≫ f' ◁ β)
  /-- The cup of `f`, a string that turns back upwards: nothing at the bottom, and at the top
  the right adjoint of `f`, pointing downwards, on the left of `f`, pointing upwards.  It stands
  for the unit of the chosen adjunction. -/
  | cup {a b : B} (f : a ⟶ b) : StringDiagram R (R f).adj.unit
  /-- The cap of `f`, a string that turns back downwards: at the bottom `f`, pointing upwards,
  on the left of its right adjoint, pointing downwards, and nothing at the top.  It stands for
  the counit of the chosen adjunction. -/
  | cap {a b : B} (f : a ⟶ b) : StringDiagram R (R f).adj.counit

end CategoryTheory.Bicategory
