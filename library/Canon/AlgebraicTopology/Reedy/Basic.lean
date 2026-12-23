import Mathlib.AlgebraicTopology.Reedy.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory

universe v u w

open CategoryTheory

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

namespace ReedyStructure

variable {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type w} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- A Reedy category is *upwards-directed* when its degree-lowering wide subcategory `I^dn`
consists only of identities, so that every non-identity map raises degree (a direct category;
e.g. the pushout shape `1 ← 0 → 2`). The names are chosen so that upwards-directed means every
non-identity map raises degree; compare Dugger, Example 13.7(d) and Proposition 13.12.
`IsUpwardsDirected` differs from the naming in Dugger's printed Definition 13.6.
See more: Dugger, A primer on homotopy colimits, Definition 13.6.
Catalogue: ht-def-directed-reedy-category. -/
def IsUpwardsDirected (_r : ReedyStructure W₁ W₂ α) : Prop :=
  W₁ ≤ MorphismProperty.identities C

/-- A Reedy category is *downwards-directed* when its degree-raising wide subcategory `I^up`
consists only of identities, so that every non-identity map lowers degree (an inverse category).
The names are chosen so that upwards-directed means every non-identity map raises degree; compare
Dugger, Example 13.7(d) and Proposition 13.12.
`IsDownwardsDirected` differs from the naming in Dugger's printed Definition 13.6.
See more: Dugger, A primer on homotopy colimits, Definition 13.6.
Catalogue: ht-def-directed-reedy-category. -/
def IsDownwardsDirected (_r : ReedyStructure W₁ W₂ α) : Prop :=
  W₂ ≤ MorphismProperty.identities C

/-- A Reedy category is *directed* when it is upwards- or downwards-directed.
See `IsUpwardsDirected` and `IsDownwardsDirected` for the naming convention used here.
See more: Dugger, A primer on homotopy colimits, Definition 13.6.
Catalogue: ht-def-directed-reedy-category. -/
def IsDirected (r : ReedyStructure W₁ W₂ α) : Prop :=
  r.IsUpwardsDirected ∨ r.IsDownwardsDirected

/-- The *latching category* `∂(I^up ↓ i)` of a Reedy category at `i`: the full subcategory of
the over category of `i` in the wide subcategory `I^up = W₂` on all objects except the
identity of `i`. Its objects are the non-identity degree-raising maps `j → i`; its morphisms
are commuting triangles in `I^up`.
See more: Dugger, A primer on homotopy colimits, Definition 13.8(a).
Catalogue: ht-def-latching-category. -/
abbrev LatchingCategory (_r : ReedyStructure W₁ W₂ α) (i : C) : Type (max u v) :=
  ObjectProperty.FullSubcategory fun f : Over (⟨i⟩ : WideSubcategory W₂) =>
    ¬ MorphismProperty.identities _ f.hom

/-- The *matching category* `∂(i ↓ I^dn)` of a Reedy category at `i`: the full subcategory of
the under category of `i` in the wide subcategory `I^dn = W₁` on all objects except the
identity of `i`. Its objects are the non-identity degree-lowering maps `i → j`; its morphisms
are commuting triangles in `I^dn`.
Given a `ReedyStructure` `r` and an object `i`, this is the full subcategory of
`Under ⟨i⟩` in `WideSubcategory W₁` on the objects whose structure map is not an identity.
See more: Dugger, A primer on homotopy colimits, Definition 13.8(b).
Catalogue: ht-def-matching-category. -/
abbrev MatchingCategory (_r : ReedyStructure W₁ W₂ α) (i : C) : Type (max u v) :=
  ObjectProperty.FullSubcategory fun f : Under (⟨i⟩ : WideSubcategory W₁) =>
    ¬ MorphismProperty.identities _ f.hom

end ReedyStructure

end HomotopicalAlgebra
