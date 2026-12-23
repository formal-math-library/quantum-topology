/-
Compact projective objects of an enriched category.
-/
import Canon.CategoryTheory.Enriched.CompactProjective.Cocontinuous
import Canon.CategoryTheory.Enriched.Representable

/-!
# Compact projective objects of an enriched category

Let `V` be a closed symmetric monoidal category and `X` a category enriched over `V`. The objects of
arrows out of an object `x` form an enriched functor from `X` to `V`. If it preserves small colimits,
then `x` is compact projective.

## Main definitions

* `CategoryTheory.Enriched.IsCompactProjective V x`: the object `x` is compact projective.

The colimits are the weighted ones of enriched category theory. Over the category of sets they are
the colimits of diagrams. In general they include the copowers `v ⊗ y` of an object `y` by an object
`v` of `V`, which the underlying functor need not preserve if it preserves all colimits of diagrams.
-/

universe w u u₁

open CategoryTheory

namespace CategoryTheory.Enriched

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- An object `x` of a category `X` enriched over a monoidal category `V` is **compact
projective** when the enriched hom-functor out of `x`, the functor `X(x, -) : X ⥤ V` sending an
object `y` to the hom-object `X(x, y)` of `V`, preserves all small colimits.

See more: cooke-excision-skein-categories p.35
See more: brochier-jordan-snyder-dualizability p.20
Convention: an enriched category is Mathlib's `EnrichedOrdinaryCategory V X`, a category `X` with hom-objects in `V` whose points are its morphisms, and `X(x, -)` is `eCoyoneda V x`, a functor on this underlying category; small colimits are the colimits of diagrams whose shape is a category with objects and morphisms in the universe of the morphisms of `V`, as for `V` the category of sets or of modules over a ring; `V` is any monoidal category, the source asking it to be closed symmetric monoidal with all limits and colimits, and `X` is not required to be small. -/
def IsCompactProjective (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
    [SymmetricCategory V] {X : Type u₁} [EnrichedCategory V X] (x : X) : Prop :=
  ComplementaryLemmas.PreservesWeightedColimits (closedEnrichedCoyoneda V x)

end CategoryTheory.Enriched
