/-
Closing a class of morphisms under pushouts followed by transfinite composition.
-/
import Canon.CategoryTheory.SmallObject.RelativeCellComplex

/-!
# Transfinite compositions of pushouts

Let `T` be a class of morphisms in a category.  Taking all pushouts of members of `T`, and then all
transfinite compositions of those pushouts, produces a class containing `T`.  Weakly saturated
classes are defined by closure under three operations: pushouts, transfinite compositions and
retracts.  Being closed under the construction of this file accounts for the first two of them,
and leaves only retracts.

## Main definitions

* `CategoryTheory.MorphismProperty.transfinitePushouts`: the class of all transfinite compositions
  of pushouts of members of `T`.
* `CategoryTheory.MorphismProperty.IsStableUnderTransfinitePushouts`: the condition that this class
  is contained in `T`.
-/

universe w v u

namespace CategoryTheory

namespace MorphismProperty

variable {D : Type u} [Category.{v} D] (T : MorphismProperty D)

/-- The morphisms that can be written as a transfinite composition of pushouts of members of `T`.
The composition is taken along a diagram indexed by a well-ordered type in the universe `w`, and
every step of the diagram is required to be a pushout of some morphism in `T`. -/
@[pp_with_univ]
def transfinitePushouts : MorphismProperty D :=
  transfiniteCompositions.{w} (pushouts T)

/-- The condition on a class `T` of morphisms that it be closed under transfinite compositions of
pushouts: composing pushouts of members of `T` along a well-ordered type in the universe `w` never
leads outside `T`. -/
class IsStableUnderTransfinitePushouts : Prop where
  /-- The class `T` contains each transfinite composition of pushouts of its members. -/
  transfinitePushouts_le :
    transfinitePushouts.{w} T ≤ T

end MorphismProperty

end CategoryTheory
