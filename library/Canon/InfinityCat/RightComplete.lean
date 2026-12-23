import Canon.InfinityCat.RightComplete.Completion

/-!
# Right complete t-structures

A stable infinity-category with a t-structure maps to its right completion by the functor that
sends an object to the tower of its covers.  The t-structure is right complete when this functor is
an equivalence.

## Main definitions

* `InfinityCat.IsRightComplete C P Q`: the t-structure is right complete.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The classes `P` and `Q` are the connective and coconnective parts of a right complete
t-structure on the stable infinity-category `C`: the functor to the right completion that sends
each object to the tower of its covers is an equivalence.

See more: lurie-ha p.46 ; lurie-ha p.45
Convention: P and Q are any classes of objects of a simplicial set C, and that they are a t-structure is part of the notion; every t-structure has such a functor, and any two of them are naturally equivalent. -/
def IsRightComplete (C : SSet.{u}) (P Q : Set (C _⦋0⦌)) : Prop :=
  IsTStructure C P Q ∧
    ∃ F : C ⟶ (rightCompletion C P Q : SSet.{u}), IsCoverFunctor P Q F ∧ IsEquivalence F

end InfinityCat
