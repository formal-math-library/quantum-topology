import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.ReversedLaws
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Transformations

/-!
# The tensor product of a symmetric monoidal infinity-category satisfies the laws of an action

See more: Lurie, *Higher algebra*, Remark 2.1.2.20.

## Main results

* `ComplementaryLemmas.CoherentMonoidal.actionLaws_tensor`: the laws for the tensor product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.Operators

namespace ComplementaryLemmas.CoherentMonoidal

/-- The tensor product of a symmetric monoidal infinity-category, with its associativity and
unitality, satisfies the pentagon and the triangle. -/
instance actionLaws_tensor {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
    {e : (underlyingSSet C) _⦋0⦌} (he : C.IsUnitObject e) :
    ActionLaws (associator hT) (rightUnitor hT he) (associator hT) (leftUnitor hT he) :=
  actionLaws_iff.2 ⟨exists_pentagon hT, triangle_transformation hT he⟩

end ComplementaryLemmas.CoherentMonoidal
