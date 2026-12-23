/-
The transformation of an algebra of sums that forgets every member.
-/
import Canon.Lemmas.FactorizationHomology.OpenFamiliesSum

/-!
# Forgetting every member

For a superadditive function the maps that send every member of a family to the base point form
a natural transformation from the functor of families of values to itself.

## Main definition

* `FactorizationHomology.forgetTransformation`: this transformation.
-/

universe u

open CategoryTheory TopologicalSpace InfinityCat

namespace FactorizationHomology

variable {X : Type u} [TopologicalSpace X] {L : Type u} [AddCommMonoid L] [PartialOrder L]
  [IsOrderedAddMonoid L] {v : Opens X → L}

/-- The natural transformation that forgets every member. -/
def forgetTransformation (hv : IsSuperadditive v) : hv.sumFunctor ⟶ hv.sumFunctor where
  app U := ⟨fun _ => none, fun b => by
    refine le_trans (le_of_eq ?_) (hv.nonneg (U.mem b))
    exact Finset.sum_eq_zero fun _ _ => if_neg (by simp)⟩
  naturality U V f := by
    refine Subtype.ext (funext fun a => ?_)
    change (f.1 a).bind (fun _ => none) = Option.bind none (hv.sumFunctor.map f).1
    cases f.1 a <;> rfl

end FactorizationHomology
