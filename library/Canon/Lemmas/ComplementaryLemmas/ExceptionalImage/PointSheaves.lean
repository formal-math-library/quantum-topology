import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.MicrolocalSheaf.Derived.Cut

/-!
# Sheaves on a space with one point

On a space with one point the stalk is a fully faithful functor, so sheaves of vector spaces split.

## Main results

* `ComplementaryLemmas.fullyFaithfulStalk`
* `ComplementaryLemmas.splitMonoCategory_sheaf`
-/

universe u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {X : TopCat.{u}} [Subsingleton X]

open scoped Classical in
/-- On a space with one point the stalk is a fully faithful functor. -/
def fullyFaithfulStalk (R : Type u) [Ring R] (x : X) : (moduleStalk R x).FullyFaithful :=
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x
  have h (A : ModuleCat.{u} R) : IsIso (adj.counit.app A) :=
    inferInstanceAs (IsIso (skyscraperPresheafStalkOfSpecializes x A specializes_rfl).hom)
  have (F : X.Sheaf (ModuleCat.{u} R)) : IsIso (adj.unit.app F) := isIso_of_moduleStalk _ fun y ↦ by
    obtain rfl := Subsingleton.elim x y
    exact IsIso.of_isIso_fac_right (adj.left_triangle_components F)
  have := NatIso.isIso_of_isIso_app adj.unit
  adj.fullyFaithfulLOfIsIsoUnit

/-- On a space with one point every monomorphism of sheaves of vector spaces splits. -/
theorem splitMonoCategory_sheaf (k : Type u) [Field k] (x : X) :
    SplitMonoCategory (X.Sheaf (ModuleCat.{u} k)) :=
  have := ModuleCat.splitMonoCategory.{u} k
  have := (fullyFaithfulStalk k x).full
  have := (fullyFaithfulStalk k x).faithful
  splitMonoCategory_of_fullyFaithful (moduleStalk k x)

end ComplementaryLemmas
