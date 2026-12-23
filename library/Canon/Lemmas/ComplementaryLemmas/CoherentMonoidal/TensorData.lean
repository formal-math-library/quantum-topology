import Canon.CategoryTheory.Presentable.DGCategory
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.TensorLaws

/-!
# The monoidal structure on the underlying infinity-category

A symmetric monoidal infinity-category, in the sense of a coCartesian fibration, with a tensor
product and a unit object gives the structure `SSet.MonoidalData` on its underlying
infinity-category, provided that the chosen associativity and unit homotopies obey the pentagon and
triangle rules. These rules are a hypothesis here and are not proved.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20.

## Main definitions

* `ComplementaryLemmas.CoherentMonoidal.monoidalData`: the monoidal structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.Operators

namespace ComplementaryLemmas.CoherentMonoidal

/-- The monoidal structure on the underlying infinity-category of a symmetric monoidal
infinity-category. -/
noncomputable def monoidalData {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
    {e : (underlyingSSet C) _⦋0⦌} (he : C.IsUnitObject e)
    [hcoh : AdditionalLemmas.IsCoherent (associator hT) (rightUnitor hT he) (associator hT)
      (leftUnitor hT he)] :
    SSet.MonoidalData (underlyingSSet C) where
  tensor := T
  unit := e
  associator := associator hT
  leftUnitor := leftUnitor hT he
  rightUnitor := rightUnitor hT he
  invertible := ⟨associator_componentwiseInvertible hT, leftUnitor_componentwiseInvertible hT he,
    rightUnitor_componentwiseInvertible hT he⟩
  coherent := hcoh

end ComplementaryLemmas.CoherentMonoidal
