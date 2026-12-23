import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeGenerator
import Canon.Lemmas.FurtherTheory.InfinityCat.CompactGenerator
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Compact complexes with restricted scalars

If the target of a map of rings is compact as a module over the source, then restriction of
scalars keeps compact objects of derived categories.

## Main results

* `DerivedCategory.factorsFiniteSums_restrictScalars`
-/

universe w w' u

open CategoryTheory Limits Triangulated CompactThick

noncomputable section

namespace DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- **Restriction of scalars keeps compact complexes** if it keeps the free module of rank one. -/
theorem factorsFiniteSums_restrictScalars (f : R →+* S)
    (h : factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
      ((singleFunctor _ 0).obj ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S))))
    {K : CochainComplex (ModuleCat.{u} S) ℤ}
    (hK : factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} S)) (Q.obj K)) :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
      (Q.obj (((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj K)) := by
  let F := (ModuleCat.restrictScalars.{u} f).mapDerivedCategory
  let P := (factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))).inverseImage F
  have : P.IsStableUnderRetracts :=
    ⟨fun r hY => FurtherTheory.factorsFiniteSums_of_retract (r.map F) hY⟩
  have hP : P ((singleFunctor _ 0).obj (ModuleCat.of S S)) :=
    (factorsFiniteSums.{u} _).prop_of_iso
      ((ModuleCat.restrictScalars.{u} f).mapDerivedCategorySingleFunctor 0 |>.app _).symm h
  exact (factorsFiniteSums.{u} _).prop_of_iso
    ((ModuleCat.restrictScalars.{u} f).mapDerivedCategoryFactors.app K)
    (prop_of_factorsFiniteSums (fun _ : PUnit.{u + 1} => (singleFunctor _ 0).obj (ModuleCat.of S S))
      P (fun _ => factorsFiniteSums_free) (fun _ => hP)
      (fun X hX => isZero_of_free_shift (hX ⟨⟩)) hK)

end DerivedCategory

end
