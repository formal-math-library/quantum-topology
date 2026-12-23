import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocalSystemOn
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Sheaves as constructible complexes

A sheaf, placed in one degree, is a constructible complex for a stratification exactly if it is a
local system along all strata.

## Main result

* `ComplementaryLemmas.constructibleComplexes_singleFunctor_iff`
-/

universe w u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X : TopCat.{u}}

/-- The zero sheaf is a local system along every subset. -/
theorem isLocalSystemOn_of_isZero {F : X.Sheaf (ModuleCat.{u} k)} (h : IsZero F) (S : Set X) :
    F.IsLocalSystemOn S :=
  isLocalSystemOn_of_isZero_stalk fun x _ ↦ (moduleStalk k x).map_isZero h

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]

/-- A sheaf in degree `0` is a constructible complex exactly if it is a local system along all
strata. -/
theorem constructibleComplexes_singleFunctor_iff (S : X.Stratification)
    (F : X.Sheaf (ModuleCat.{u} k)) :
    S.constructibleComplexes k ((DerivedCategory.singleFunctor _ 0).obj F) ↔
      ∀ i, F.IsLocalSystemOn (S.stratum i) := by
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (X.Sheaf (ModuleCat.{u} k)) 0).app F
  refine ⟨fun h i ↦ isLocalSystemOn_of_iso e (h 0 i), fun h n i ↦ ?_⟩
  obtain rfl | hn := eq_or_ne n 0
  · exact isLocalSystemOn_of_iso e.symm (h i)
  · refine isLocalSystemOn_of_isZero ?_ _
    obtain hn | hn := lt_or_gt_of_ne hn
    · exact DerivedCategory.isZero_of_isGE _ 0 n hn
    · exact DerivedCategory.isZero_of_isLE _ 0 n hn

/-- A sheaf in degree `0` is a bounded complex. -/
theorem bounded_singleFunctor (F : X.Sheaf (ModuleCat.{u} k)) :
    DerivedCategory.TStructure.t.bounded ((DerivedCategory.singleFunctor _ 0).obj F) :=
  ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩

end ComplementaryLemmas
