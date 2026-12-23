import Canon.Lemmas.Algebra.Homology.MapExtend
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Derived functors and the derived category

The classical right derived functors of an additive functor are the cohomology of its right derived
functor on the bounded below derived category, at objects placed in degree zero.

## Main results

* `ComplementaryLemmas.nonempty_homology_rightDerivedFunctorPlus_iso_rightDerived`.
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace ComplementaryLemmas

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- An injective resolution as a complex of injective objects indexed by the integers. -/
def injectiveComplex {F : C} (I : InjectiveResolution F) : CochainComplex.Plus (InjectiveObject C) :=
  ⟨{ X i := ⟨I.cochainComplex.X i, inferInstanceAs (Injective (I.cochainComplex.X i))⟩
     d i j := ObjectProperty.homMk (I.cochainComplex.d i j)
     shape i j h := ObjectProperty.hom_ext _ (I.cochainComplex.shape i j h)
     d_comp_d' i j k _ _ := ObjectProperty.hom_ext _ (I.cochainComplex.d_comp_d i j k) },
    0, (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C) _).1
      (inferInstanceAs (I.cochainComplex.IsStrictlyGE 0))⟩

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The right derived functors are the cohomology of the total right derived functor. -/
theorem nonempty_homology_rightDerivedFunctorPlus_iso_rightDerived (G : C ⥤ D) [G.Additive] (F : C)
    (n : ℕ) : Nonempty ((Plus.homologyFunctor D n).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj F)) ≅
        (G.rightDerived n).obj F) := by
  let I := injectiveResolution F
  let M := (InjectiveObject.ι C).mapCochainComplexPlus.obj (injectiveComplex I)
  let η := G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj M)
  let i : (Plus.singleFunctor C 0).obj F ≅ Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj M) :=
    Plus.ι.preimageIso ((Plus.singleFunctorιIso C 0).app F ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).app F ≪≫ asIso (DerivedCategory.Q.map I.ι') ≪≫
        ((DerivedCategory.quotientCompQhIso C).app I.cochainComplex).symm)
  exact ⟨(Plus.homologyFunctor D n).mapIso (G.rightDerivedFunctorPlus.mapIso i ≪≫
      (asIso η).symm) ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso ((DerivedCategory.quotientCompQhIso D).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
    (HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso G I.cocomplex
      ComplexShape.embeddingUpNat) _) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl ≪≫
    (I.isoRightDerivedObj G n).symm⟩

end ComplementaryLemmas
