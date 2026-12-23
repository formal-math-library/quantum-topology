import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage

/-!
# Restriction to an open keeps K-injective complexes

For a sheaf of rings `R` on a space `X` and an open `D`, restriction of `R`-modules to `D` has an
exact left adjoint, extension by zero: the sections of the direct image that are supported in `D`.
So restriction preserves K-injective complexes.

## Main definitions

* `ClassicalLanglands.extendByZeroModules`: extension by zero from an open.
* `ClassicalLanglands.extendByZeroModulesAdjunction`: it is left adjoint to restriction.

## Main results

* `ClassicalLanglands.isKInjective_restrictModules`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite LanglandsStatement

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} (D : Opens X) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The two descriptions of `j_* j^*` agree. -/
def openDirectImageIso :
    openDirectImage (R := R) D ≅ restrictModules D R ⋙ directImageModules D R :=
  (Iso.refl _ : openDirectImage (R := R) D ≅ extendFromOpen D R) ≪≫
    (restrictDirectImageIso D R).symm

/-- Extension by zero of modules from an open: the supported sections of the direct image. -/
def extendByZeroModules : SheafOfModules.{u} (restrictSheafRing D R) ⥤ SheafOfModules.{u} R :=
  directImageModules D R ⋙ sectionsSupportedInFunctor D

/-- Extension by zero is left adjoint to restriction. -/
def extendByZeroModulesAdjunction : extendByZeroModules D R ⊣ restrictModules D R :=
  (openDirectImageAdj (R := R) D).restrictFullyFaithful
    (restrictModulesAdjunction D R).fullyFaithfulROfIsIsoCounit (Functor.FullyFaithful.id _)
    (Iso.refl _) (openDirectImageIso D R)

instance : (extendByZeroModules D R).Additive :=
  (extendByZeroModulesAdjunction D R).left_adjoint_additive

instance : PreservesFiniteColimits (extendByZeroModules D R) :=
  have : PreservesColimitsOfSize.{0, 0} (extendByZeroModules D R) :=
    (extendByZeroModulesAdjunction D R).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance : PreservesFiniteLimits (extendByZeroModules D R) := by
  have : PreservesLimitsOfSize.{0, 0} (directImageModules D R) :=
    (restrictModulesAdjunction D R).rightAdjoint_preservesLimits
  have : (extendByZeroModules D R).PreservesMonomorphisms := by
    unfold extendByZeroModules
    infer_instance
  have := (extendByZeroModules D R).preservesHomology_of_preservesMonos_and_cokernels
  exact (extendByZeroModules D R).preservesFiniteLimits_of_preservesHomology

/-- **Restriction to an open keeps K-injective complexes.** -/
theorem isKInjective_restrictModules (I : CochainComplex (SheafOfModules.{u} R) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((restrictModules D R).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  (extendByZeroModulesAdjunction D R).isKInjective_mapHomologicalComplex_obj I

end ClassicalLanglands
