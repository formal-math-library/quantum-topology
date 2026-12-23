import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.PointFunctors
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic

/-!
# The projection of the rational line to the point

On the rational point `D` is holonomic, so its inverse image along the projection of the affine
line is a holonomic module in degree zero, and it is not zero.

## Main definitions

* `ClassicalLanglands.rationalProjection`: the map from the line to the point.

## Main results

* `ClassicalLanglands.RationalPoint.isHolonomicDModule_unit`
* `ClassicalLanglands.RationalPoint.exists_holonomic_iso_derivedInverseImage`
-/

noncomputable section

universe w w'

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

/-- The map from the affine line to the point over `ℚ`. -/
def rationalProjection : rationalLine ⟶ rationalPoint :=
  Over.homMk rationalLine.hom (Category.comp_id _)

instance smooth_rationalProjection : Smooth rationalProjection.left :=
  smooth_rationalLine

instance quasiCompact_rationalLine : QuasiCompact rationalLine.hom :=
  inferInstanceAs (QuasiCompact (Spec.map _))

instance nonempty_rationalLine : Nonempty rationalLine.left :=
  inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial Unit ℚ)))

namespace RationalPoint

/-- On the rational point `D` is holonomic, being the module of functions. -/
theorem isHolonomicDModule_unit :
    IsHolonomicDModule (SheafOfModules.unit (differentialOperatorSheaf rationalPoint)) := by
  have := subsingleton_rationalPoint
  have := nontrivial_sections_top (X := rationalPoint)
  obtain ⟨e⟩ := nonempty_iso_unit_of_injective (X := rationalPoint)
    algebraMap_surjective_rationalPoint (structureModule rationalPoint)
    (1 : Γ(rationalPoint.left, ⊤)) (one_ne_zero (α := Γ(rationalPoint.left, ⊤)))
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom.toAddMonoidHom
    (ConcreteCategory.bijective_of_isIso (C := CommRingCat)
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom).1
  exact ObjectProperty.prop_of_iso _ e.symm isHolonomicDModule_structureModule

/-- The inverse image of `D` along the projection of the line is a non-zero holonomic module in
degree zero. -/
theorem exists_holonomic_iso_derivedInverseImage
    [HasDerivedCategory.{w} (SheafOfModules.{0} (differentialOperatorSheaf rationalPoint))]
    [HasDerivedCategory.{w'} (SheafOfModules.{0} (differentialOperatorSheaf rationalLine))] :
    ∃ M : SheafOfModules.{0} (differentialOperatorSheaf rationalLine),
      IsHolonomicDModule M ∧ ¬ IsZero M ∧
        Nonempty ((derivedInverseImage rationalProjection).obj (operatorsComplex rationalPoint) ≅
          (DerivedCategory.singleFunctor _ 0).obj M) := by
  obtain ⟨e⟩ := RelativeBimodule.nonempty_derivedTensor_free (constantsHom rationalPoint)
    (transferBimodule rationalProjection)
  let u := freeModuleUnitIso (differentialOperatorSheaf rationalPoint)
  exact ⟨_, isHolonomicDModule_transferPullback rationalProjection
      (ObjectProperty.prop_of_iso _ u.symm isHolonomicDModule_unit),
    not_isZero_transfer_free rationalProjection,
    ⟨(derivedInverseImage rationalProjection).mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso u.symm) ≪≫ e⟩⟩

end RationalPoint

end ClassicalLanglands

end
