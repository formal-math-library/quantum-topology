import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesDerived

/-!
# Direct and inverse images of D-modules are triangulated

The derived direct image of `f⁻¹D_Y`-modules is computed by K-injective complexes and the derived
tensor product by totalisations, so the direct and derived inverse images of complexes of
D-modules commute with shifts and are triangulated.  The former is right adjoint to `f⁻¹`.

* `ClassicalLanglands.derivedPushforwardModulesAdjunction`: `f⁻¹ ⊣ Rf_*`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

section

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u}
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

instance : (derivedPushforwardModules f).CommShift ℤ :=
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  inferInstanceAs ((DerivedCategory.kInjectiveDerived (pushforwardModules f)).CommShift ℤ)

instance : (derivedPushforwardModules f).IsTriangulated :=
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  inferInstanceAs (DerivedCategory.kInjectiveDerived (pushforwardModules f)).IsTriangulated

/-- `f⁻¹` is left adjoint to the derived direct image of `f⁻¹D_Y`-modules. -/
def derivedPushforwardModulesAdjunction :
    (inverseImageModules f.left.base (differentialOperatorSheaf Y)).mapDerivedCategory ⊣
      derivedPushforwardModules f :=
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  derivedInverseImageAdjunction f.left.base (differentialOperatorSheaf Y)

end

section

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

instance : (directImage f).CommShift ℤ := by
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  letI : (derivedPushforwardModules f).CommShift ℤ := inferInstance
  exact Functor.CommShift.comp (A := ℤ)
    (RelativeBimodule.derivedTensor (constantsHom X) (transferBimoduleLeft f))
    (derivedPushforwardModules f)

instance : (directImage f).IsTriangulated := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  let : (derivedPushforwardModules f).CommShift ℤ := inferInstance
  have : (derivedPushforwardModules f).IsTriangulated := inferInstance
  exact Functor.IsTriangulated.instComp
    (RelativeBimodule.derivedTensor (constantsHom X) (transferBimoduleLeft f))
    (derivedPushforwardModules f)

end

section

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

instance : (derivedInverseImage f).CommShift ℤ :=
  inferInstanceAs ((RelativeBimodule.derivedTensor (constantsHom Y)
    (transferBimodule f)).CommShift ℤ)

instance : (derivedInverseImage f).IsTriangulated :=
  inferInstanceAs (RelativeBimodule.derivedTensor (constantsHom Y)
    (transferBimodule f)).IsTriangulated

end

end ClassicalLanglands
