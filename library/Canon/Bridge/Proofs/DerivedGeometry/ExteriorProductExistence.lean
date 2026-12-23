import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Existence

/-!
# Exterior products of quasi-coherent sheaves exist

For the projections `p : Z ⟶ X` and `q : Z ⟶ Y` of a product of prestacks there is an exterior
product `(F, G) ↦ p^* F ⊗ q^* G`, bilinear over the complexes.

## Main results

* `DerivedGeometry.Prestack.exists_isExteriorProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Maps to the point are unique. -/
theorem comp_toPoint {X Z : Prestack k} (p : Z ⟶ X) : p ≫ toPoint X = toPoint Z :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj p))

variable [Algebra ℚ k] [Quasicategory (DGAlgebra k)]

/-- **Exterior products of quasi-coherent sheaves exist.** -/
theorem exists_isExteriorProduct (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y} (h : IsProduct p q) :
    ∃ P, IsExteriorProduct p q P :=
  have ⟨P, hP⟩ := exists_isExternalTensorProduct (isSymmetricMonoidal_qcohProj hq (point k))
    (isSymmetricMonoidal_qcohProj hq X) (isSymmetricMonoidal_qcohProj hq Y)
    (isSymmetricMonoidal_qcohProj hq Z) (isSymMonFunctor_pullback hq (toPoint X))
    (isSymMonFunctor_pullback hq (toPoint Y)) (isSymMonFunctor_pullback hq p)
    (isSymMonFunctor_pullback hq q)
    ((pullback_comp p (toPoint X)).symm.trans (congrArg pullback (comp_toPoint p)))
    ((pullback_comp q (toPoint Y)).symm.trans (congrArg pullback (comp_toPoint q)))
  ⟨P, h, hP⟩

end DerivedGeometry.Prestack
