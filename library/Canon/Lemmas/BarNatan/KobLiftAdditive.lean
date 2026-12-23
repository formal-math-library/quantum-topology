/-
The extension of an additive functor on `Cob³/l` to formal complexes is additive.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.KobLift

/-!
# Additivity of the extension of a functor to formal complexes

The extension `BarNatan.kobLift F` of an additive functor `F` from `Cob³/l` to an abelian
category to the formal complexes is additive.  A multiple of the identity of a complex that is
zero gives a multiple of the identity of its homology that is zero.

## Main results

* `BarNatan.kobLift_additive`: the extension is an additive functor.
* `BarNatan.zsmul_id_homology_eq_zero`: if a multiple of the identity of the complex that `F`
  makes of a formal complex is zero, so is that multiple of the identity of its homology.
-/

open CategoryTheory

namespace BarNatan

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : ℕ} {A : Type 1} [Category.{0} A] [Abelian A] (F : Cob3l k ⥤ A) [F.Additive]

/-- The extension of an additive functor to formal complexes is additive. -/
instance kobLift_additive : (kobLift F).Additive where
  map_add {_ _ f g} := (finiteLength A).ι.map_injective
    (((finiteLength (Mat_ (Cob3l k))).ι ⋙
      (Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ)).map_add (f := f) (g := g))

/-- If a multiple of the identity of the complex that `F` makes of a formal complex is zero, so
is that multiple of the identity of the homology of the complex, in every degree. -/
theorem zsmul_id_homology_eq_zero (K : Kom (Mat_ (Cob3l k))) (n : ℤ)
    (h : n • 𝟙 ((kobLift F).obj K) = 0) (r : ℤ) : n • 𝟙 ((homology F r).obj ⟨K⟩) = 0 :=
  ((congrArg (n • ·) (((finiteLength A).ι ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).map_id _).symm).trans
    (((finiteLength A).ι ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).map_zsmul).symm).trans
    ((congrArg ((finiteLength A).ι ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).map h).trans
      (((finiteLength A).ι ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) r).map_zero _ _))

end BarNatan
