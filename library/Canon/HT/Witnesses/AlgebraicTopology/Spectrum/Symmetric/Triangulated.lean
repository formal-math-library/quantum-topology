import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated.SuspensionTriangles

open CategoryTheory CartesianMonoidalCategory Simplicial

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Triangulated

open SSet SSet.SymmetricSpectrum

/-- The functor `S¹ ∧ − : Sp_sS → Sp_sS`, on objects `SSet.SymmetricSpectrum.suspension`
(definitionally, so `susp_obj` is `rfl`), on morphisms `SSet.SymmetricSpectrum.suspensionHom`.
See more: Schwede, Symmetric spectra, Example 3.6. -/
def suspensionFunctor : SSet.SymmetricSpectrum.{u} ⥤ SSet.SymmetricSpectrum.{u} where
  obj X := X.suspension
  map f := suspensionHom f
  map_id X := by
    refine SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    ext k x
    induction x using Quotient.ind
    rfl
  map_comp f g := by
    refine SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    ext k x
    induction x using Quotient.ind
    rfl

/-- `suspensionFunctor` is `suspension` on objects (the law `SuspensionData.susp_obj`). -/
theorem suspensionFunctor_obj (X : SSet.SymmetricSpectrum.{u}) :
    suspensionFunctor.obj X = X.suspension :=
  rfl

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Triangulated
