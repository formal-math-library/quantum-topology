import Canon.Lemmas.Algebra.Homology.MapBifunctorSingle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor
import Mathlib.Algebra.Homology.BifunctorShift

/-!
# Tensoring with the structure sheaf in a degree

The tensor product of a complex of sheaves of modules with the structure sheaf in degree `-n` is the
complex shifted by `n`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_tensorComplex_single_unit_iso`
-/

universe u

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Tensoring with the structure sheaf is the identity, naturally. -/
def tensorStructureIso (X : Scheme.{u}) :
    (tensorFunctor X).flip.obj (structureModule X) ≅ 𝟭 X.Modules :=
  NatIso.ofComponents (fun M => tensorSwap M _ ≪≫ tensorUnitIso M) fun {M N} f =>
    tensorObj_hom_ext fun U m r => by
      refine (congrArg (fun t => (tensorUnitHom N).app U ((tensorSwapHom N _).app U t))
        (ClassicalLanglands.CurveBridge.tensorMap_app_tmul f (𝟙 _) m r)).trans ?_
      refine (congrArg ((tensorUnitHom N).app U) (tensorSwapHom_tmul _ _)).trans ?_
      refine (tensorUnitHom_tmul _ _).trans (Eq.trans ?_ (congrArg (f.app U)
        ((congrArg ((tensorUnitHom M).app U) (tensorSwapHom_tmul m r)).trans
          (tensorUnitHom_tmul r m))).symm)
      exact (Hom.app_smul f _ m).symm

/-- **Tensoring with the structure sheaf in degree `-n` is the shift by `n`.** -/
theorem nonempty_tensorComplex_single_unit_iso (K : CochainComplex X.Modules ℤ) (n : ℤ) :
    Nonempty (tensorComplex K ((single X.Modules (up ℤ) (-n)).obj (structureModule X)) ≅ K⟦n⟧) := by
  let O := structureModule X
  let a : (single X.Modules (up ℤ) (-n)).obj O ≅ ((single X.Modules (up ℤ) 0).obj O)⟦n⟧ :=
    (((CochainComplex.singleFunctors X.Modules).shiftIso n (-n) 0 (by omega)).app O).symm
  have := isIso_mapBifunctorSingleRight (tensorFunctor X) O K
  exact ⟨(((tensorFunctor X).map₂HomologicalComplex (up ℤ) (up ℤ) (up ℤ)).obj K).mapIso a ≪≫
    CochainComplex.mapBifunctorShift₂Iso K _ (tensorFunctor X) n ≪≫
    (shiftFunctor _ n).mapIso ((asIso (mapBifunctorSingleRight (tensorFunctor X) O K)).symm ≪≫
      (NatIso.mapHomologicalComplex (tensorStructureIso X) (up ℤ)).app K ≪≫
        (Functor.mapHomologicalComplexIdIso _ _).app K)⟩

end AlgebraicGeometry.Scheme.Modules

end
