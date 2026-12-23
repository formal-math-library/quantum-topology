import Canon.Lemmas.Algebra.Homology.TotalisationSingle
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTor

/-!
# The cohomology of the derived tensor product of a module

The derived tensor product of a module in degree zero is the tensored resolution of the module. So
its cohomology in degree zero is the tensor product, naturally in the module, and near a point
where the stalks have no higher Tor it has no other cohomology.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedTensorSingleHomologyIso`
* `ClassicalLanglands.RelativeBimodule.isZero_stalk_homology_derivedTensor_single`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (moduleStalk)

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- The derived tensor product of a module in degree zero is its tensored resolution. -/
def derivedTensorSingleIso :
    DerivedCategory.singleFunctor (SheafOfModules.{u} R) 0 ⋙ derivedTensor α T ≅
      tensorResolution α T ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ _ 0) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (derivedTensorFactors α T) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (totalisationOnSingleIso (A := SheafOfModules.{u} R) (B := SheafOfModules.{u} S)
        (tensorResolution α T)) _

/-- The cohomology of the derived tensor product of a module is that of the tensored resolution. -/
def derivedTensorSingleHomology (i : ℤ) :
    DerivedCategory.singleFunctor (SheafOfModules.{u} R) 0 ⋙ derivedTensor α T ⋙
        DerivedCategory.homologyFunctor _ i ≅
      tensorResolution α T ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (derivedTensorSingleIso α T) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors _ i)

/-- **In degree zero it is the tensor product**, naturally in the module. -/
def derivedTensorSingleHomologyIso :
    DerivedCategory.singleFunctor (SheafOfModules.{u} R) 0 ⋙ derivedTensor α T ⋙
        DerivedCategory.homologyFunctor _ 0 ≅ T.sheafTensorOnSheaves :=
  haveI : ∀ M, IsIso ((Functor.whiskerRight (tensorResolutionAugmentation α T)
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0)).app M) := fun M =>
    (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_zero_tensorResolutionAugmentation α T M)
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerRight (tensorResolutionAugmentation α T)
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0))
  derivedTensorSingleHomology α T 0 ≪≫ asIso (Functor.whiskerRight
      (tensorResolutionAugmentation α T) (HomologicalComplex.homologyFunctor _ _ 0)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (HomologicalComplex.homologyFunctorSingleIso _ _ 0) ≪≫
    Functor.rightUnitor _

/-- **Without higher Tor at a point the derived tensor product of a module has no cohomology
there outside degree zero.** -/
theorem isZero_stalk_homology_derivedTensor_single (M : SheafOfModules.{u} R) (x : X)
    (h : T.IsTorAcyclicAt x ((moduleStalk R.obj (f x)).obj ((SheafOfModules.forget R).obj M)))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((SheafOfModules.stalkAb S x).obj ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedTensor α T).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} R) 0).obj M)))) := by
  refine IsZero.of_iso ?_
    ((SheafOfModules.stalkAb S x).mapIso ((derivedTensorSingleHomology α T i).app M))
  rcases lt_or_gt_of_ne hi with hi | hi
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -((n + 1 : ℕ) : ℤ) := ⟨(-i).toNat - 1, by omega⟩
    exact (h n).of_iso (tensorResolutionStalkHomologyIso α T M x n)
  · exact (SheafOfModules.stalkAb S x).map_isZero
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (HomologicalComplex.ExactAt.of_isZero
        (T.sheafTensor.map_isZero (HomologicalComplex.isZero_extend_X _ _ i
          fun n (hn : -(n : ℤ) = i) => by omega))))

end ClassicalLanglands.RelativeBimodule

end
