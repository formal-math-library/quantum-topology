import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.EquivalentFactor
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.DerivedGeometry.MappingStack
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# The trace of sheaves on a prestack from the relative tensor product

For a map `g : U ⟶ Y` the constant paths identify sheaves on the path replacement of `g` with
those on `U` over sheaves on `Y`.  So if sheaves on `X ×_Y U` are the relative tensor product of
those on `X` and on the path replacement, they are that of those on `X` and on `U`, by a functor
that restricts to the exterior product; for the diagonal this is the trace of sheaves on a
prestack (Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.1).

The family of modules over simplicial algebras is assumed to be a coCartesian family.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_fibreMap_qcMonoidalPullback`
* `DerivedGeometry.Prestack.exists_stableRelativeTensor_of_pathReplacement`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Limits

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {X U Y : Prestack k}

include hq

/-- Monoidal pullback that is an equivalence is one on sheaves. -/
theorem isEquivalence_fibreMap_qcMonoidalPullback (v : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (qcMonoidalPullback v)) :
    InfinityCat.IsEquivalence
      (fibreMap (qcMonoidalPullback v) (qcMonoidalPullback_proj v) (NDelta.corolla 1)) := by
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq Y
  have hX := (isDeltaMonoidal_associativeMonoidal (qcProj X)).isCoCartesianFibration
  have hY := (isDeltaMonoidal_associativeMonoidal (qcProj Y)).isCoCartesianFibration
  have := hX.1
  have := hY.1
  have := quasicategory_nDelta_one.{u + 1}
  exact (he.isEquivalenceOver hY hX (qcMonoidalPullback_proj v)).isEquivalence_fibreMap _

/-- **A relative tensor product with the path replacement gives one with the stack.**  The three
maps are as in the description of the trace. -/
theorem exists_stableRelativeTensor_of_pathReplacement (f : X ⟶ Y) (g : U ⟶ Y)
    (he : InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g)))
    {P₀ : functorBar (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement g))) (qcMonoidalPullback f)
        (qcMonoidalPullback (pathReplacement.proj g)) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP₀ : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P₀)
    (hR₀ : IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g))) P₀) :
    ∃ (P : functorBar (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj U))
          (qcMonoidalPullback f) (qcMonoidalPullback g) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1}))
      (J : functorBar (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        functorBar (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj U))
          (qcMonoidalPullback f) (qcMonoidalPullback g))
      (S : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback g)),
      IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj U)) (qcMonoidalPullback g))
          P ∧
        IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) S ∧
        J ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ∧
        J ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ S ∧
        InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcProj Y)) (J ≫ P) := by
  have hS := fun Z : Prestack k => isSymmetricMonoidal_qcProj hq Z
  have hD := fun Z : Prestack k =>
    @isDeltaMonoidal_associativeMonoidal _ (qcProj Z) (hS Z)
  exact hP₀.exists_pushforward (hD Y) (hD X) (hD _) (hD U) (hD _)
    (isMonoidalFunctor_qcMonoidalPullback hq _)
    (by rw [← qcMonoidalPullback_comp, pathReplacement.incl_proj])
    (isEquivalence_fibreMap_qcMonoidalPullback hq _ he) hR₀

end DerivedGeometry.Prestack
