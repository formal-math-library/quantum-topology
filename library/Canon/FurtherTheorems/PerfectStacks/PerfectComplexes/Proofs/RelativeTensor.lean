import Canon.Lemmas.FurtherTheorems.PerfectStacks.Proofs.Detection
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Proofs.IndCompletion
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Proofs.SheafTensor
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.ExteriorTensor
import Canon.FurtherTheorems.PerfectStacks.PerfectComplexes.Statements

/-!
# Perfect complexes on a product are a tensor product

For perfect stacks `X` and `X'` over a commutative ring `k`, the exterior product exhibits the
perfect complexes on `X ×_k X'` as the tensor product of those on `X` and those on `X'`, among
`k`-linear small stable idempotent complete infinity-categories.

## Main results

* `FurtherTheorems.PerfectStacks.perf_product_relativeTensor_proved`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k]

/-- Perfect complexes on a product are a tensor product.

Route: that compact objects are the dualisable ones on a product, and that exterior products
generate (Proposition 3.24 of the source), are `DerivedGeometry.Prestack.isPerfectQC_fibreProduct`
and `detectsInvertible_exteriorProducts`.  That the compact objects of a tensor product are the
tensor product of small stable infinity-categories (Proposition 4.4) is
`SmallTensor.isSmallStableTensor_exteriorProduct`, here over a base.  Sheaves are the Ind-completion
of perfect complexes by `isIndCompletion_perfInclusion`.  Departure: the source compares mapping
spectra by the projection formula and deduces the theorem for sheaves (Theorem 4.7); here that
theorem, `DerivedGeometry.Prestack.qc_fibreProduct_relativeTensor_proved`, comes first and is
restricted to compact objects. -/
theorem perf_product_relativeTensor_proved {X X' : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hX' : IsDerivedStack X'.obj ∧ IsPerfectQC X') :
    (∃ P, IsExteriorProduct (associativeMonoidal (perfProj X)) (associativeMonoidal (perfProj X'))
        (associativeMonoidal (perfProj (fibreProduct (toPoint X) (toPoint X'))))
        (perfMonoidalPullback (toPoint X)) (perfMonoidalPullback (toPoint X'))
        (perfMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
        (perfMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
        (associativeMonoidal (perfProj (point k))) P) ∧
      ∀ P, IsExteriorProduct (associativeMonoidal (perfProj X)) (associativeMonoidal (perfProj X'))
          (associativeMonoidal (perfProj (fibreProduct (toPoint X) (toPoint X'))))
          (perfMonoidalPullback (toPoint X)) (perfMonoidalPullback (toPoint X'))
          (perfMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
          (perfMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
          (associativeMonoidal (perfProj (point k))) P →
        IsSmallStableTensor.{u} (associativeMonoidal (perfProj (point k)))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X))
            (perfMonoidalPullback (toPoint X)))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (perfProj X'))
            (perfMonoidalPullback (toPoint X'))) P := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hpt := point.isPerfectQC k
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
  have hZ := isPerfectQC_fibreProduct hX.2 hpt hX'.2 (toPoint X) (toPoint X')
  have hqc : ∀ Y : Prestack k, IsDeltaMonoidal 1 (associativeMonoidal (qcProj Y)) := fun Y =>
    have := isSymmetricMonoidal_qcProj hq Y
    isDeltaMonoidal_associativeMonoidal (qcProj Y)
  have hf := fun {Y Z : Prestack k} (f : Y ⟶ Z) => isMonoidalFunctor_qcMonoidalPullback hq f
  have hf' := fun {Y Z : Prestack k} (f : Y ⟶ Z) => isMonoidalFunctor_perfMonoidalPullback f
  have w := FurtherTheory.hom_ext_point (fibreProduct.fst (toPoint X) (toPoint X') ≫ toPoint X)
    (fibreProduct.snd (toPoint X) (toPoint X') ≫ toPoint X')
  obtain ⟨P, hP⟩ := FurtherTheory.ExteriorProduct.exists_isExteriorProduct
    (p := associativeMonoidal (qcProj (point k))) (hqc _) (hf (toPoint X)) (hf (toPoint X'))
    (hf (fibreProduct.fst _ _)) (hf (fibreProduct.snd _ _))
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, w])
  refine ⟨FurtherTheory.ExteriorProduct.exists_isExteriorProduct (isDeltaMonoidal_perf _) (hf' _)
    (hf' _) (hf' _) (hf' _) (by rw [← perfMonoidalPullback_comp, ← perfMonoidalPullback_comp, w]),
    fun P' hP' => ?_⟩
  exact SmallTensor.isSmallStableTensor_exteriorProduct (hqc _) (isDeltaMonoidal_perf _) (hqc _)
    (isDeltaMonoidal_perf _) (hqc _) (isDeltaMonoidal_perf _) (hqc _) (isDeltaMonoidal_perf _)
    (isMonoidalFunctor_perfInclusion _) (isMonoidalFunctor_perfInclusion _)
    (isMonoidalFunctor_perfInclusion _) (isMonoidalFunctor_perfInclusion _)
    (isIndCompletion_perfInclusion hpt) (isIndCompletion_perfInclusion hX.2)
    (isIndCompletion_perfInclusion hX'.2) (isIndCompletion_perfInclusion hZ)
    (perfMonoidalPullback_inclusion _) (perfMonoidalPullback_inclusion _)
    (perfMonoidalPullback_inclusion _) (perfMonoidalPullback_inclusion _)
    (isCocontinuouslyTensored_rightModule _) (isCocontinuouslyTensored_qc _)
    (isSmallStable_perf hpt) (isSmallStable_perf hX.2) (isSmallStable_perf hX'.2)
    (isSmallStable_perf hZ) hP (isStableRelativeTensor_product hX hX' hP) hP'
    (detectsInvertible_exteriorProducts hX.2 hX'.2 hP')

end FurtherTheorems.PerfectStacks
