import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EntryExchange
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor.BaseChange
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits

/-!
# Sheaves on fibre products of perfect stacks are universal among balanced functors

For maps `f : X ⟶ Y` and `g : Z ⟶ Y` of perfect stacks over a commutative ring, every exterior
product of sheaves on `X` and on the path replacement of `g` is balanced, preserves colimits in
each variable and is universal among such functors into all infinity-categories with small
colimits (Ben-Zvi, Francis and Nadler, Theorem 4.7).

## Main results

* `DerivedGeometry.Prestack.isEquivalence_balancedRestriction_fibreProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

/-- **Exterior products of sheaves on perfect stacks are universal among balanced functors** into
infinity-categories with small colimits. -/
theorem isEquivalence_balancedRestriction_fibreProduct (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hZ : IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y)
    {P : functorBar (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})}
    (hP : InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj g))
      (qcMonoidalPullback (fibreProduct.fst f g))
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (associativeMonoidal (qcProj Y)) P) :
    ∃ hbal : IsBalancedCocontinuous.{u} (associativeMonoidal (qcProj Y))
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g))) P,
      ∀ (E : SSet.{u + 1}) [SSet.Quasicategory E],
        (∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) → HasColimitsOfShape K E) →
          InfinityCat.IsEquivalence (balancedRestriction hbal E) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  obtain ⟨G, ⟨adj⟩, hG, hdet⟩ := exists_qcPushforward_detection hq hX hY f g (Z := Z)
  have hT := preservesColimitsInEachVariable_qc hq hmod
  have hU := isPerfectQC_pathReplacement hq hT g hZ hY.1
  have hW := isPerfectQC_fibreProduct_of_detection hq hT f g hX hZ hY.1 adj hG hdet
  obtain ⟨Gp, adjp, -, -⟩ := exists_qcPushforward hq hmod (pathReplacement.proj g) hU hY
  obtain ⟨Gb, adjb, -, -⟩ := exists_qcPushforward hq hmod (fibreProduct.fst f g) hW hX
  exact isEquivalence_balancedRestriction_of_baseChange hq f g hmod hY hX hU hW
      (fun {_} adjg {_} adjD he => isIso_exchangeMap_entryColours_of_isExchangeEquivalence
        (A := qcMonoidal hq Y) (B := qcMonoidal hq (pathReplacement g)) (C := qcMonoidal hq X)
        (E := qcMonoidal hq (fibreProduct f g)) _ _
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)) _
        (qcMonoidalPullback_proj (pathReplacement.proj g)) (qcMonoidalPullback_proj f)
        (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
        (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_proj])
        adjp adjb (isExchangeEquivalence_qc_fst hq hY hZ f g adjp adjb) adjg adjD he)
      (fun m n hm hn hmdet hndet W hW' =>
        qc_isZero_of_detection hq f g hdet m n hm hn hmdet hndet W hW') hP

end DerivedGeometry.Prestack
