import Canon.DerivedGeometry.IntegralTransforms.Proofs.RelativeTensor
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.LoopStack

/-!
# The bar construction in the trace of sheaves on a perfect stack

The universal functor of a trace leaves a bar construction `M ×_A N`, which is identified with the
diagram of the colimit cone of the trace.  For sheaves on a perfect stack this identification takes
the two members of the diagram over `[0]` to `M` and to `N`, and the functor has the universal
property of the tensor product of `M` and `N` over `A`, which does not mention the identification.

## Main results

* `DerivedGeometry.Prestack.exists_trace_identification`
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The trace of sheaves on a perfect stack does not depend on how the bar construction is
identified** with the diagram of the colimit cone.  The sheaves on the loop stack are the value of
the trace, and every exterior product `P` of sheaves is universal among the functors of two
variables that balance the actions `r` and `l` of sheaves on `X ×_k X`
(`InfinityCat.IsStableRelativeTensor`, a part of `FieldTheoryResults.SurfaceTFT.IsBarModel`).  Moreover `P` is
the colimit cone by an identification that takes the two members over `[0]` to the sheaves on `X`
and on the path replacement of the diagonal, each by an equivalence. -/
theorem exists_trace_identification {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    let δ := diagonalOverGround X
    ∃ B b H L, IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
      FurtherTheory.IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
      FurtherTheory.IsAlgebraOver B L (qcProj (loopStack X))
        (b ≫ qcPullback (toPoint (loopStack X))) ∧
      (∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement δ)))
          (associativeMonoidal (qcProj (loopStack X))) (qcMonoidalPullback δ)
          (qcMonoidalPullback (pathReplacement.proj δ)) (qcMonoidalPullback (fibreProduct.fst δ δ))
          (qcMonoidalPullback (fibreProduct.toPathReplacement δ δ))
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) P) ∧
      ∀ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement δ)))
          (associativeMonoidal (qcProj (loopStack X))) (qcMonoidalPullback δ)
          (qcMonoidalPullback (pathReplacement.proj δ)) (qcMonoidalPullback (fibreProduct.fst δ δ))
          (qcMonoidalPullback (fibreProduct.toPathReplacement δ δ))
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) P →
        FurtherNotions.IsSelfPairing.{u} (commutativeModulesOver.proj PrLTensor.proj B)
          ((commutativeModulesOver PrLTensor.proj B).ι ≫ commutativeModules.forget PrLTensor.proj)
          (underlyingAssociative _ H) ((commutativeAlgebraForget _).app _ L).1
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback δ))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement δ)))
            (qcMonoidalPullback (pathReplacement.proj δ))) P ∧
        ∃ c, IsHochschildTrace (commutativeModulesOver.proj PrLTensor.proj B)
            (underlyingAssociative _ H) c ∧
          c.app _ barConeApex = ((commutativeAlgebraForget _).app _ L).1 ∧
          FieldTheoryResults.SurfaceTFT.IsBarModel.{u} (c ≫ FurtherTheory.forgetLinear B)
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback δ))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement δ)))
              (qcMonoidalPullback (pathReplacement.proj δ))) P := by
  intro δ
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hk : IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
    ⟨point.isDerivedStack k, point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj⟩
  have hP : IsDerivedStack (fibreProduct (toPoint X) (toPoint X)).obj ∧
      IsPerfectQC (fibreProduct (toPoint X) (toPoint X)) :=
    ⟨isDerivedStack_fibreProduct _ _ hX.1 hX.1 hk.1, isPerfectQC_fibreProduct hX.2 hk.2 hX.2 _ _⟩
  obtain ⟨-, hex, hT⟩ := qc_fibreProduct_relativeTensor_of_pushforward hq
    (fun hA hB _ a b => exists_qcPushforward_detection hq hA.2 hB.2 a b)
    (fun _ hB hC a b => isExchangeEquivalence_qc_fst hq hB.2 hC.2 a b) hX hP hX δ δ
  obtain ⟨B, b, H, L, hb, hH, hL, h⟩ := FurtherNotions.TraceBar.exists_isSelfPairing_loopStack hX.2
  exact ⟨B, b, H, L, hb, hH, hL, hex, fun P hP => h P hP (hT P hP)⟩

end DerivedGeometry.Prestack
