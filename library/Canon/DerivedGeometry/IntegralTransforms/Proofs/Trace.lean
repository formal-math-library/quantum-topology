import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceIdentification
import Canon.DerivedGeometry.IntegralTransforms.Statements

/-!
# Proof that the trace of sheaves on a perfect stack is sheaves on its loop space

For a perfect stack over any commutative ring the trace of the algebra of its sheaves is the
algebra of sheaves on the loop stack, and its enveloping algebra consists of the sheaves on the
square of the stack.

See more: D. Ben-Zvi, J. Francis, D. Nadler, J. Amer. Math. Soc. 23 (2010), 909–966.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The trace of sheaves on a perfect stack is sheaves on its loop space**, proved.

Route: Corollary 5.2, by Theorem 4.7 (`Prestack.qc_fibreProduct_relativeTensor_of_pushforward`) over
`X × X` at two copies of the diagonal.  Correspondences of perfect stacks over the point map to the
operad of presentable infinity-categories (`SurfaceTFT.exists_sheafOperadLift`), which makes the
sheaves on all tuples of such stacks modules over those on the point
(`FurtherNotions.BimoduleTuples.tupleModules`).  Those on `X × X` are the enveloping algebra of the
algebra of sheaves on `X`, by Theorem 4.7 over the point
(`FurtherNotions.BimoduleTuples.exists_isModuleCategory_constantAlgebra`).  Those on the tuples
`(X, X × X, …, X × X, X)` are its two-sided bar construction
(`FurtherNotions.TraceBar.isHochschildTrace_cone`), with the exterior product as its universal functor
(`FurtherNotions.TraceBar.isBarModel_cone`). -/
theorem qc_trace_eq_loops_proved {X : Prestack k} (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    let δ := diagonalOverGround X
    ∃ B b H L, IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
      FurtherTheory.IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
      FurtherTheory.IsAlgebraOver B L (qcProj (loopStack X))
        (b ≫ qcPullback (toPoint (loopStack X))) ∧
      FurtherTheory.IsSelfBimodule.{u} (commutativeModulesOver.proj PrLTensor.proj B)
        (FurtherTheory.forgetLinear B) (underlyingAssociative _ H)
        (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement δ)))
          (qcMonoidalPullback (pathReplacement.proj δ))) ∧
      (∃ c, IsHochschildTrace (commutativeModulesOver.proj PrLTensor.proj B)
          (underlyingAssociative _ H) c ∧
        c.app _ barConeApex = ((commutativeAlgebraForget _).app _ L).1) ∧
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
        IsStableRelativeTensor.{u}
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
          (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback δ))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement δ)))
            (qcMonoidalPullback (pathReplacement.proj δ))) P := by
  obtain ⟨B, b, H, L, hb, hH, hL, hex, h⟩ := exists_trace_identification hX
  obtain ⟨P, hP⟩ := hex
  obtain ⟨hS, c, hc, hx, -⟩ := h P hP
  exact ⟨B, b, H, L, hb, hH, hL, hS.through.1, ⟨c, hc, hx⟩, ⟨P, hP⟩, fun Q hQ =>
    have ⟨_, _, _, _, hm⟩ := h Q hQ
    hm.isStableRelativeTensor⟩

end DerivedGeometry.Prestack
