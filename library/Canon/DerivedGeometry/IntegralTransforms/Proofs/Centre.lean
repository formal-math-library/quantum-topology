import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.LinearFunctorsPushforward
import Canon.DerivedGeometry.IntegralTransforms.Statements
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.PerfectStack

/-!
# Proof that the centre of sheaves on a perfect stack is sheaves on its loop space

For a perfect stack over any commutative ring the centre of the category of its sheaves is the
category of sheaves on the loop stack.

See more: D. Ben-Zvi, J. Francis, D. Nadler, J. Amer. Math. Soc. 23 (2010), 909–966.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The centre of sheaves on a perfect stack is sheaves on its loop space**, proved.

Route: Corollary 5.2.  By Theorem 4.7 over the point
(`FieldTheoryResults.SurfaceTFT.exists_isExteriorProduct_isStableRelativeTensor`) sheaves on `X × X`, acting
on those on `X` through the diagonal, are the enveloping algebra acting on the regular bimodule
(`Prestack.exists_isModuleCategory_qc`).  So the centre consists of the linear functors of Corollary
4.10 (`Prestack.qc_fibreProduct_linearFunctors_of_pushforward`) at the diagonal, restricted to
constant paths (`Prestack.qc_centre_eq_loops_of_pushforward`).
Departure: that corollary gives the sheaves on the loop space at once, without the trace through
which the source passes. -/
theorem qc_centre_eq_loops_proved {X : Prestack k} (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    let δ := diagonalOverGround X
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌) (b : _) (H : _) (Φ : _) (S : _),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
        FurtherTheory.IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
        IntegralKernel.IsKernelTransform δ δ Φ ∧
        IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl δ)) S ∧
        FurtherTheory.IsHochschildCentre (commutativeModulesOver.proj PrLTensor.proj B)
          ((commutativeModulesOver PrLTensor.proj B).ι ≫ commutativeModules.forget PrLTensor.proj)
          (underlyingAssociative _ H)
          (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback δ))
          (Φ ≫ Subcomplex.ι _ ≫ (ihom _).map S) :=
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let ⟨B, hB, b, H, hb, hH, h⟩ := exists_isModuleCategory_qc hX
  let ⟨e, Φ, S, he, hΦ, hS, h'⟩ := (qc_centre_eq_loops_of_pushforward hq
    (fun hA hB _ a b => exists_qcPushforward_detection hq hA.2 hB.2 a b)
    (fun _ hB hC a b => isExchangeEquivalence_qc_fst hq hB.2 hC.2 a b) hX).2.2
  ⟨B, b, H, Φ, S, hb, hH, hΦ, hS, ⟨⟨hB, FurtherTheory.isOperadMap_forgetLinear B,
    FurtherTheory.isOperadMap_underlyingAssociative H, h⟩, e, he, h'⟩, .inr ⟨B, rfl⟩⟩

end DerivedGeometry.Prestack
