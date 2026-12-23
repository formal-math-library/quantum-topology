import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.StatementsAssembly
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.EnvelopingAction
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ExteriorTransport
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.FoldModel
import Canon.DerivedGeometry.SurfaceTFT.Proofs.TensorColimits.Assembly
import Canon.Lemmas.FurtherTheory.DerivedGeometry.ProductOverPoint
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap

/-!
# Sheaves on a perfect stack as a bimodule over themselves

Sheaves on a perfect stack `X` over a commutative ring `k` are a commutative algebra among the
presentable infinity-categories that are linear over `k`, the modules over the sheaves on the point.
Its enveloping algebra consists of the sheaves on `X ×_k X`, which act on those on `X` by pullback
along the diagonal.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main results

* `DerivedGeometry.Prestack.exists_isModuleCategory_of_isProductOver`: for perfect stacks
  over a base.
* `DerivedGeometry.Prestack.exists_isModuleCategory_qc`: for perfect stacks over `k`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory FurtherNotions.BimoduleTuples
open DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Sheaves on a perfect stack `X` over `S` are an algebra among the modules over those on `S`.**
As a bimodule over itself this algebra is the sheaves on `X`, on which those on a product `P` of two
copies of `X` act by pullback along the diagonal. -/
theorem exists_isModuleCategory_of_isProductOver {S : Prestack k} (hS : IsPerfectQC S)
    {X P : PerfectOver S} {δ : X ⟶ P} {φ₁ φ₂ : P ⟶ X} (h₁ : δ ≫ φ₁ = 𝟙 X) (h₂ : δ ≫ φ₂ = 𝟙 X)
    (hprod : IsProductOver φ₁.hom φ₂.hom) :
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌)
      (_ : IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj B))
      (b : catElements (PrLTensor.algebraDiagram B) ⟶ QCTensor S)
      (H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj S) b ∧
      FurtherTheory.IsAlgebraOver B H (qcProj (stackOf X)) (b ≫ qcPullback X.obj.hom) ∧
        ∃ N, IsRegularBimodule _
            (FurtherTheory.onIntervals (FurtherTheory.isOperadMap_underlyingAssociative H)) N ∧
          IsModuleCategory (moduleDiagram _ (FurtherTheory.forgetLinear B) N.1)
            (associativeMonoidal (qcProj (stackOf P)))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (stackOf X)))
              (qcMonoidalPullback ((PerfectOver.forget S).map δ))) := by
  obtain ⟨Φ₀, Φ, hΦ₀, hΦ, -, hΦF, hpure⟩ :=
    exists_sheafOperadLift (U := PerfectOver.forget S) PerfectOver.isPerfectQC
  have hX : (PerfectOver.forget S).map ((isTerminalBasePoint hS).from X) = X.obj.hom :=
    (Category.comp_id _).symm.trans (Over.w ((isTerminalBasePoint hS).from X).hom)
  obtain ⟨hq, hM⟩ := exists_isModuleCategory_constantAlgebra hS Φ hΦ hpure
    hasTransports_prLTensor.{u} ((FurtherTheory.onIntervals_comp_fst
      (FurtherTheory.isOperadMap_underlyingAssociative _)).trans
        (FurtherTheory.cutNerve_comp_underlyingAssociative _))
    h₁ h₂ (sendsProductsToCoCartesian hS Φ hΦ hpure hΦ₀ hΦF) hprod hΦ₀ hΦF
  obtain ⟨b, hb, h, -⟩ :=
    exists_isAlgebraOver_constantAlgebra hS Φ hΦ hpure (𝟙 X) hΦ₀ hΦF
  rw [hX] at h
  exact ⟨baseAlgebra hS Φ hΦ hpure, hq, b, _, hb, h, hM⟩

/-- A perfect stack, over the point. -/
abbrev overPoint (X : Prestack k) (hX : IsPerfectQC X) : PerfectOver (point k) :=
  ⟨Over.mk (toPoint X), hX⟩

/-- A map of perfect stacks, over the point. -/
abbrev homOverPoint {X Y : Prestack k} (hX : IsPerfectQC X) (hY : IsPerfectQC Y) (f : X ⟶ Y) :
    overPoint X hX ⟶ overPoint Y hY :=
  ObjectProperty.homMk (Over.homMk f (FurtherTheory.hom_ext_point _ _))

/-- The square of a perfect stack is its product with itself. -/
theorem isProductOver_fibreProduct {X : Prestack k} (hX : IsPerfectQC X)
    (hP : IsPerfectQC (fibreProduct (toPoint X) (toPoint X))) :
    IsProductOver (homOverPoint hP hX (fibreProduct.fst _ _)).hom
      (homOverPoint hP hX (fibreProduct.snd _ _)).hom := by
  have h : fibreProduct.lift (fibreProduct.fst (toPoint X) (toPoint X))
      (fibreProduct.snd (toPoint X) (toPoint X)) (FurtherTheory.hom_ext_point _ _) =
      𝟙 (fibreProduct (toPoint X) (toPoint X)) :=
    FurtherTheory.fibreProduct_hom_ext_point
      ((fibreProduct.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((fibreProduct.lift_snd _ _ _).trans (Category.id_comp _).symm)
  have : InnerFibration (fibreProduct (toPoint X) (toPoint X)).obj.hom :=
    leftFibrations.innerFibration (fibreProduct (toPoint X) (toPoint X)).property
  exact (congrArg (fun f => IsEquivalenceOver (fibreProduct (toPoint X) (toPoint X)).obj.hom
    (fibreProduct (toPoint X) (toPoint X)).obj.hom f.hom.left) h).mpr
      (CatTransfer.isEquivalenceOver_refl _)

/-- The pullback of sheaves along the diagonal undoes that along either projection. -/
theorem qcMonoidalPullback_diagonalOverGround (X : Prestack k) :
    qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)) ≫
        qcMonoidalPullback (diagonalOverGround X) = 𝟙 _ ∧
      qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)) ≫
        qcMonoidalPullback (diagonalOverGround X) = 𝟙 _ := by
  rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, diagonalOverGround_fst,
    diagonalOverGround_snd, qcMonoidalPullback_self]
  exact ⟨rfl, rfl⟩

/-- **Sheaves on a perfect stack `X` as a bimodule over themselves** are the sheaves on `X`, on
which those on `X ×_k X` act by pullback along the diagonal. -/
theorem exists_isModuleCategory_qc {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌)
      (_ : IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj B))
      (b : catElements (PrLTensor.algebraDiagram B) ⟶ QCTensor (point k))
      (H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
      FurtherTheory.IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
        ∃ N, IsRegularBimodule _
            (FurtherTheory.onIntervals (FurtherTheory.isOperadMap_underlyingAssociative H)) N ∧
          IsModuleCategory (moduleDiagram _ (FurtherTheory.forgetLinear B) N.1)
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X))) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hk : IsDerivedStack (point k).obj ∧ IsPerfectQC (point k) :=
    ⟨point.isDerivedStack k, point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj⟩
  have hP : IsPerfectQC (fibreProduct (toPoint X) (toPoint X)) :=
    isPerfectQC_fibreProduct_of_pushforward hq
      (fun hA hB _ a b => exists_qcPushforward_detection hq hA.2 hB.2 a b) hX hk hX _ _
  exact exists_isModuleCategory_of_isProductOver hk.2
    (δ := homOverPoint hX.2 hP (diagonalOverGround X))
    (φ₁ := homOverPoint hP hX.2 (fibreProduct.fst _ _))
    (φ₂ := homOverPoint hP hX.2 (fibreProduct.snd _ _))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (diagonalOverGround_fst X)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (diagonalOverGround_snd X)))
    (isProductOver_fibreProduct hX.2 hP)

end DerivedGeometry.Prestack

end
