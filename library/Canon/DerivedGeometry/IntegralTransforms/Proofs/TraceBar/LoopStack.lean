import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.PerfectStack
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.ReplacedModule
import Canon.DerivedGeometry.IntegralTransforms.Proofs.TraceBar.TraceFunctor
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.PathFibreProduct.Proofs.StrictPullback
import Canon.FurtherNotions.SelfPairing

/-!
# Loops and the diagonal over the square of a stack

The loop stack of a perfect stack `X` is the product over `X ×_k X` of two copies of `X`, the second
one in the form of the path replacement of the diagonal.  So the exterior product along its two
projections exhibits the sheaves on it as the trace of the sheaves on `X`, whose enveloping algebra
consists of the sheaves on `X ×_k X`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 5.

## Main results

* `FurtherNotions.TraceBar.isProductOver_toPathReplacement`
* `FurtherNotions.TraceBar.isEquivalenceOver_incl`
* `FurtherNotions.TraceBar.exists_isSelfPairing_loopStack`
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat FurtherTheory
open SSet.modelCategoryQuillen DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FurtherNotions.TraceBar

variable {k : Type u} [CommRing k]

section Squares

variable {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- A fibre product is the product over `V` of the first stack and the path replacement of the
second map. -/
theorem isProductOver_toPathReplacement :
    IsProductOver (Q := Over.mk (fibreProduct.fst f g ≫ f)) (P := Over.mk f)
      (P' := Over.mk (pathReplacement.proj g)) (Over.homMk (fibreProduct.fst f g) rfl)
      (Over.homMk (fibreProduct.toPathReplacement f g) (fibreProduct.toPathReplacement_proj f g)) :=
  have := animatedAlgebras.quasicategory k
  pathFibreProduct.isEquivalenceOver_lift_of_leftFibrations_right
    (congrArg (fun φ => φ.hom) (fibreProduct.toPathReplacement_proj f g).symm)
    (isPullback_points_toPathReplacement f g).flip (pathReplacement.leftFibrations_points g)
    (fibreProduct f g).property X.property (pathReplacement g).property V.property

/-- The constant paths are an equivalence of a stack with the path replacement of a map. -/
theorem isEquivalenceOver_incl :
    IsEquivalenceOver U.obj.hom (pathReplacement g).obj.hom (pathReplacement.incl g).hom.left :=
  have := animatedAlgebras.quasicategory k
  pathFibreProduct.isEquivalenceOver_lift_of_leftFibrations_left
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (IsPullback.id_horiz g.hom.left).flip (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
    U.property V.property U.property V.property

end Squares

/-- **The sheaves on the loop stack are the trace of the sheaves on a perfect stack**, by the
exterior product along its projections to `X` and to the path replacement of the diagonal.  The
sheaves on the square, acting through the diagonal, are the enveloping algebra.  The two members
over `[0]` of the bar construction of the trace are the sheaves on `X` and on the path
replacement. -/
theorem exists_isSelfPairing_loopStack {X : Prestack k} (hX : IsPerfectQC X) :
    let δ := diagonalOverGround X
    let q := associativeMonoidal (qcProj X)
    let q' := associativeMonoidal (qcProj (pathReplacement δ))
    let p := associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))
    let r := rightModuleOfFunctor.toAlgebra q (qcMonoidalPullback δ)
    let l := leftModuleOfFunctor.toAlgebra q' (qcMonoidalPullback (pathReplacement.proj δ))
    ∃ (B : (commutativeAlgebras PrLTensor.proj.{u, u + 1}) _⦋0⦌)
      (b : catElements (PrLTensor.algebraDiagram B) ⟶ QCTensor (point k))
      (H L : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj B)) _⦋0⦌),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram B) (qcProj (point k)) b ∧
      IsAlgebraOver B H (qcProj X) (b ≫ qcPullback (toPoint X)) ∧
      IsAlgebraOver B L (qcProj (loopStack X)) (b ≫ qcPullback (toPoint (loopStack X))) ∧
      ∀ P, IsExteriorProduct q q' (associativeMonoidal (qcProj (loopStack X)))
          (qcMonoidalPullback δ) (qcMonoidalPullback (pathReplacement.proj δ))
          (qcMonoidalPullback (fibreProduct.fst δ δ))
          (qcMonoidalPullback (fibreProduct.toPathReplacement δ δ)) p P →
        IsStableRelativeTensor.{u} p r l P →
        IsSelfPairing (commutativeModulesOver.proj PrLTensor.proj B)
          ((commutativeModulesOver PrLTensor.proj B).ι ≫ commutativeModules.forget PrLTensor.proj)
            (underlyingAssociative _ H) ((commutativeAlgebraForget _).app _ L).1 p r l P ∧
          ∃ c, IsHochschildTrace (commutativeModulesOver.proj PrLTensor.proj B)
              (underlyingAssociative _ H) c ∧
            c.app _ barConeApex = ((commutativeAlgebraForget _).app _ L).1 ∧
            FieldTheoryResults.SurfaceTFT.IsBarModel (c ≫ forgetLinear B) p r l P := by
  intro δ q q' p r l
  have hk : IsPerfectQC (point k) := point.isPerfectQC k
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
  have hP : IsPerfectQC (fibreProduct (toPoint X) (toPoint X)) :=
    isPerfectQC_fibreProduct hX hk hX _ _
  let δ' := homOverPoint hX hP δ
  let B : PerfectOver (fibreProduct (toPoint X) (toPoint X)) :=
    ⟨Over.mk (pathReplacement.proj δ), isPerfectQC_pathReplacement_of_perfect hX hP δ⟩
  let R : PerfectOver (fibreProduct (toPoint X) (toPoint X)) :=
    ⟨Over.mk (fibreProduct.fst δ δ ≫ δ), isPerfectQC_fibreProduct hX hP hX δ δ⟩
  let φA : R ⟶ overDiagonal δ' := ObjectProperty.homMk (Over.homMk (fibreProduct.fst δ δ) rfl)
  let φB : R ⟶ B := ObjectProperty.homMk
    (Over.homMk (fibreProduct.toPathReplacement δ δ) (fibreProduct.toPathReplacement_proj δ δ))
  let c : overDiagonal δ' ⟶ R := ObjectProperty.homMk (Over.homMk
    (fibreProduct.lift (𝟙 X) (𝟙 X) rfl)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ δ) (fibreProduct.lift_fst _ _ _)).trans
      (Category.id_comp δ))))
  have hA : c ≫ φA = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (fibreProduct.lift_fst (𝟙 X) (𝟙 X) rfl))
  have hB : (c ≫ φB).hom.left = pathReplacement.incl δ :=
    (fibreProduct.lift_comp_toPathReplacement (𝟙 X) (𝟙 X) rfl).trans (Category.id_comp _)
  obtain ⟨D, d, H, L, hd, hH, hL, ⟨hD, N, hN, hM⟩, h⟩ := exists_traceCone (δ := δ')
    (φ₁ := homOverPoint hP hX (fibreProduct.fst _ _))
    (φ₂ := homOverPoint hP hX (fibreProduct.snd _ _))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (diagonalOverGround_fst X)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (diagonalOverGround_snd X)))
    (isProductOver_fibreProduct hX hP) (φA := φA) (φB := φB)
    (isProductOver_toPathReplacement δ δ) c
    (hA ▸ MorphismProperty.id_mem (equivalencesOverBase _) _)
    ((congrArg (fun f : X ⟶ pathReplacement δ => IsEquivalenceOver X.obj.hom
      (pathReplacement δ).obj.hom f.hom.left) hB).mpr (isEquivalenceOver_incl δ)) hk
  have hf := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : InnerFibration (simplicialModuleFamilyProj k) := hf.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have hq (Y : Prestack k) : IsDeltaMonoidal 1 (associativeMonoidal (qcProj Y)) :=
    have := isSymmetricMonoidal_qcProj hf Y
    isDeltaMonoidal_associativeMonoidal (qcProj Y)
  have hM' := hM.of_isEquivalence_fibreMap (hq _) (hq (pathReplacement δ)) (hq X)
    (isMonoidalFunctor_qcMonoidalPullback hf (pathReplacement.proj δ))
    (isMonoidalFunctor_qcMonoidalPullback hf (pathReplacement.incl δ))
    ((qcMonoidalPullback_comp _ _).symm.trans
      (congrArg qcMonoidalPullback (pathReplacement.incl_proj δ)))
    (isEquivalence_fibreMap_qcMonoidalPullback hf _ (isEquivalence_qcMonoidalPullback_incl δ))
  exact ⟨D, d, H, L, hd, hH, (congrArg (fun f : loopStack X ⟶ point k => IsAlgebraOver D L
    (qcProj (loopStack X)) (d ≫ qcPullback f)) (FurtherTheory.hom_ext_point _ _)).mp hL,
    fun P hP hT => have ⟨c, hc, hx, hm⟩ := h P hP hT
      ⟨⟨⟨⟨hD, isOperadMap_forgetLinear D, isOperadMap_underlyingAssociative H, N, hN, hM'⟩,
        c, hc, hx, isConeFunctor_of_isBarModel hm⟩, .inr ⟨D, rfl⟩⟩, c, hc, hx, hm⟩⟩

end FurtherNotions.TraceBar

end
