import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.LoopStatements
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.RelativeTensorAssembly
import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.PointPerfect
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits

/-!
# The theorems on integral transforms from pushforward and base change

Over a commutative ring, suppose that on fibre products of perfect stacks pushforward preserves
small colimits and exterior products detect zero sheaves, and that the strict squares of these
fibre products satisfy base change.  Then the
theorem on relative tensor products holds for all perfect stacks, fibre products of perfect stacks
are perfect, and the trace of sheaves on a perfect stack is sheaves on its loop stack (Ben-Zvi,
Francis and Nadler, Theorem 4.7 and Corollary 5.2).

## Main results

* `DerivedGeometry.Prestack.qc_fibreProduct_relativeTensor_of_pushforward`
* `DerivedGeometry.Prestack.isPerfectQC_fibreProduct_of_pushforward`
* `DerivedGeometry.Prestack.qc_trace_eq_loops_of_pushforward`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open CartesianMonoidalCategory (fst)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hpd : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y),
    ∃ G : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (pathReplacement.proj g) f))) G) ∧
      SSet.PreservesSmallColimits.{u} G.hom ∧
      ∀ {ι κ : Type u}
        (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
        (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X))),
        (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) →
        (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
        (∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W) →
        (∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W) →
        ∀ W, (∀ i j, Subsingleton
          ((colourMap (C := qcMonoidal hq (pathReplacement g))
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
            (colourMap (C := qcMonoidal hq X)
              (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
              (isSymmetricMonoidalFunctor_qcPullback hq
                (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ W)) →
            Limits.IsZero W)

include hpd

/-- **A fibre product of perfect stacks is perfect.** -/
theorem isPerfectQC_fibreProduct_of_pushforward {X Y Z : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hZ : IsDerivedStack Z.obj ∧ IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y) :
    IsPerfectQC (fibreProduct f g) := by
  obtain ⟨G, ⟨adj⟩, hG, hdet⟩ := hpd hX hY hZ f g
  exact isPerfectQC_fibreProduct_of_detection hq (preservesColimitsInEachVariable_qc hq
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) f g
    hX.2 hZ.2 hY.2.1 adj hG hdet

variable (hbc : ∀ {X Y Z : Prestack k}, IsDerivedStack X.obj ∧ IsPerfectQC X →
    IsDerivedStack Y.obj ∧ IsPerfectQC Y → IsDerivedStack Z.obj ∧ IsPerfectQC Z →
    ∀ (f : X ⟶ Y) (g : Z ⟶ Y)
      {Gp : underlyingQCat (qcMonoidal hq (pathReplacement g)) ⟶
        underlyingQCat (qcMonoidal hq Y)}
      (adjp : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g))) Gp)
      {Gb : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq X)}
      (adjb : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))) Gb),
      IsExchangeEquivalence adjp adjb
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f))
        (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g)))
        (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f) ≫
          underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).hom))

include hbc

/-- **Sheaves on a fibre product of perfect stacks are the relative tensor product.** -/
theorem qc_fibreProduct_relativeTensor_of_pushforward {X Y Z : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hZ : IsDerivedStack Z.obj ∧ IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcProj Y)) P) ∧
      ∀ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
            (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
            (qcMonoidalPullback (pathReplacement.proj g))
            (qcMonoidalPullback (fibreProduct.fst f g))
            (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
            (associativeMonoidal (qcProj Y)) P →
          IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
              (qcMonoidalPullback (pathReplacement.proj g))) P := by
  obtain ⟨G, ⟨adj⟩, hG, hdet⟩ := hpd hX hY hZ f g
  exact qc_fibreProduct_relativeTensor_of hq
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj f g
    hX.2 hY.2 hZ.2 adj hG hdet (hbc hX hY hZ f g)

/-- **The trace of sheaves on a perfect stack is sheaves on its loop stack.** -/
theorem qc_trace_eq_loops_of_pushforward {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) :
    InfinityCat.IsEnvelopingAlgebra.{u} (associativeMonoidal (qcProj (point k)))
        (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
        (qcMonoidalPullback (toPoint X))
        (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X)))
        (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X)))
        (qcMonoidalPullback (diagonalOverGround X)) ∧
      InfinityCat.IsEquivalence
        (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) ∧
      ∃ (P : functorBar (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X)) (qcMonoidalPullback (diagonalOverGround X))
                ⟶
          (deltaUnderlying 1 (associativeMonoidal (qcProj (loopStack X))) : SSet.{u + 1}))
        (J : functorBar (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (qcMonoidalPullback (diagonalOverGround X))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
          functorBar (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X)) (qcMonoidalPullback (diagonalOverGround X)))
        (S : leftModuleOfFunctor
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X))) ⟶
          leftModuleOfFunctor (associativeMonoidal (qcProj X))
            (qcMonoidalPullback (diagonalOverGround X))),
        IsStableRelativeTensor.{u}
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X))))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X)))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X))
              (qcMonoidalPullback (diagonalOverGround X))) P ∧
          IsInducedModuleMap _ _ _ _
            (qcMonoidalPullback (pathReplacement.incl (diagonalOverGround X))) S ∧
          J ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ∧
          J ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ ≫ S ∧
          InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
            (associativeMonoidal (qcProj (pathReplacement (diagonalOverGround X))))
            (associativeMonoidal (qcProj (loopStack X)))
            (qcMonoidalPullback (diagonalOverGround X))
            (qcMonoidalPullback (pathReplacement.proj (diagonalOverGround X)))
            (qcMonoidalPullback (fibreProduct.fst (diagonalOverGround X) (diagonalOverGround X)))
            (qcMonoidalPullback
              (fibreProduct.toPathReplacement (diagonalOverGround X) (diagonalOverGround X)))
            (associativeMonoidal (qcProj (fibreProduct (toPoint X) (toPoint X)))) (J ≫ P) :=
  qc_trace_eq_loops_of_perfect_square
    (fun hA hB hC f g => (qc_fibreProduct_relativeTensor_of_pushforward hq hpd hbc
      hA hB hC f g).2)
    (point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj)
    (fun hA => isPerfectQC_fibreProduct_of_pushforward hq hpd hA
      ⟨point.isDerivedStack k, point.isPerfectQC k
        isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj⟩ hA _ _)
    hX

end DerivedGeometry.Prestack
