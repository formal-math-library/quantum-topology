/-
The fixed point theorem for graded vector spaces from rotation fixed points.
-/
import Canon.FusionFieldTheory.GradedVect
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.Lemmas.FusionFieldTheory.Separable.GradedVect
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC

/-!
# The fixed point theorem from rotation fixed points

If `Vec_G` has a rotation fixed point in every presentation of the 3-category of finite tensor
categories, every clause of the fixed point theorem for graded vector spaces holds: it is fusion
and spherical, presentations and classifying pairs exist, and in every presentation it is fully
dualizable and the value at the point of oriented field theories of all its fixed points.

* `FusionFieldTheory.gradedVect_clauses`: the reduction.
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open scoped Manifold ContDiff

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The fixed point theorem for `Vec_G` from rotation fixed points.** If `Vec_G` has a rotation
fixed point in every presentation, all clauses about it hold. -/
theorem gradedVect_clauses (k : Type) [Field k] [CharZero k] (G : Type) [Group G] [Finite G]
    (h : ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidalComplete A →
      ∀ P : TCPresentation k A, HasRotationFixedPoint A (P.obj (gradedVect k G))) :
    (IsFusion k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) ∧
      IsSpherical (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) ∧
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
          Nonempty (TCPresentation k A)) ∧
      (∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
          (_ : MulAction (Matrix.rotationGroup 3) Q)
          (_ : ContinuousSMul (Matrix.rotationGroup 3) Q)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
          (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 3)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E)
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 3 :
              Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidal A →
        (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) → ∀ P : TCPresentation k A,
        letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
          (Matrix.rotationGroup.inclusion 3)
        IsFullyDualizable A (P.obj (gradedVect k G)) ∧
        (∃ h : (homotopyFixedPoints
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
            IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
              (P.obj (gradedVect k G))) ∧
          ∀ h : (homotopyFixedPoints
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
              (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
            IsEquivalentObj (A.obj (1 : ℕ))
                ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                  ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
                (P.obj (gradedVect k G)) →
              ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
                [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
                [MulAction (Matrix.rotationGroup 3) Q]
                [ContinuousSMul (Matrix.rotationGroup 3) Q]
                (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
                [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
                [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
                [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
                [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
                (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace)
                (hφ : Bundle.IsClassifyingReduction
                  (Matrix.rotationGroup.inclusion 3 :
                    Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ),
                  ∃ Z : (symmMonoidalFun
                      (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
                    HigherBord.PBordStrGamma.IsTheoryOfFixedPoint
                        (Matrix.rotationGroup.inclusion 3) E hφ Z h ∧
                      ∀ q : Q,
                        IsEquivalentObj (A.obj (1 : ℕ))
                          ((HigherBord.PBordStrGamma.evalPoint
                            ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                            (op ⦋0⦌) Z)
                          (P.obj (gradedVect k G)) := by
  refine ⟨isFusion_and_isSpherical_vecG k _, TCPresentation.exists_presentation k,
    exists_rotationGroup_classifyingReduction 3, fun A hA hc P => ?_⟩
  exact HasRotationFixedPoint.clauses (by norm_num) hA hc (h A ⟨hA, hc⟩ P)

end FusionFieldTheory
