/-
Graded vector spaces as homotopy fixed points of the rotation group: proof.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.GradedVectReduction
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget
import Canon.FusionFieldTheory.GradedVect.Statements

/-!
# The rotation group fixes the category of graded vector spaces: proof

* `FusionFieldTheory.exists_homotopyFixedPoint_gradedVect_proved`: the proof.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat TensorCat

-- Elaborate the type of the proof to the term of the statement.
attribute [local instance 2000] RCLike.instContinuousStar

/-- In every presentation of the 3-category of finite tensor categories over a field of
characteristic zero, the category of graded vector spaces of a finite group carries a homotopy
fixed point of the rotation group, and so is the value at the point of oriented field theories.

Route: Douglas, Schommer-Pries and Snyder state this as a conjecture and give no proof; they
propose to get the theories from a fixed point by the cobordism hypothesis
(`HigherBord.cobordism_hypothesis_framed_proved`). This step is
`FusionFieldTheory.exists_orientedTheory_of_fixedPoint`, used by
`FusionFieldTheory.gradedVect_clauses`. Departures: the fixed point is built without using the
spherical structure: the category lies in a part of the target with duals
(`FusionFieldTheory.exists_separableTarget`), where a cap selected in a theory of curves gives a
rotation fixed point (`FusionFieldTheory.hasRotationFixedPoint_of_part`); the target is any
presentation, and one exists by `TensorCat.TCPresentation.exists_presentation`. -/
theorem exists_homotopyFixedPoint_gradedVect_proved (k : Type) [Field k] [CharZero k] (G : Type)
    [Group G] [Finite G] :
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
                          (P.obj (gradedVect k G)) :=
  gradedVect_clauses k G fun A hA P => by
    obtain ⟨D, ι, d, hC, hι, harr, hD, hd, hdx, hreg, helb⟩ := exists_separableTarget P hA G
    exact hasRotationFixedPoint_of_part A hA P 1 ι d hC
      (Dualizable.generatedEdges_subset (Dualizable.isClosedEdges_separableEdges P)
        (Dualizable.adjointEdges_subset P)) hι harr hD hd hdx hreg helb

end FusionFieldTheory
