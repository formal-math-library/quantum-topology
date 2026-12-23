/-
The field theory theorem of graded vector spaces from its values at closed 3-manifolds.
-/
import Canon.FusionFieldTheory.GradedVect
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Value
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC
import Canon.TensorCat.TC.ScalarValue

/-!
# Reduction to the values at closed manifolds

Presentations and classifying pairs exist, every closed oriented 3-manifold is a closed cell of the
bordisms with a structure, and its one state sum invariant of `Vec_G` is the weighted number of
principal bundles.  So for the theorem on the oriented theory of graded vector spaces it is enough
that some fixed point has, for every classifying pair, a theory whose scalar at a closed manifold is
that number.

## Main results

* `FusionFieldTheory.orientedStateSum_clauses`: the reduction.
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open scoped Manifold ContDiff

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The theorem from the values at closed manifolds.** If in every presentation some fixed
point on `Vec_G` has theories whose scalars at closed oriented 3-manifolds are
the partition functions of the gauge theory of `G`, all clauses of the theorem hold. -/
theorem orientedStateSum_clauses (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Type)
    [Group G] [Finite G]
    (H : ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidal A →
        (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) → ∀ P : TCPresentation k A,
        letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 3 A
          (Matrix.rotationGroup.inclusion 3)
        ∃ h : (homotopyFixedPoints
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
            (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
          IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
              (P.obj (gradedVect k G)) ∧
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
                    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
                      [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
                      (o : Manifold.Orientation (𝓡∂ 3) M)
                      (p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj
                        (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌),
                      HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
                        P.IsScalarValue Z p ((FiniteGauge.partitionFunction G M : ℚ) : k)) :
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
        ∃ h : (homotopyFixedPoints
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))
            (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).core) _⦋0⦌,
          IsEquivalentObj (A.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌)
                ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h))
              (P.obj (gradedVect k G)) ∧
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
                    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
                      [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
                      (o : Manifold.Orientation (𝓡∂ 3) M),
                      (∃ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj
                          (1 : ℕ)).obj (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
                          HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) ∧
                        ∃ z : k,
                          (∀ z' : k,
                              StateSum.IsManifoldInvariant k
                                  (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
                                  M o z' ↔ z' = z) ∧
                            ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3
                                3).obj (1 : ℕ)).obj
                                  (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
                              HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
                                P.IsScalarValue Z p z := by
  refine ⟨TCPresentation.exists_presentation k, exists_rotationGroup_classifyingReduction 3,
    fun A hA hc P => ?_⟩
  obtain ⟨h, hv, hZ⟩ := H A hA hc P
  refine ⟨(HasRotationFixedPoint.clauses (by norm_num) hA hc ⟨h, hv⟩).1, h, hv,
    fun {X Q} _ _ _ _ _ _ E _ _ _ _ _ _ pr φ hφ => ?_⟩
  obtain ⟨Z, hth, hval⟩ := hZ E pr φ hφ
  exact ⟨Z, hth, fun M _ _ _ _ _ _ _ o => ⟨exists_isClosedOrientedManifold hφ o, _,
    isManifoldInvariant_vecG_one_iff k G M o, fun p hp => hval M o p hp⟩⟩

end FusionFieldTheory
