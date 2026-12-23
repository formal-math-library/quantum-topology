/-
The twisted gauge theory from rotation fixed points at categories of twisted graded spaces.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.Reduction
import Canon.Lemmas.TensorCat.TC.Proofs.OfIsTC
import Canon.TensorCat.TwistedGroupCategory

/-!
# The twisted gauge theory from rotation fixed points

The twisted group category of a 2-cocycle with values in hermitian lines is the category
`Vec_G^ω` of the inverse of the 3-cocycle of a frame. So if every `Vec_G^ω` over `ℂ` has a
rotation fixed point in every presentation of the 3-category of finite tensor categories, it is
the value at the point of an oriented field theory for every classifying pair.

* `FusionFieldTheory.twistedGaugeTheory_clauses`: the clauses about the twisted group category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord TensorCat

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- If every `Vec_G^ω` has a rotation fixed point in every presentation, the twisted group
category of every level is the value at the point of oriented field theories in every
presentation, presentations exist and so do classifying pairs of the rotation group. -/
theorem twistedGaugeTheory_clauses {G : Type} [Group G] [Finite G]
    (h : ∀ (ω : groupCohomology.mulCocycles₃ G ℂˣ)
      (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete A →
        ∀ P : TCPresentation ℂ A, HasRotationFixedPoint A (P.obj (VecG.finTensorCat ℂ ω)))
    (τ : groupCohomology.HermitianLineCocycle G) :
    (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
        IsSymmetricMonoidal A ∧ (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) ∧
          Nonempty (TCPresentation ℂ A)) ∧
      (∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
          (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
          (_ : MulAction (Matrix.rotationGroup 3) Q)
          (_ : ContinuousSMul (Matrix.rotationGroup 3) Q)
          (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 3)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E)
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 3 :
              Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ) ∧
      ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3, IsSymmetricMonoidal A →
        (∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) → ∀ P : TCPresentation ℂ A,
        ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
          [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
          [MulAction (Matrix.rotationGroup 3) Q] [ContinuousSMul (Matrix.rotationGroup 3) Q]
          (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin 3)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
          [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
          (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle 3 E).TotalSpace),
          Bundle.IsClassifyingReduction
              (Matrix.rotationGroup.inclusion 3 :
                Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ →
            ∃ Z : (symmMonoidalFun
                (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) A).Obj,
              ∀ q : Q,
                IsEquivalentObj (A.obj (1 : ℕ))
                  ((HigherBord.PBordStrGamma.evalPoint
                    ((Bundle.orthonormalFrameBundle 3 E).proj (φ q)) (φ q).snd A).app
                    (op ⦋0⦌) Z)
                  (P.obj (twistedGroupCategory τ)) := by
  refine ⟨TCPresentation.exists_presentation ℂ, exists_rotationGroup_classifyingReduction 3,
    fun A hA hc P X Q _ _ _ _ _ _ E _ _ _ _ _ _ pr φ hφ => ?_⟩
  exact exists_orientedTheory_of_exists_fixedPoint hA hc (h _ A ⟨hA, hc⟩ P) E pr φ hφ

end FusionFieldTheory
