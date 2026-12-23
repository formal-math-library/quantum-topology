/-
What a homotopy fixed point of the rotation group with a given value gives, and how to get one.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.FramedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.Assembly
import Canon.TensorCat.TC.Presentation

/-!
# Objects with a homotopy fixed point of the rotation group

An object of a symmetric monoidal complete `n`-fold Segal space has a rotation fixed point when
some homotopy fixed point of `SO(n)` on the framed field theories has a value equivalent to it.
It gives full dualizability and the oriented field theories of all classifying pairs.

## Main results

* `FusionFieldTheory.HasRotationFixedPoint.clauses`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Some homotopy fixed point of the rotation group on the framed field theories has at the
point a value equivalent to `x`. -/
def HasRotationFixedPoint (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
  ∃ h : (homotopyFixedPoints
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
      (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌,
    IsEquivalentObj (A.obj (1 : ℕ))
      ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x

/-- **What a rotation fixed point gives**: full dualizability, the fixed point, and for every
such fixed point and every classifying pair an oriented field theory with that value. -/
theorem HasRotationFixedPoint.clauses (hn : 1 ≤ n) (hA : IsSymmetricMonoidal A)
    (hc : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) {x : (A.obj (1 : ℕ)).Obj}
    (hx : HasRotationFixedPoint A x) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
    IsFullyDualizable A x ∧
      (∃ h : (homotopyFixedPoints
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
          (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌,
        IsEquivalentObj (A.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
            ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x) ∧
      ∀ h : (homotopyFixedPoints
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
          (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌,
        IsEquivalentObj (A.obj (1 : ℕ))
            ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
              ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x →
          ∀ {X Q : Type} [TopologicalSpace X] [T2Space X]
            [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
            [MulAction (Matrix.rotationGroup n) Q] [ContinuousSMul (Matrix.rotationGroup n) Q]
            (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
            [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
            [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
            [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
            [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
            (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace)
            (hφ : Bundle.IsClassifyingReduction
              (Matrix.rotationGroup.inclusion n :
                Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ),
            ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj,
              PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion n) E hφ Z h ∧
                ∀ q : Q, IsEquivalentObj (A.obj (1 : ℕ))
                  ((PBordStrGamma.evalPoint
                    ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd A).app (op ⦋0⦌) Z)
                  x :=
  ⟨isFullyDualizable_of_fixedPoint hn hA hc hx, hx,
    exists_orientedTheory_of_fixedPoint hA hc x⟩

end FusionFieldTheory
