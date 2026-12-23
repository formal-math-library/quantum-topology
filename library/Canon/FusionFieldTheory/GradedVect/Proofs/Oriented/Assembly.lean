/-
Oriented field theories from homotopy fixed points of the rotation group.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.ClassifyingPair
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.TheoryOfFixedPoint
import Canon.Topology.RotationGroup

/-!
# Oriented field theories from homotopy fixed points of the rotation group

The case of the inclusion of `SO(n)` in `O(n)`: a classifying pair exists, and a homotopy fixed
point whose value at the point is equivalent to an object gives, for every classifying pair, an
oriented field theory with that value, and in positive dimension makes the object fully
dualizable.

## Main results

* `FusionFieldTheory.exists_rotationGroup_classifyingReduction`
* `FusionFieldTheory.exists_orientedTheory_of_fixedPoint`
* `FusionFieldTheory.exists_orientedTheory_of_exists_fixedPoint`
* `FusionFieldTheory.isFullyDualizable_of_fixedPoint`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace FusionFieldTheory

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The inclusion of the rotation group in the orthogonal group has a classifying pair, with a
continuous action on the total space. -/
theorem exists_rotationGroup_classifyingReduction (n : ℕ) :
    ∃ (X Q : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (_ : TopologicalSpace Q)
      (_ : MulAction (Matrix.rotationGroup n) Q)
      (_ : ContinuousSMul (Matrix.rotationGroup n) Q)
      (E : X → Type) (_ : ∀ x, NormedAddCommGroup (E x))
      (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E)
      (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace),
      Bundle.IsClassifyingReduction
        (Matrix.rotationGroup.inclusion n :
          Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ := by
  obtain ⟨X, Q, i₁, i₂, i₃, i₄, i₅, E, e₁, e₂, e₃, e₄, e₅, e₆, pr, φ, h⟩ :=
    CobordismGeneral.StructureGroup.exists_isClassifyingReduction
      (Matrix.rotationGroup.inclusion n)
  exact ⟨X, Q, i₁, i₂, i₃, i₄, i₅, h.1.continuousSMul, E, e₁, e₂, e₃, e₄, e₅, e₆, pr, φ, h⟩

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- **The oriented field theory of a homotopy fixed point of the rotation group**: for every
classifying pair, a field theory of the fixed point with the same value at the point. -/
theorem exists_orientedTheory_of_fixedPoint (hA : IsSymmetricMonoidal A)
    (hc : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) (x : (A.obj (1 : ℕ)).Obj) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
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
                x := by
  intro h hx X Q _ _ _ _ _ _ E _ _ _ _ _ _ pr φ hφ
  exact exists_isTheoryOfFixedPoint_isEquivalentObj E (Matrix.rotationGroup.inclusion n)
    ⟨hA, hc⟩ hφ h x hx

/-- The oriented field theory alone, from some homotopy fixed point with the value. -/
theorem exists_orientedTheory_of_exists_fixedPoint (hA : IsSymmetricMonoidal A)
    (hc : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) {x : (A.obj (1 : ℕ)).Obj}
    (hx :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      ∃ h : (homotopyFixedPoints
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
          (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌,
        IsEquivalentObj (A.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
            ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x)
    {X Q : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup n) Q] [ContinuousSMul (Matrix.rotationGroup n) Q]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : Q → X) (φ : Q → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction
      (Matrix.rotationGroup.inclusion n :
        Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    ∃ Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj,
      ∀ q : Q, IsEquivalentObj (A.obj (1 : ℕ))
        ((PBordStrGamma.evalPoint
          ((Bundle.orthonormalFrameBundle n E).proj (φ q)) (φ q).snd A).app (op ⦋0⦌) Z) x := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
  obtain ⟨h, hh⟩ := hx
  obtain ⟨Z, -, hZ⟩ := exists_orientedTheory_of_fixedPoint hA hc x h hh E pr φ hφ
  exact ⟨Z, hZ⟩

/-- In positive dimension the value at the point of a homotopy fixed point is fully
dualizable. -/
theorem isFullyDualizable_of_fixedPoint (hn : 1 ≤ n) (hA : IsSymmetricMonoidal A)
    (hc : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) {x : (A.obj (1 : ℕ)).Obj}
    (hx :
      letI := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
      ∃ h : (homotopyFixedPoints
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
          (symmMonoidalFun (PBordFrGamma n n) A).core) _⦋0⦌,
        IsEquivalentObj (A.obj (1 : ℕ))
          ((PBordFrGamma.evalPoint n A).app (op ⦋0⦌)
            ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h)) x) :
    IsFullyDualizable A x := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n A (Matrix.rotationGroup.inclusion n)
  obtain ⟨h, hh⟩ := hx
  exact isFullyDualizable_of_isEquivalentObj_evalPoint hn ⟨hA, hc⟩ _ hh

end FusionFieldTheory
