/-
Graded vector spaces as homotopy fixed points of the rotation group: statement.
-/
import Canon.Bordism.Higher.FixedPointTheory
import Canon.Bordism.Higher.FramedAction
import Canon.Bordism.Higher.PointEvaluation
import Canon.Bordism.Higher.Structured
import Canon.FusionFieldTheory.GradedVect
import Canon.HigherCat.Duals
import Canon.HigherCat.Equivariant
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.MonoidalFunAction
import Canon.HigherCat.SingularAction
import Canon.HigherCat.SingularCompHom
import Canon.TensorCat.Pivotal
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.VecG.Pivotal
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The rotation group fixes the category of graded vector spaces

For a finite group `G` and a field of characteristic zero, the category `Vec_G` is the object of
a homotopy fixed point of `SO(3)` among the fully dualizable finite tensor categories, and so
the value at the point of an oriented field theory.

* `FusionFieldTheory.exists_homotopyFixedPoint_gradedVect`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open scoped Manifold ContDiff

/-- **Graded vector spaces are `SO(3)` homotopy fixed points**, the first case of Conjecture 15
of Douglas, Schommer-Pries and Snyder. Let `k` be a field of characteristic zero and `G` a finite
group. The category `Vec_G` with trivial associator is fusion and, with its standard pivotal
structure, spherical. There is a symmetric monoidal complete 3-fold Segal space with a
presentation as `TC`, the symmetric monoidal 3-category of finite tensor categories over `k`,
and there is a classifying pair of the inclusion of `SO(3)` in `O(3)`: a CW complex with a
vector bundle of rank 3 with inner product and a weakly contractible principal `SO(3)`-bundle
`Q` over it mapping equivariantly to its orthonormal frames. Let `A` be such a space, `P` its
presentation as `TC`, and let `SO(3)` act through its inclusion in `O(3)` on the space of
3-framed field theories with values in `A`. Then:

* the object of `Vec_G` is fully dualizable in `A`;
* some homotopy fixed point of `SO(3)` in that space has at the point a value equivalent to
  this object;
* for every such fixed point `h` and every classifying pair of the inclusion, with its principal
  bundle `Q`, some oriented field theory is a field theory of `h` and has a value equivalent
  to this object at the point framed by the image of any point of `Q`.

Catalogue: qt-thm-w-step-so-3-fixed-point-for-graded-vector-spaces

See more: dsps-dualizable-tensor-categories p.18

Convention: TC, claimed to exist, is given by cells: a presentation matches cells, identities, composites, products, fixing it up to equivalence, so all presentations are meant; K(TC) with O(3)-action: 3-framed theories, by values at the point; orientations: (X, ζ)-structures for SO(3). -/
theorem exists_homotopyFixedPoint_gradedVect (k : Type) [Field k] [CharZero k] (G : Type)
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
  sorry

end FusionFieldTheory
