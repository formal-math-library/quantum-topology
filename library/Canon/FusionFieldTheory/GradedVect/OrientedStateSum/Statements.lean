/-
The oriented field theory of graded vector spaces and the state sum: statement.
-/
import Canon.Bordism.Higher.ClosedManifold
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
import Canon.StateSum.ManifoldInvariant
import Canon.TensorCat.Pivotal
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.TC.ScalarValue
import Canon.TensorCat.VecG.Pivotal
import Canon.Topology.ClassifyingReduction
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.RotationGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The oriented theory of graded vector spaces is the state sum

The oriented field theory of some fixed-point structure on `Vec_G` has the invariants of
Turaev–Viro and Barrett–Westbury of `Vec_G` as its values on closed oriented 3-manifolds.

* `FusionFieldTheory.exists_homotopyFixedPoint_gradedVect_isScalar_isManifoldInvariant`: the
  statement.
-/

namespace FusionFieldTheory

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open scoped Manifold ContDiff

/-- **The oriented theory of graded vector spaces computes Turaev–Viro invariants.** Let `k` be
an algebraically closed field of characteristic zero and `G` a finite group, and give `Vec_G`,
with trivial associator, its standard spherical structure. There are a presentation of the
3-category of finite tensor categories and a classifying pair of the inclusion of `SO(3)` in
`O(3)`. For every presentation, the object of `Vec_G` is fully dualizable, and some homotopy
fixed point `h` of `SO(3)` on it has this property: for every classifying pair, some oriented
field theory of `h` takes on every closed oriented 3-manifold the scalar that is its one state
sum invariant for `Vec_G`.

Catalogue: qt-thm-w-step-oriented-theory-of-graded-vector-spaces-counts-bundles

Convention: TC is given by cells: a presentation matches cells, identities, composites and products; all presentations and classifying pairs of SO(3), both claimed to exist; dualizables with SO(3)-action: 3-framed theories, by values at the point; scalars: read up to the equivalences of P. -/
theorem exists_homotopyFixedPoint_gradedVect_isScalar_isManifoldInvariant (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] (G : Type) [Group G] [Finite G] :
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
                              StateSum.IsManifoldInvariant k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
                                  M o z' ↔ z' = z) ∧
                            ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3
                                3).obj (1 : ℕ)).obj
                                  (op fun _ : Fin 3 => SimplexCategory.mk 1)) _⦋0⦌,
                              HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
                                P.IsScalarValue Z p z :=
  sorry

end FusionFieldTheory
