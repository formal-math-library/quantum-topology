import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.FixedPointsPullback
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.Topology.ClassifyingReduction
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The cobordism hypothesis for targets of any size

The framed, `(X, ζ)` and structure group forms of the cobordism hypothesis, for a target in an
arbitrary universe, with the small bordisms lifted to that universe and each equivalence named.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLurie

/-- **The cobordism hypothesis for targets of any size.** Let `n ≥ 1` and let `C` be a symmetric
monoidal `(∞, n)`-category in a universe `w`, to which the bordisms are lifted.

1. The functors from the framed bordisms to `C` form an `∞`-groupoid, and evaluation at the
   framed point is a weak homotopy equivalence from their space of objects onto the fully
   dualizable objects of `C`, and onto all objects if `C` has duals.
2. If `C` has duals, then for every small CW complex `X` with a rank `n` bundle `E` with inner
   product the functors from the `(X, E)`-bordisms form an `∞`-groupoid, and restriction along
   the frames is a weak homotopy equivalence onto the equivariant maps from the frames to the
   framed theories.
3. For a continuous homomorphism `χ : G → O(n)`, a principal `G`-bundle `P → X` with `P` weakly
   contractible and a `χ`-equivariant map over `X` from `P` to the frames, there are equivariant
   maps from `EG` to the singular complex of `P`, and for each of them the restriction, followed
   by the two pullbacks, is a weak homotopy equivalence onto the homotopy fixed points.

Catalogue: qt-thm-w-lurie-form-any-universe

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.46
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: C∼ with its O(n)-action is the space of framed theories (Remark 2.4.11); bordisms are those of Calaque and Scheimbauer, not completed; X, E, G and P are small and enter by lifted singular complexes on extended simplices; the action of G on P is continuous, as in any principal bundle; n ≥ 1. -/
theorem cobordism_hypothesis_any_universe (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
      (∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core ⟶
          (fullyDualizableCore C hC : SSet.{w}),
        φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C ∧ IsWeakEquivalence φ) ∧
      (HasDuals C → IsWeakEquivalence (liftedEvalPoint n C))) ∧
    (HasDuals C →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
        [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E],
        (IsEssentiallyConstant
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          IsWeakEquivalence (liftedEvalFrames n E C)) ∧
        ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
          (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
          (P : Type) [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] (pr : P → X)
          (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
          (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ),
          Nonempty ((homotopyFixedPoints
              (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
              (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) ∧
            letI := liftedCompHom C χ
            ∀ u, IsWeakEquivalence
              (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)) :=
  sorry

end CobordismLurie
