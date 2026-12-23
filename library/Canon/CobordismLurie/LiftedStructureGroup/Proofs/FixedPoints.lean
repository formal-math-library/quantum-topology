import Canon.CobordismLurie.AnyUniverse.Proofs.FixedPoints
import Canon.CobordismLurie.FixedPointsPullback
import Canon.CobordismLurie.LiftedStructureGroup

/-!
# From functors out of a completion to homotopy fixed points

For a classifying reduction the passage from functors out of a completion of the lifted structured
bordisms to the homotopy fixed points of the structure group is a weak equivalence when
restriction along the frames is one, and does not depend up to homotopy on the chosen equivariant
map from the universal space.

## Main results

* `CobordismLurie.LiftedStructureGroup.isWeakEquivalence_liftedTheoriesToFixedPointsAlong`
* `CobordismLurie.LiftedStructureGroup.nonempty_homotopy_liftedTheoriesToFixedPointsAlong`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord CobordismGeneral

namespace CobordismLurie.LiftedStructureGroup

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
  (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
  (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
  {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
  {P : Type} [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] {pr : P → X}
  {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- **From the frames to homotopy fixed points**: for a classifying reduction the passage from
functors out of `B` to homotopy fixed points is a weak equivalence when restriction along `k`
and the frames is one. -/
theorem isWeakEquivalence_liftedTheoriesToFixedPointsAlong
    (hev : IsWeakEquivalence (liftedEvalFramesAlong n E k hk C))
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    letI := liftedFibCompHom C χ
    IsWeakEquivalence
      (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u _) := by
  let := liftedFibCompHom C χ
  obtain ⟨hpr, ⟨hne, hP⟩, hcont, hproj, heq⟩ := hφ
  simp only [liftedTheoriesToFixedPointsAlong, Category.assoc]
  exact hev.comp (isWeakEquivalence_restrictAlong_precomp_liftSSet χ ⟨φ, hcont⟩ heq hpr
    (Bundle.orthonormalFrameBundle n E).isPrincipalBundle hproj hne hP _ _ u)

/-- For a classifying reduction two choices of the equivariant map give homotopic passages to
homotopy fixed points. -/
theorem nonempty_homotopy_liftedTheoriesToFixedPointsAlong
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (u u' : (homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) :
    letI := liftedFibCompHom C χ
    Nonempty (SSet.Homotopy
      (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u _)
      (liftedTheoriesToFixedPointsAlong E k hk C χ hφ ≫ pullbackToUniversalSpace u' _)) := by
  let := liftedFibCompHom C χ
  obtain ⟨hpr, ⟨hne, hP⟩, hcont, hproj, heq⟩ := id hφ
  exact nonempty_homotopy_comp_precomp_liftSSet hne hP _ _ u u'

end CobordismLurie.LiftedStructureGroup
