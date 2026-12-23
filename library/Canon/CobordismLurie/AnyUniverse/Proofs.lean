import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.CobordismLurie.AnyUniverse.Statements

/-!
# The cobordism hypothesis for targets of any size: proof

The bordisms are small, so each lifting problem for the maps of the theorem lies in a small
subdiagram of the target.  That lies in one which inherits completeness, duals and full
dualizability and is the lift of a small target, where the theorem is known.

## Main results

* `CobordismLurie.cobordism_hypothesis_any_universe_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

noncomputable section

namespace CobordismLurie

open AnyUniverse

-- The instances that the statement elaborates to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for targets of any size.**

Route: Lurie's Theorem 2.4.6, with Remark 2.4.8, is `HigherBord.cobordism_hypothesis_framed_proved`
for small targets, and 2.4.18, which he proves from 2.4.6, is
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`.  For 2.4.26 he cites 2.4.18
(`AnyUniverse.isWeakEquivalence_liftedEvalFrames`) and an evident equivalence of equivariant maps
with homotopy fixed points (`isWeakEquivalence_restrictAlong_precomp_liftSSet`); together these
are `isWeakEquivalence_liftedTheoriesToFixedPoints`.
Departures: he says nothing of the size of the target; a target of any universe is reduced to
small ones by `AnyUniverse.exists_small_piece`, an elementary small subdiagram closed under
countable patterns, through `AnyUniverse.isWeakEquivalence_of_subDiagrams`, and full dualizability
by `AnyUniverse.exists_fullyDualizable_piece`.  He names no map from a model of `EG` to `P`; one
exists by `nonempty_homotopyFixedPoints_liftSSet`. -/
theorem cobordism_hypothesis_any_universe_proved (n : ℕ) (hn : 1 ≤ n)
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
              (liftedTheoriesToFixedPoints E C χ hφ ≫ pullbackToUniversalSpace u _)) := by
  refine ⟨⟨isEssentiallyConstant_liftedFramedTheories hn hC,
    exists_equivalence_liftedEvalPoint hn hC, isWeakEquivalence_liftedEvalPoint hC⟩,
    fun hd X _ _ _ E _ _ _ _ _ _ => ?_⟩
  have hev := isWeakEquivalence_liftedEvalFrames E hC hd
  refine ⟨⟨isEssentiallyConstant_liftedStructuredTheories E hC hd, hev⟩,
    fun G _ _ _ χ P _ _ _ pr φ hφ => ⟨?_, fun u => ?_⟩⟩
  · exact nonempty_homotopyFixedPoints_liftSSet hφ.2.1.1 hφ.2.1.2
  · exact isWeakEquivalence_liftedTheoriesToFixedPoints E C hev χ hφ u

end CobordismLurie
