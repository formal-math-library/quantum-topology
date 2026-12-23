import Canon.CobordismLurie.LiftedStructureGroup.Statements
import Canon.CobordismLurie.LiftedStructureGroup.Proofs.FixedPoints
import Canon.CobordismLurie.LiftedTangential.Proofs.Bordisms
import Canon.CobordismLurie.LiftedTangential.Proofs.EvalFrames
import Canon.CobordismLurie.LiftedTangential.Proofs.Theories
import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.Recursive

/-!
# Structure groups in any universe: proof

The cobordism hypothesis for a structure group, with completed bordisms, duals by recursion and a
target of any size, from the tangential form.

## Main results

* `CobordismLurie.structureGroup_cobordism_hypothesis_any_universe_proved`
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLurie

-- The instances that the statement elaborates to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis for a structure group, at any size.**

Route: Lurie's Theorem 2.4.18 (the tangential form, which he cites for this one) is
`LiftedTangential.isWeakEquivalence_liftedEvalFramesAlong` with
`LiftedTangential.isWeakEquivalence_liftedEvalFibPoint`, and his evident equivalence
of equivariant maps out of the frames with homotopy fixed points is
`isWeakEquivalence_restrictAlong_precomp_liftSSet`; their composite is
`LiftedStructureGroup.isWeakEquivalence_liftedTheoriesToFixedPointsAlong`.
Departures: maps from the standard model of `EG` to `P` exist by
`nonempty_homotopyFixedPoints_liftSSet` and give homotopic composites by
`LiftedStructureGroup.nonempty_homotopy_liftedTheoriesToFixedPointsAlong`; completions exist by
`LiftedTangential.exists_completion_pBordStrFibGamma` and are compared with the bordisms by
`Completion.isWeakEquivalence_funPrecomp_app`; fibrewise bounded bordisms are compared with
uniformly bounded ones by `isWeakEquivalence_toFib_proved`; targets of any size are reduced to
small ones by `AnyUniverse.exists_small_piece`; duals by recursion are those of the bar
construction by `hasDuals_iff_hasDualsRec`. -/
theorem structureGroup_cobordism_hypothesis_any_universe_proved (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDualsRec C hC)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)
    {X P : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (pr : P → X) (φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace)
    (hφ : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) :
    letI := liftedFibCompHom C χ
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B),
        IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B) ∧
      (SSet.KanComplex (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core ∧
        IsWeakEquivalence (liftedEvalFibPoint n C)) ∧
      Nonempty ((homotopyFixedPoints (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))) _⦋0⦌) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
        (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
        (hk : IsCompletionOfGamma k), IsSymmetricMonoidalComplete B →
          IsCompleteNFoldSegal (symmMonoidalFun B C) ∧
            IsEssentiallyConstant (symmMonoidalFun B C) ∧
            (∀ u, IsWeakEquivalence (liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ ≫
              pullbackToUniversalSpace u _)) ∧
            ∀ u u', Nonempty (SSet.Homotopy
              (liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ ≫
                pullbackToUniversalSpace u _)
              (liftedTheoriesToFixedPointsAlong E k (Or.inl hk) C χ hφ ≫
                pullbackToUniversalSpace u' _)) := by
  have hd' : HasDuals C := (hasDuals_iff_hasDualsRec hn hC).2 hd
  refine ⟨LiftedTangential.exists_completion_pBordStrFibGamma E,
    ⟨LiftedTangential.kanComplex_core_symmMonoidalFun _ hC,
      LiftedTangential.isWeakEquivalence_liftedEvalFibPoint hC hd'⟩,
    nonempty_homotopyFixedPoints_liftSSet hφ.2.1.1 hφ.2.1.2, fun B k hk _ => ?_⟩
  obtain ⟨hB, hB'⟩ := Completion.isCompleteNFoldSegal_and_isEssentiallyConstant hk hC
    (LiftedTangential.isEssentiallyConstant_fibStructuredTheories E hC hd')
  have hev := LiftedTangential.isWeakEquivalence_liftedEvalFramesAlong E hk hC hd'
  exact ⟨hB, hB',
    fun u => LiftedStructureGroup.isWeakEquivalence_liftedTheoriesToFixedPointsAlong E k
        (Or.inl hk) C χ hev hφ u,
    fun u u' =>
      LiftedStructureGroup.nonempty_homotopy_liftedTheoriesToFixedPointsAlong E k
          (Or.inl hk) C χ hφ u u'⟩

end CobordismLurie
