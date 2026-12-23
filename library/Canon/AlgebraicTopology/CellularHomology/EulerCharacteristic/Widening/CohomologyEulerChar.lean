import Canon.AlgebraicTopology.CellularHomology.EulerCharacteristic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas


open CategoryTheory Limits Topology Simplicial

namespace EulerCharacteristic.Widening.CohomologyEulerChar

theorem not_finite_cwComplex_nat [CWComplex (Set.univ : Set ℕ)] :
    ¬ RelCWComplex.Finite (Set.univ : Set ℕ) := by
  intro _
  have := RelCWComplex.finite_cells_of_finite (C := (Set.univ : Set ℕ))
  have hc : IsCompact (Set.univ : Set ℕ) := by
    rw [← CWComplex.union (C := (Set.univ : Set ℕ)), Set.iUnion_sigma']
    exact isCompact_iUnion fun _ ↦ RelCWComplex.isCompact_closedCell
  exact Set.infinite_univ hc.finite_of_discrete

instance hasDimensionLT_nat : (TopCat.toSSet.obj (TopCat.of ℕ)).HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    let e := TopCat.toSSetIsoConst (TopCat.of ℕ)
    have hx : x = (TopCat.toSSet.obj (TopCat.of ℕ)).σ 0
        (e.inv.app (Opposite.op ⦋m⦌) (e.hom.app (Opposite.op ⦋m + 1⦌) x)) := by
      rw [SimplicialObject.σ, ← NatTrans.naturality_apply]
      exact (Iso.hom_inv_id_app_apply e (Opposite.op ⦋m + 1⦌) x).symm
    rw [hx]
    exact SSet.σ_mem_degenerate (X := TopCat.toSSet.obj (TopCat.of ℕ)) 0 _

theorem isZero_normalizedChains_nat {q : ℤ} (hq : q ≠ 0) :
    IsZero ((TopCat.normalizedSingularChains ℚ (TopCat.of ℕ)).X q) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact HomologicalComplex.isZero_extend_X _ _ q fun i hi ↦ by
      change ((i : ℕ) : ℤ) = q at hi; omega
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, by omega⟩
    exact (SSet.isZero_normalizedChainComplex_X_of_hasDimensionLT
      (X := TopCat.toSSet.obj (TopCat.of ℕ)) (R := ModuleCat.of ℚ ℚ) n 1 (by omega)).of_iso
      (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatToInt (i := n) rfl)

theorem isZero_cochains_nat {q : ℤ} (hq : q ≠ 0) :
    IsZero ((TopCat.normalizedSingularCochainComplex ℚ (TopCat.of ℕ) (ModuleCat.of ℚ ℚ)).X q) := by
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_normalizedChains_nat hq)
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun (f g : (TopCat.normalizedSingularChains
    ℚ (TopCat.of ℕ)).X q →ₗ[ℚ] ModuleCat.of ℚ ℚ) ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

theorem rank_normalizedChains_zero_nat :
    Module.rank ℚ ((TopCat.normalizedSingularChains ℚ (TopCat.of ℕ)).X 0) =
      Cardinal.aleph0 := by
  classical
  refine (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
    IsColimit.coconePointUniqueUpToIso
      ((TopCat.toSSet.obj (TopCat.of ℕ)).isColimitCofanNormalizedChainComplex
        (ModuleCat.of ℚ ℚ) 0)
      (coproductIsCoproduct _) ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv.rank_eq.trans ?_
  refine (finsuppLequivDFinsupp (M := ℚ) ℚ).rank_eq.symm.trans ?_
  rw [rank_finsupp_self', SSet.nondegenerate_zero, Cardinal.mk_univ,
    Cardinal.mk_congr TopCat.toSSetObj₀Equiv]
  exact Cardinal.mk_nat

theorem not_finite_cohomologyZero_nat :
    ¬ Module.Finite ℚ
      ((TopCat.normalizedSingularCochainComplex ℚ (TopCat.of ℕ)
        (ModuleCat.of ℚ ℚ)).homology 0) := by
  intro hfin
  have h₁ := isZero_cochains_nat (q := (ComplexShape.up ℤ).prev 0) (by simp)
  have h₃ := isZero_cochains_nat (q := (ComplexShape.up ℤ).next 0) (by simp)
  let H := ShortComplex.LeftHomologyData.ofZeros
    ((TopCat.normalizedSingularCochainComplex ℚ (TopCat.of ℕ) (ModuleCat.of ℚ ℚ)).sc 0)
    (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  have : Module.Finite ℚ
      ((TopCat.normalizedSingularCochainComplex ℚ (TopCat.of ℕ)
        (ModuleCat.of ℚ ℚ)).sc 0).homology :=
    hfin
  have h₂ : Module.Finite ℚ
      (Module.Dual ℚ ((TopCat.normalizedSingularChains ℚ (TopCat.of ℕ)).X 0)) :=
    Module.Finite.equiv H.homologyIso.toLinearEquiv
  rw [Module.finite_dual_iff] at h₂
  exact (Module.rank_lt_aleph0 ℚ _).ne rank_normalizedChains_zero_nat

theorem cohomologyEulerChar_rat_nat : TopCat.cohomologyEulerChar ℚ (TopCat.of ℕ) = 0 := by
  rw [TopCat.cohomologyEulerChar,
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ ∅]
  · simp
  · rw [GradedObject.finrankSupport_subset_iff]
    intro i _
    rcases eq_or_ne i 0 with rfl | hi
    · exact Module.finrank_of_not_finite not_finite_cohomologyZero_nat
    · have : Subsingleton
          ((TopCat.normalizedSingularCochainComplex ℚ (TopCat.of ℕ)
            (ModuleCat.of ℚ ℚ)).homology i) :=
        ModuleCat.isZero_iff_subsingleton.1 (ShortComplex.isZero_homology_of_isZero_X₂
          (S := (TopCat.normalizedSingularCochainComplex ℚ (TopCat.of ℕ)
            (ModuleCat.of ℚ ℚ)).sc i)
          (isZero_cochains_nat hi))
      exact Module.finrank_zero_of_subsingleton

theorem widening_nat :
    TopCat.cohomologyEulerChar ℚ (TopCat.of ℕ) = 0 ∧
      ∀ [CWComplex (Set.univ : Set ℕ)], ¬ RelCWComplex.Finite (Set.univ : Set ℕ) :=
  ⟨cohomologyEulerChar_rat_nat, not_finite_cwComplex_nat⟩

end EulerCharacteristic.Widening.CohomologyEulerChar
