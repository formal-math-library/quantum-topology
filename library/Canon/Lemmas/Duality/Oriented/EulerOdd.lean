/-
The Euler characteristic of a closed oriented manifold of odd dimension.
-/
import Canon.Lemmas.Duality.Oriented.PairingCohomology
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.SingularCohomology.CompactRetractFinite

/-!
# The Euler characteristic in odd dimensions

On a compact manifold every cochain has compact support, so Poincaré duality identifies
`H^j(M; ℚ)` with the dual of `H^(n-j)(M; ℚ)`, and there is no cohomology above the dimension.
In odd dimension the Betti numbers of complementary degrees cancel in pairs.

## Main results

* `AlgebraicTopology.Oriented.finrank_cohomology_eq_of_add_eq`: equal Betti numbers.
* `AlgebraicTopology.Oriented.eulerCharacteristic_eq_zero_of_odd`: `χ = 0` in odd dimension.
-/

open Set Module

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  {O : singularChain M n → M → Prop}

omit [T2Space M] in
/-- On a compact space the coboundaries with compact support are all the coboundaries. -/
theorem compactSupportCoboundaries_univ_eq (q : ℕ) :
    compactSupportCoboundaries (univ : Set M) q = singularCoboundariesB ℚ M ℚ q := by
  cases q with
  | zero => rfl
  | succ i =>
    refine le_antisymm (fun φ hφ => ?_) fun φ hφ => ?_
    · obtain ⟨η, -, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
      exact ⟨η, rfl⟩
    · obtain ⟨η, rfl⟩ := hφ
      exact mem_compactSupportCoboundaries_succ.2 ⟨η, ⟨univ, isCompact_univ, subset_rfl, by
        rw [compl_univ]
        exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim⟩, rfl⟩

/-- Poincaré duality on a compact manifold: the Betti number of degree `j` is at most that of
the complementary degree. -/
theorem finrank_cohomology_le_of_add_eq (hO : IsOrientation O) (hn : n ≠ 0) {N : ℕ}
    (hfin : IsHomologyFinite M N) {j q : ℕ} (hjq : j + q = n) :
    finrank ℚ (singularCohomologyB ℚ M ℚ j) ≤ finrank ℚ (singularCohomologyB ℚ M ℚ q) := by
  have := hfin.finite_singularCohomologyB_rat q
  let Φ : singularCohomologyB ℚ M ℚ q →ₗ[ℚ]
      Submodule.Subquotient (compactSupportCocycles (univ : Set M) q)
        (compactSupportCoboundaries univ q) :=
    Submodule.mapQ ((singularCoboundariesB ℚ M ℚ q).submoduleOf (singularCocyclesB ℚ M ℚ q)) _
      (Submodule.inclusion fun _ hφ => mem_compactSupportCocycles_univ hφ)
      fun φ hφ => by
        show (φ : singularCochain M ℚ q) ∈ compactSupportCoboundaries univ q
        rw [compactSupportCoboundaries_univ_eq]
        exact hφ
  have hΦ : Function.Surjective Φ := fun y => by
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ⟨φ, hφ.2⟩, rfl⟩
  have hinj : Function.Injective
      ((LinearMap.dualMap Φ).comp (cohomologyCupPairing hO hjq)) :=
    (LinearMap.dualMap_injective_of_surjective hΦ).comp (cohomologyCupPairing_injective hO hn hjq)
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans Subspace.dual_finrank_eq.le

/-- Poincaré duality on a compact manifold: complementary degrees have equal Betti numbers. -/
theorem finrank_cohomology_eq_of_add_eq (hO : IsOrientation O) (hn : n ≠ 0) {N : ℕ}
    (hfin : IsHomologyFinite M N) {j q : ℕ} (hjq : j + q = n) :
    finrank ℚ (singularCohomologyB ℚ M ℚ j) = finrank ℚ (singularCohomologyB ℚ M ℚ q) :=
  le_antisymm (finrank_cohomology_le_of_add_eq hO hn hfin hjq)
    (finrank_cohomology_le_of_add_eq hO hn hfin (by omega))

/-- The rational cohomology of a compact manifold vanishes above its dimension. -/
theorem subsingleton_cohomology_of_lt (hO : IsOrientation O) (hn : n ≠ 0) {q : ℕ} (hq : n < q) :
    Subsingleton (singularCohomologyB ℚ M ℚ q) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  rw [cocycleClass_eq_zero_iff, ← compactSupportCoboundaries_univ_eq]
  exact (isPoincareDualityOn_univ hO hn).compactSupportCocycles_le q hq
    (mem_compactSupportCocycles_univ hφ)

/-- **A closed oriented manifold of odd dimension has Euler characteristic zero.** -/
theorem eulerCharacteristic_eq_zero_of_odd (hO : IsOrientation O) (hn : Odd n) {N : ℕ}
    (hfin : IsHomologyFinite M N) : eulerCharacteristic M = 0 := by
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have hfin' : IsHomologyFinite M (max N (n + 1)) := hfin.mono (le_max_left _ _)
  rw [hfin'.eulerCharacteristic_eq_sum_finrank_rat]
  set f : ℕ → ℤ := fun i => (-1) ^ i * (finrank ℚ (singularCohomologyB ℚ M ℚ i) : ℤ) with hf
  rw [← Finset.sum_subset (s₁ := Finset.range (n + 1))
    (Finset.range_subset_range.2 (le_max_right _ _)) fun i _ hi => by
      have := subsingleton_cohomology_of_lt (M := M) hO hn0
        (Nat.lt_of_succ_le (not_lt.1 (Finset.mem_range.not.1 hi)))
      simp [finrank_zero_of_subsingleton]]
  have hsum := Finset.sum_range_reflect f (n + 1)
  have hneg : ∀ i ∈ Finset.range (n + 1), f (n + 1 - 1 - i) = -f i := fun i hi => by
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [hf, add_tsub_cancel_right]
    rw [finrank_cohomology_eq_of_add_eq hO hn0 hfin (show n - i + i = n by omega)]
    have hsgn : ((-1 : ℤ) ^ (n - i)) * (-1) ^ i = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hin, hn.neg_one_pow]
    rcases neg_one_pow_eq_or ℤ i with h | h <;> rw [h] at hsgn ⊢ <;>
      simp only [mul_one, mul_neg, neg_inj] at hsgn <;> rw [hsgn] <;> ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hsum
  show ∑ i ∈ Finset.range (n + 1), f i = 0
  linarith

end Oriented

end AlgebraicTopology
