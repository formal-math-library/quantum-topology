/-
The hook formula for the quantum dimensions of sl(N).
-/
import Canon.Lemmas.Export.Invariant.TypeALevelDimension
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.RootSystem.SlPartition

/-!
# The hook formula of Reshetikhin

Aiston and Morton give the quantum dimension of the module of `sl(N)` that belongs to a partition
`λ` as the product of `[N + j - i] / [λ_i + λ'_j - i - j + 1]` over the cells `(i, j)` of `λ`.  The
library defines it by Weyl's product over the positive roots.  The two agree for every `N` and
every partition; with more than `N` rows both are zero.

## Main result

* `Checks.SlQuantumDimension.slQuantumDimension_eq_prod`: the hook formula.
-/

open Export Finset QuantumGroup QuantumGroup.CartanDatum
open Homfly.TorusKnot (bracket bracket_ne_zero prod_pairs_mul_hookLength)

namespace Checks.SlQuantumDimension

/-- The variable of the rational functions, as a unit. -/
noncomputable def variableUnit : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- For the variable `X` the bracket of `m` is `X ^ m - X ^ (-m)`. -/
theorem bracket_variableUnit (m : ℤ) :
    bracket variableUnit m = RatFunc.X ^ m - RatFunc.X ^ (-m) := by
  rw [bracket, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  rfl

/-- A product over the pairs `i < j` of indices below `n + 1`. -/
theorem prod_orderedPairs {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∏ p ∈ orderedPairs n, f p.1 p.2 = ∏ i ∈ range (n + 1), ∏ j ∈ Ico (i + 1) (n + 1), f i j := by
  rw [prod_sigma']
  refine prod_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
    fun _ _ => rfl
  · have := (mem_filter.1 hp).2
    simp only [mem_sigma, mem_range, mem_Ico]
    omega
  · simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · simp only [mem_sigma, mem_range, mem_Ico] at hq
    exact ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.2⟩), mem_filter.2 ⟨mem_univ _, hq.2.1⟩, rfl⟩

/-- The pairing of a positive root with the highest weight of a diagram and `ρ`. -/
theorem pairForm_eq (f : ℕ → ℤ) {n : ℕ} {p : Fin (n + 1) × Fin (n + 1)}
    (hp : p ∈ orderedPairs n) :
    pairForm (fun l : Fin n => f l - f (l + 1) + 1) p = f p.1 - f p.2 + p.2 - p.1 := by
  have hlt : (p.1 : ℕ) < p.2 := (mem_filter.1 hp).2
  have h2 := p.2.isLt
  have hI : (univ.filter fun l : Fin n => (p.1 : ℕ) ≤ l ∧ (l : ℕ) < p.2).map Fin.valEmbedding =
      Ico (p.1 : ℕ) p.2 := by
    ext l
    simp only [mem_map, mem_filter_univ, mem_Ico, Fin.valEmbedding_apply]
    exact ⟨fun ⟨k, hk, e⟩ => e ▸ hk, fun h => ⟨⟨l, by omega⟩, h, rfl⟩⟩
  have h := sum_map (univ.filter fun l : Fin n => (p.1 : ℕ) ≤ l ∧ (l : ℕ) < p.2) Fin.valEmbedding
    fun l => f l - f (l + 1) + 1
  rw [hI, sum_add_distrib, sum_Ico_eq_sum_range] at h
  simp only [add_assoc _ _ 1] at h
  rw [sum_range_sub' fun l => f (p.1 + l)] at h
  refine h.symm.trans ?_
  rw [add_zero, Nat.add_sub_cancel' hlt.le, sum_const, Nat.card_Ico, nsmul_one,
    Nat.cast_sub hlt.le]
  ring

/-- **The hook formula.** The quantum dimension of the module of `sl(N)` given by `μ` is the
product of `[N + j - i] / [h]` over the cells `(i, j)` of `μ`, where `h` is the hook length. -/
theorem slQuantumDimension_eq_prod (N : ℕ) (μ : YoungDiagram) :
    slQuantumDimension N μ = ∏ c ∈ μ.cells,
      (RatFunc.X ^ ((N : ℤ) + (c.2 - c.1)) - RatFunc.X ^ (-((N : ℤ) + (c.2 - c.1)))) /
        (RatFunc.X ^ (μ.hookLength c : ℤ) - RatFunc.X ^ (-(μ.hookLength c : ℤ))) := by
  have hu : ∀ m : ℤ, m ≠ 0 → variableUnit ^ m ≠ 1 := fun m hm h =>
    QuantumInvariant.not_isOfFinOrder_ratFuncX (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩)
  simp only [← bracket_variableUnit]
  rw [slQuantumDimension]
  by_cases h : μ.colLen 0 ≤ N
  · rw [if_pos h]
    have key := prod_pairs_mul_hookLength (u := variableUnit) μ h
    have hhook : ∏ c ∈ μ.cells, bracket variableUnit (μ.hookLength c) ≠ 0 :=
      prod_ne_zero_iff.2 fun c hc => bracket_ne_zero hu (by
        obtain ⟨i, j⟩ := c
        have h1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
        have h2 := YoungDiagram.mem_iff_lt_colLen.1 hc
        show ((μ.rowLen i + μ.colLen j - i - j - 1 : ℕ) : ℤ) ≠ 0
        omega)
    rw [prod_div_distrib, eq_div_iff hhook]
    split_ifs with hN
    · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
      all_goals simpa using key
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [← prod_orderedPairs n fun i j => bracket variableUnit ((j : ℤ) - i),
        ← prod_orderedPairs n fun i j =>
          bracket variableUnit ((μ.rowLen i : ℤ) - μ.rowLen j + j - i)] at key
      have hdom : (typeA n).IsDominant (μ.slWeight (n + 1)) := fun i =>
        sub_nonneg.2 (Nat.cast_le.2 (μ.rowLen_anti _ _ (Nat.le_succ _)))
      have hden : ∏ p ∈ orderedPairs n, bracket variableUnit ((p.2 : ℤ) - p.1) ≠ 0 :=
        prod_ne_zero_iff.2 fun p hp => bracket_ne_zero hu (by
          have := (mem_filter.1 hp).2
          omega)
      have hq : (slDatum (n + 1)).quantumDimension (μ.slWeight (n + 1)) =
          (∏ p ∈ orderedPairs n,
            bracket variableUnit ((μ.rowLen p.1 : ℤ) - μ.rowLen p.2 + p.2 - p.1)) /
          ∏ p ∈ orderedPairs n, bracket variableUnit ((p.2 : ℤ) - p.1) := by
        change (typeA n).quantumDimension (μ.slWeight (n + 1)) = _
        rw [quantumDimension, if_pos ⟨isSimple_typeA (by omega), hdom⟩, positiveRoots_typeA,
          finprod_mem_coe_finset, prod_image (typeAPair_injOn n), ← prod_div_distrib]
        refine prod_congr rfl fun p hp => ?_
        rw [bracket_variableUnit, bracket_variableUnit, form_typeAPair _ hp, form_typeAPair _ hp,
          ← pairForm_eq (fun i => (μ.rowLen i : ℤ)) hp]
        have h0 := pairForm_eq (fun _ => 0) hp
        simp only [sub_self, zero_add] at h0
        rw [← h0]
        rfl
      rw [hq, div_mul_eq_mul_div, div_eq_iff hden, key, mul_comm]
  · rw [if_neg h, eq_comm, prod_eq_zero_iff]
    refine ⟨(N, 0), YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h), ?_⟩
    simp [bracket]

end Checks.SlQuantumDimension
