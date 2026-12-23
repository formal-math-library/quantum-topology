/-
The critical points of a periodic function with non-degenerate critical points, in increasing
order over one period.
-/
import Canon.Lemmas.Analysis.NondegenerateCritical
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The critical points of a periodic Morse function in increasing order

A function of class `C²` on the real line with period `2π` whose critical points are all
non-degenerate has finitely many critical points in a period, and at least one.  Listing those
in `[0, 2π)` in increasing order and repeating the first one after a full turn gives numbers
`s 0 < s 1 < … < s c = s 0 + 2π` such that the critical points of the function are exactly the
numbers `s e + 2πk` with `e < c` and `k` an integer
(`ParametricMorse.exists_sorted_critical`).
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace ParametricMorse

/-- A continuous function with period `2π` has a critical point in the half-open period interval
`[0, 2π)`: a point where it takes its maximum. -/
theorem exists_critical_mem_Ico {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Function.Periodic h (2 * Real.pi)) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), deriv h t = 0 := by
  obtain ⟨t, ht, hmax⟩ :=
    NondegenerateCritical.exists_forall_le_of_periodic hc Real.two_pi_pos hper 0
  rw [zero_add] at ht
  have hloc : IsLocalMax h t := Filter.Eventually.of_forall hmax
  exact ⟨t, ht, hloc.deriv_eq_zero⟩

/-- The critical points of a periodic function with non-degenerate critical points, listed in
increasing order over one period. -/
theorem exists_sorted_critical {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Function.Periodic h (2 * Real.pi))
    (hM : ∀ x, deriv h x = 0 → deriv (deriv h) x ≠ 0) :
    ∃ (c : ℕ) (s : Fin (c + 1) → ℝ), StrictMono s ∧ s (Fin.last c) = s 0 + 2 * Real.pi ∧
      ∀ x, deriv h x = 0 ↔ ∃ (e : Fin c) (k : ℤ), x = s e.castSucc + k * (2 * Real.pi) := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hperd : Function.Periodic (deriv h) (2 * Real.pi) :=
    NondegenerateCritical.periodic_deriv hper
  -- the critical points in `[0, 2π)`
  have hfin : {t | t ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ deriv h t = 0}.Finite :=
    (NondegenerateCritical.finite_critical hh hM 0 (2 * Real.pi)).subset
      fun t ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩
  set S : Finset ℝ := hfin.toFinset with hS
  have hmem : ∀ t, t ∈ S ↔ t ∈ Ico (0 : ℝ) (2 * Real.pi) ∧ deriv h t = 0 := fun t => by
    rw [hS, Set.Finite.mem_toFinset]
    rfl
  obtain ⟨t₀, ht₀, ht₀'⟩ := exists_critical_mem_Ico hh.continuous hper
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨t₀, (hmem t₀).2 ⟨ht₀, ht₀'⟩⟩
  set emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl with hemb
  have hembS : ∀ j, emb j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  have hemb0 : ∀ j, 0 ≤ emb j := fun j => ((hmem _).1 (hembS j)).1.1
  have hembT : ∀ j, emb j < 2 * Real.pi := fun j => ((hmem _).1 (hembS j)).1.2
  have hembd : ∀ j, deriv h (emb j) = 0 := fun j => ((hmem _).1 (hembS j)).2
  refine ⟨S.card, Fin.snoc (fun j => emb j) (emb ⟨0, hcard⟩ + 2 * Real.pi), ?_, ?_, ?_⟩
  · -- strictly increasing
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        linarith [hembT i, hemb0 ⟨0, hcard⟩]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last _))
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact emb.strictMono (Fin.castSucc_lt_castSucc_iff.1 hij)
  · -- the last number is the first one after a full turn
    have h0 : (0 : Fin (S.card + 1)) = Fin.castSucc ⟨0, hcard⟩ := rfl
    rw [Fin.snoc_last, h0, Fin.snoc_castSucc]
  · -- the critical points
    intro x
    constructor
    · intro hx
      have hy : toIcoMod hT 0 x ∈ S := by
        rw [hmem]
        refine ⟨by simpa using toIcoMod_mem_Ico hT 0 x, ?_⟩
        rw [← self_sub_toIcoDiv_zsmul, hperd.sub_zsmul_eq]
        exact hx
      have hrange : toIcoMod hT 0 x ∈ Set.range emb := by
        rw [hemb, Finset.range_orderEmbOfFin]
        exact hy
      obtain ⟨e, he⟩ := hrange
      refine ⟨e, toIcoDiv hT 0 x, ?_⟩
      rw [Fin.snoc_castSucc, he, ← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul hT 0 x).symm
    · rintro ⟨e, k, rfl⟩
      rw [Fin.snoc_castSucc, (hperd.int_mul k) (emb e)]
      exact hembd e

end ParametricMorse
