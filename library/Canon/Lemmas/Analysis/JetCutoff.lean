/-
Derivatives of a product with a cut-off function.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Cutting off a jet bound

The derivatives up to a given order of the product with a smooth function of compact support are
bounded everywhere by those of the other factor on that support.

## Main results

* `exists_cutoff_jet_bound`: the bound.
-/

open scoped ContDiff

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The derivatives up to order `M` of `χ • g` are bounded everywhere by a multiple of the bound
on those of `g` on the support of `χ`. -/
theorem exists_cutoff_jet_bound {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (M : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ g : X → V, ContDiff ℝ ∞ g → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ M, ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ i g x‖ ≤ c) →
        ∀ i ≤ M, ∀ x, ‖iteratedFDeriv ℝ i (fun y => χ y • g y) x‖ ≤ A * c := by
  have hC : ∀ l : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ l χ x‖ ≤ C := fun l =>
    (hc.iteratedFDeriv l).exists_bound_of_continuous
      (hχ.continuous_iteratedFDeriv (m := l) (WithTop.coe_le_coe.2 le_top))
  choose C hC using hC
  have hC0 : ∀ l, 0 ≤ C l := fun l => (norm_nonneg _).trans (hC l 0)
  have h0 : ∀ m : ℕ, 0 ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i :=
    fun m => Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC0 i)
  refine ⟨1 + ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun m _ => h0 m),
    fun g hg c hc0 hb m hm x => ?_⟩
  by_cases hx : x ∈ tsupport χ
  · refine (norm_iteratedFDeriv_smul_le (N := ∞) hχ hg x (WithTop.coe_le_coe.2 le_top)).trans ?_
    calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
          ‖iteratedFDeriv ℝ (m - i) g x‖
        ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C i * c :=
          Finset.sum_le_sum fun i _ => mul_le_mul
            (mul_le_mul_of_nonneg_left (hC i x) (Nat.cast_nonneg _)) (hb _ (by omega) x hx)
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hC0 i))
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun l _ => h0 l)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hm))).trans
              (le_add_of_nonneg_left zero_le_one)) hc0
  · rw [image_eq_zero_of_notMem_tsupport (f := iteratedFDeriv ℝ m fun y => χ y • g y)
      fun h => hx ((tsupport_smul_subset_left χ _) (tsupport_iteratedFDeriv_subset m h)), norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => h0 m)) hc0
