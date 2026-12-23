/-
A map of the plane to the line that remembers both coordinates to first order.
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.NumberTheory.Real.Irrational

/-!
# The plane in the line, to first order at a point

A function of one real variable can depend on two variables through a function that is
differentiable at a point only.

* `exists_hasFDerivAt_fst_comp_snd`: there are `h : ℝ × ℝ → ℝ` and `k : ℝ → ℝ` with `h` having
  derivative the first projection and `k ∘ h` the second at the origin.
-/

noncomputable section

open Topology Filter Asymptotics

/-- There are `h` on the plane and `k` on the line such that at the origin `h` has the first
projection as derivative and `k ∘ h` the second. -/
theorem exists_hasFDerivAt_fst_comp_snd :
    ∃ (h : ℝ × ℝ → ℝ) (k : ℝ → ℝ), h 0 = 0 ∧
      HasFDerivAt h (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 ∧
      HasFDerivAt (fun u => k (h u)) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
  classical
  -- rational pairs near a point
  have hR : ∀ u : ℝ × ℝ, ∃ g : ℚ × ℚ, |(g.1 : ℝ) - u.1| ≤ ‖u‖ ^ 2 ∧
      |(g.2 : ℝ) - u.2| ≤ ‖u‖ ^ 2 ∧ (u = 0 → g = 0) := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨0, by simp, by simp, fun _ => rfl⟩
    · have hp : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show u.1 < u.1 + ‖u‖ ^ 2 by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show u.2 < u.2 + ‖u‖ ^ 2 by linarith)
      exact ⟨(a, b), by rw [abs_of_pos (sub_pos.2 ha1)]; linarith,
        by rw [abs_of_pos (sub_pos.2 hb1)]; linarith, fun h => absurd h hu⟩
  choose R hR1 hR2 hR0 using hR
  -- an injective encoding, close to the first coordinate
  let M : ℚ × ℚ → ℕ := fun g => Nat.pair (Encodable.encode g.2) ⌈2 / ‖((g.1 : ℝ), (g.2 : ℝ))‖ ^ 2⌉₊
  let q : ℚ × ℚ → ℚ := fun g => if g = 0 then 0 else 1 / ((M g : ℚ) + 1)
  let φ : ℚ × ℚ → ℝ := fun g => g.1 + (q g : ℝ) * √2
  have hinj : Function.Injective φ := by
    intro g g' e
    have hq : q g = q g' := by
      by_contra hne
      refine irrational_sqrt_two ⟨(g'.1 - g.1) / (q g - q g'), ?_⟩
      have : ((q g : ℝ) - q g') ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
      push_cast
      rw [div_eq_iff this]
      simp only [φ] at e
      linarith
    have ha : g.1 = g'.1 := by
      simp only [φ, hq, add_left_inj] at e
      exact_mod_cast e
    rcases eq_or_ne g 0 with rfl | hg
    · by_contra hg'
      simp only [q, if_pos, if_neg (Ne.symm hg')] at hq
      exact (by positivity : (1 : ℚ) / ((M g' : ℚ) + 1) ≠ 0) hq.symm
    · have hg' : g' ≠ 0 := fun h => by
        subst h
        simp only [q, if_pos, if_neg hg] at hq
        exact (by positivity : (1 : ℚ) / ((M g : ℚ) + 1) ≠ 0) hq
      simp only [q, if_neg hg, if_neg hg', one_div, inv_inj, add_left_inj, Nat.cast_inj, M] at hq
      exact Prod.ext ha (Encodable.encode_injective (Nat.pair_eq_pair.1 hq).1)
  have hφ : ∀ g, |φ g - g.1| ≤ ‖((g.1 : ℝ), (g.2 : ℝ))‖ ^ 2 := fun g => by
    rcases eq_or_ne g 0 with rfl | hg
    · simp [φ, q]
    simp only [φ, q, if_neg hg, add_sub_cancel_left]
    push_cast
    rw [abs_of_pos (by positivity)]
    have hn : 0 < ‖((g.1 : ℝ), (g.2 : ℝ))‖ ^ 2 := by
      refine pow_pos (norm_pos_iff.2 fun h => hg ?_) 2
      simpa [Prod.ext_iff] using h
    set n := ‖((g.1 : ℝ), (g.2 : ℝ))‖ ^ 2
    have hN : 2 / n ≤ (M g : ℝ) + 1 :=
      ((Nat.le_ceil (2 / n)).trans (by exact_mod_cast Nat.right_le_pair _ _)).trans
        (le_add_of_nonneg_right zero_le_one)
    rw [div_le_iff₀ hn] at hN
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_two_lt_three_halves]
  -- errors of second order
  have small : ∀ f : ℝ × ℝ → ℝ, (∀ᶠ u in 𝓝 0, |f u| ≤ 5 * ‖u‖ ^ 2) → f =o[𝓝 0] fun u => u := by
    refine fun f hf => (IsBigO.of_bound 5 ?_).trans_isLittleO
      ((isLittleO_norm_pow_id one_lt_two))
    filter_upwards [hf] with u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u‖)] using hu
  have hone : ∀ᶠ u : ℝ × ℝ in 𝓝 0, ‖u‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) one_pos] with u hu
    simpa using hu
  have h0 : φ (R 0) = 0 := by simp [hR0 0 rfl, φ, q]
  refine ⟨fun u => φ (R u), fun t => ((Function.invFun φ t).2 : ℝ), h0, ?_, ?_⟩
  · refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (small _ ?_)
    filter_upwards [hone] with u hu
    have hnorm : ‖((((R u).1 : ℚ) : ℝ), (((R u).2 : ℚ) : ℝ))‖ ≤ 2 * ‖u‖ := by
      have h1 : |u.1| ≤ ‖u‖ := norm_fst_le u
      have h2 : |u.2| ≤ ‖u‖ := norm_snd_le u
      have := norm_nonneg u
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;>
        nlinarith [abs_le.1 (hR1 u), abs_le.1 (hR2 u), abs_le.1 h1, abs_le.1 h2]
    have h := abs_le.1 ((hφ (R u)).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2))
    have h' := abs_le.1 (hR1 u)
    simp only [zero_add, h0, ContinuousLinearMap.coe_fst', sub_zero]
    rw [abs_le]
    constructor <;> nlinarith
  · refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (small _ (.of_forall fun u => ?_))
    simp only [zero_add, Function.leftInverse_invFun hinj _, hR0 0 rfl, Prod.snd_zero,
      Rat.cast_zero, sub_zero, ContinuousLinearMap.coe_snd']
    exact (hR2 u).trans (by nlinarith [sq_nonneg ‖u‖])
