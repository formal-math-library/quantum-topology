/-
The method of continuity for Lipschitz maps.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The method of continuity for Lipschitz maps

## Main results

* `FloerAnalysis.surjective_of_forall_le_norm_sub`: a path of maps that expand distances consists of
  surjective maps if it begins with one.
-/

open Set

namespace FloerAnalysis

/-- **The method of continuity.**  Let `G t`, for `t` in the unit interval, be maps from a Banach
space that expand distances up to a factor and whose differences have small Lipschitz constants for
near times.  If `G 0` is onto, then so is `G 1`. -/
theorem surjective_of_forall_le_norm_sub {E F : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup F] {G : ℝ → E → F} {c K : ℝ} (hc : 0 < c) (h0 : Function.Surjective (G 0))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y, c * ‖x - y‖ ≤ ‖G t x - G t y‖)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
      ‖(G t x - G s x) - (G t y - G s y)‖ ≤ K * |t - s| * ‖x - y‖) : Function.Surjective (G 1) := by
  have step {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : |K| * |t - s| ≤ c / 2) (hG : Function.Surjective (G s)) :
      Function.Surjective (G t) := by
    intro y
    obtain ⟨g, hg⟩ := hG.hasRightInverse
    have hΦ : ContractingWith (1 / 2) fun x => g (y - (G t x - G s x)) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
      have h3 := h1 s hs (g (y - (G t x - G s x))) (g (y - (G t x' - G s x')))
      rw [hg, hg, sub_sub_sub_cancel_left] at h3
      have h4 : K * |t - s| * ‖x' - x‖ ≤ c / 2 * ‖x' - x‖ := by
        gcongr
        exact le_trans (by gcongr; exact le_abs_self K) hst
      have h5 := h3.trans ((h2 s hs t ht x' x).trans h4)
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x x']
      push_cast
      exact le_of_mul_le_mul_left (h5.trans_eq (by ring)) hc
    set x := ContractingWith.fixedPoint _ hΦ
    have h3 : g (y - (G t x - G s x)) = x := hΦ.fixedPoint_isFixedPt
    have h4 := hg (y - (G t x - G s x))
    rw [h3, eq_sub_iff_add_eq, add_sub_cancel] at h4
    exact ⟨x, h4⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |K| / c)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have key (k : ℕ) (hk : k ≤ n) : Function.Surjective (G (k / n)) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h3 {j : ℕ} (hj : j ≤ n) : (j / n : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hn0.le⟩
      refine step (h3 (k.le_succ.trans hk)) (h3 hk) ?_ (ih (k.le_succ.trans hk))
      rw [div_lt_iff₀ hc] at hn
      rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (one_div_pos.2 hn0),
        mul_one_div, div_le_iff₀ hn0]
      linarith
  simpa [hn0.ne'] using key n le_rfl

end FloerAnalysis
