import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Zeros of finite order

A function of one variable with a derivative of order at most `r` different from zero at each of
its zeros in a compact set has finitely many zeros there.

## Main results

* `CobordismLow.eventually_ne_zero_of_iteratedDeriv_ne_zero`: zeros of finite order are isolated.
* `CobordismLow.finite_zeros_of_exists_iteratedDeriv_ne_zero`: finitely many zeros.
-/

open Filter Topology Set

namespace CobordismLow

/-- A zero of a smooth function at which some iterated derivative does not vanish is isolated
among the zeros. -/
theorem eventually_ne_zero_of_iteratedDeriv_ne_zero :
    ∀ (r : ℕ) {f : ℝ → ℝ} {s : ℝ}, ContDiff ℝ r f → iteratedDeriv r f s ≠ 0 →
      ∀ᶠ t in 𝓝[≠] s, f t ≠ 0
  | 0, f, s, hf, h => nhdsWithin_le_nhds (hf.continuous.continuousAt.eventually_ne
      (by simpa using h))
  | r + 1, f, s, hf, h => by
    have hd : ∀ᶠ t in 𝓝[≠] s, deriv f t ≠ 0 :=
      eventually_ne_zero_of_iteratedDeriv_ne_zero r hf.deriv' (by rwa [← iteratedDeriv_succ'])
    rcases ne_or_eq (f s) 0 with h0 | h0
    · exact nhdsWithin_le_nhds (hf.continuous.continuousAt.eventually_ne h0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hd ⊢
    obtain ⟨ε, hε, hd⟩ := hd
    refine ⟨ε, hε, fun t ht hne h1 => ?_⟩
    rw [Real.dist_eq, abs_lt] at ht
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨u, hu, hu0⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn (h1.trans h0.symm)
      exact hd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]) hu.2.ne hu0
    · obtain ⟨u, hu, hu0⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn (h0.trans h1.symm)
      exact hd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]) hu.1.ne' hu0

/-- A smooth function whose zeros in a compact set have finite order has finitely many there. -/
theorem finite_zeros_of_exists_iteratedDeriv_ne_zero {f : ℝ → ℝ} {r : ℕ} (hf : ContDiff ℝ r f)
    {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ s ∈ K, f s = 0 → ∃ i ≤ r, iteratedDeriv i f s ≠ 0) :
    {s | s ∈ K ∧ f s = 0}.Finite := by
  refine (hK.inter_right (isClosed_eq hf.continuous continuous_const)).finite
    (isDiscrete_iff_nhdsNE.2 fun s hs => ?_)
  rw [inf_principal_eq_bot]
  obtain ⟨i, hi, hne⟩ := h s hs.1 hs.2
  filter_upwards [eventually_ne_zero_of_iteratedDeriv_ne_zero i (hf.of_le (by exact_mod_cast hi))
    hne] with t ht hts
  exact ht hts.2

end CobordismLow
