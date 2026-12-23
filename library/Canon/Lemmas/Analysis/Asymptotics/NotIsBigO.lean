import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sequences that are not `O` of a negative power

A sequence of complex numbers that is `O(r^x)` with `x < 0` tends to zero, so a sequence whose
norm keeps returning above a positive bound is not.
-/

open Filter Asymptotics Topology

/-- A complex sequence whose norm is at least `ε > 0` for arbitrarily large indices is not
`O(r^x)` for a negative exponent `x`. -/
theorem not_isBigO_rpow_of_frequently_le_norm {g : ℕ → ℂ} {x ε : ℝ} (hx : x < 0) (hε : 0 < ε)
    (h : ∃ᶠ r in atTop, ε ≤ ‖g r‖) : ¬g =O[atTop] fun r : ℕ => (r : ℝ) ^ x := fun hO => by
  have hx' : Tendsto (fun r : ℕ => (r : ℝ) ^ x) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (neg_pos.2 hx)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, neg_neg] using this
  have ht : Tendsto g atTop (𝓝 0) := hO.trans_tendsto hx'
  have hlt : ∀ᶠ r in atTop, ‖g r‖ < ε :=
    (tendsto_zero_iff_norm_tendsto_zero.1 ht).eventually_lt_const hε
  obtain ⟨r, h1, h2⟩ := (h.and_eventually hlt).exists
  exact absurd h2 (not_lt.2 h1)
