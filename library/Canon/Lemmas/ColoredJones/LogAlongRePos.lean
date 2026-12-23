import Canon.ColoredJones.DeformedLimit

/-!
# The logarithm followed along a sequence of numbers with positive real parts

The logarithm followed along a sequence `z`, `ColoredJones.IsDeformedLimit.logAlong z N`, is the
sum of the principal logarithms of the quotients `z (M + 1) / z M` for `M < N`.  When the terms of
the sequence have positive real parts, the principal logarithm of each quotient is the difference
of the principal logarithms, and the logarithm followed along the sequence is the principal
logarithm up to a constant.

## Main results

* `Complex.log_div_of_re_pos`: `log (a / b) = log a - log b` when `a` and `b` have positive real
  parts.
* `ColoredJones.IsDeformedLimit.logAlong_of_re_pos`: past an index from which the terms have
  positive real parts, `logAlong z N` is `log (z N)` up to a constant.
* `ColoredJones.IsDeformedLimit.isLogLimit_iff_of_re_pos`: for a sequence whose terms have
  positive real parts for all large `N`, the number `L` is the limit of `log (z N) / N`, the
  logarithm being followed along the sequence, if and only if the principal logarithms
  `log (z N)`, divided by `N`, tend to `L`.
-/

open Filter Topology

namespace Complex

/-- The principal logarithm of the quotient of two complex numbers with positive real parts is
the difference of their principal logarithms. -/
theorem log_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    log (a / b) = log a - log b := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  have hbπ : arg b ≠ Real.pi := by
    intro h
    rw [h] at h2
    linarith [Real.pi_pos]
  have hmem : arg a + arg b⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_inv, if_neg hbπ]
    constructor <;> linarith [Real.pi_pos]
  rw [div_eq_mul_inv, (log_mul_eq_add_log_iff ha0 (inv_ne_zero hb0)).2 hmem, log_inv b hbπ,
    sub_eq_add_neg]

end Complex

namespace ColoredJones.IsDeformedLimit

/-- Past an index from which the terms of a sequence `z` have positive real parts, the logarithm
followed along `z` is the principal logarithm of `z N` up to a constant. -/
theorem logAlong_of_re_pos {z : ℕ → ℂ} {N₀ N : ℕ} (hz : ∀ M, N₀ ≤ M → 0 < (z M).re)
    (hN : N₀ ≤ N) :
    logAlong z N = logAlong z N₀ + (Complex.log (z N) - Complex.log (z N₀)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [logAlong, Finset.sum_range_succ, ← logAlong, ih,
      Complex.log_div_of_re_pos (hz (n + 1) (hn.trans n.le_succ)) (hz n hn)]
    ring

/-- For a sequence `z` whose terms have positive real parts for all large `N`, the number `L` is
the limit of `log (z N) / N`, the logarithm being followed along the sequence, if and only if
the principal logarithms of the terms `z N`, divided by `N`, tend to `L`. -/
theorem isLogLimit_iff_of_re_pos {z : ℕ → ℂ} (h : ∀ᶠ N : ℕ in atTop, 0 < (z N).re) (L : ℂ) :
    IsLogLimit z L ↔ Tendsto (fun N : ℕ => Complex.log (z N) / N) atTop (𝓝 L) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  have hne : ∀ᶠ N : ℕ in atTop, z N ≠ 0 := h.mono fun N hN h0 => by
    rw [h0, Complex.zero_re] at hN
    exact lt_irrefl _ hN
  have hc0 :
      Tendsto (fun N : ℕ => (logAlong z N₀ - Complex.log (z N₀)) / (N : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have e : (fun N : ℕ => logAlong z N / N) =ᶠ[atTop]
      fun N : ℕ => Complex.log (z N) / N + (logAlong z N₀ - Complex.log (z N₀)) / N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [logAlong_of_re_pos hN₀ hN]
    ring
  rw [IsLogLimit, tendsto_congr' e]
  constructor
  · rintro ⟨-, h1⟩
    simpa using h1.sub hc0
  · intro h1
    exact ⟨hne, by simpa using h1.add hc0⟩

end ColoredJones.IsDeformedLimit
