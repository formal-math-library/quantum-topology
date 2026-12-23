/-
Critical points of a smooth family of periodic functions that lie on one level keep a distance.
-/
import Canon.Lemmas.Tangle.HeightEvents
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# A gap between critical points on one level

Let `h u s` be a smooth family of functions of `s`, periodic of period `2π`, with parameter `u`
in `[0, 1]`, such that at every critical point at which the second derivative vanishes the third
derivative does not.  Then there is a distance `r > 0` such that two different critical points
of one function `h u` that are closer than `r` never have the same value.

Indeed two critical points with the same value enclose, by the theorem of Rolle applied three
times, a zero of the second and a zero of the third derivative; and the rectangle
`[0, 1] × [0, 2π]` is covered by the three open sets on which the first, the second and the
third derivative do not vanish, so that a Lebesgue number of this cover serves as `r`.

## Main results

* `Analysis.exists_zero_of_critical_pair`: the theorem of Rolle three times.
* `Analysis.exists_gap_of_cubic`: the gap.
-/

open Set Filter Topology
open scoped ContDiff

namespace Analysis

/-- Between two critical points of a smooth function at which it takes the same value there
are a zero of the second derivative and a zero of the third derivative. -/
theorem exists_zero_of_critical_pair {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s s' : ℝ}
    (hss' : s < s') (h1 : deriv f s = 0) (h2 : deriv f s' = 0) (heq : f s = f s') :
    (∃ x ∈ Icc s s', iteratedDeriv 2 f x = 0) ∧ ∃ x ∈ Icc s s', iteratedDeriv 3 f x = 0 := by
  have hf1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hf2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1).2
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hss' hf.continuous.continuousOn heq
  obtain ⟨a, ha, ha0⟩ :=
    exists_deriv_eq_zero hc.1 hf1.continuous.continuousOn (h1.trans hc0.symm)
  obtain ⟨b, hb, hb0⟩ :=
    exists_deriv_eq_zero hc.2 hf1.continuous.continuousOn (hc0.trans h2.symm)
  obtain ⟨d, hd, hd0⟩ := exists_deriv_eq_zero (ha.2.trans hb.1) hf2.continuous.continuousOn
    (ha0.trans hb0.symm)
  refine ⟨⟨a, ⟨ha.1.le, (ha.2.trans hc.2).le⟩, ?_⟩,
    ⟨d, ⟨(ha.1.trans hd.1).le, (hd.2.trans hb.2).le⟩, ?_⟩⟩
  · rw [TangleB.iteratedDeriv_two_eq_deriv_deriv]
    exact ha0
  · rw [TangleB.iteratedDeriv_three_eq_deriv, TangleB.iteratedDeriv_two_eq_deriv_deriv]
    exact hd0

/-- The iterated derivatives of a periodic function are periodic. -/
theorem iteratedDeriv_sub_int_mul {f : ℝ → ℝ} {c : ℝ} (hper : Function.Periodic f c) (n : ℕ)
    (k : ℤ) (x : ℝ) : iteratedDeriv n f (x - k * c) = iteratedDeriv n f x := by
  have hfun : (fun z => f (z - k * c)) = f := funext fun z => hper.sub_int_mul_eq k
  have h := congrFun (iteratedDeriv_comp_sub_const n f (k * c)) x
  rw [hfun] at h
  exact h.symm

variable {h : ℝ → ℝ → ℝ}

/-- In a smooth family of periodic functions whose degenerate critical points have a third
derivative different from zero, two critical points of one function that are close to each
other do not lie on one level. -/
theorem exists_gap_of_cubic (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hper : ∀ u, Function.Periodic (h u) (2 * Real.pi))
    (hcubic : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (h u) s = 0 → iteratedDeriv 2 (h u) s = 0 →
      iteratedDeriv 3 (h u) s ≠ 0) :
    ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s s', s < s' → s' < s + r → deriv (h u) s = 0 →
      deriv (h u) s' = 0 → h u s ≠ h u s' := by
  have hD1 : Continuous fun p : ℝ × ℝ => deriv (h p.1) p.2 :=
    (Reidemeister.Smooth.contDiff_deriv_moving hs).continuous
  have hD2 : Continuous fun p : ℝ × ℝ => iteratedDeriv 2 (h p.1) p.2 :=
    (TangleB.contDiff_iteratedDeriv_two_moving hs).continuous
  have hD3 : Continuous fun p : ℝ × ℝ => iteratedDeriv 3 (h p.1) p.2 := by
    simp only [TangleB.iteratedDeriv_three_eq_deriv]
    exact (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun u τ => iteratedDeriv 2 (h u) τ)
      (TangleB.contDiff_iteratedDeriv_two_moving hs)).continuous
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hopen : ∀ i : Fin 3, IsOpen ((![{p : ℝ × ℝ | deriv (h p.1) p.2 ≠ 0},
      {p : ℝ × ℝ | iteratedDeriv 2 (h p.1) p.2 ≠ 0},
      {p : ℝ × ℝ | iteratedDeriv 3 (h p.1) p.2 ≠ 0}] : Fin 3 → Set (ℝ × ℝ)) i) := by
    intro i
    match i with
    | 0 => exact isOpen_ne_fun hD1 continuous_const
    | 1 => exact isOpen_ne_fun hD2 continuous_const
    | 2 => exact isOpen_ne_fun hD3 continuous_const
  have hcover : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆
      ⋃ i : Fin 3, (![{p : ℝ × ℝ | deriv (h p.1) p.2 ≠ 0},
        {p : ℝ × ℝ | iteratedDeriv 2 (h p.1) p.2 ≠ 0},
        {p : ℝ × ℝ | iteratedDeriv 3 (h p.1) p.2 ≠ 0}] : Fin 3 → Set (ℝ × ℝ)) i := by
    intro p hp
    rw [mem_iUnion]
    by_cases h1 : deriv (h p.1) p.2 = 0
    · by_cases h2 : iteratedDeriv 2 (h p.1) p.2 = 0
      · exact ⟨2, hcubic p.1 hp.1 p.2 h1 h2⟩
      · exact ⟨1, h2⟩
    · exact ⟨0, h1⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK hopen hcover
  refine ⟨δ, hδ, fun u hu s s' hss' hlt h1 h2 heq => ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨Int.sub_floor_div_mul_nonneg s hpi, (Int.sub_floor_div_mul_lt s hpi).le⟩
  obtain ⟨⟨x2, hx2, hx20⟩, ⟨x3, hx3, hx30⟩⟩ := exists_zero_of_critical_pair
    (Reidemeister.Smooth.contDiff_moving_right hs u) hss' h1 h2 heq
  have hmem : ∀ x ∈ Icc s s', (u, x - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) ∈
      Metric.ball (u, s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) δ := by
    intro x hx
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
    refine ⟨hδ, ?_⟩
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨i, hi⟩ := hball (u, s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) ⟨hu, ht⟩
  match i with
  | 0 =>
    have h0 := hi (hmem s ⟨le_rfl, hss'.le⟩)
    have e := iteratedDeriv_sub_int_mul (hper u) 1 ⌊s / (2 * Real.pi)⌋ s
    rw [iteratedDeriv_one] at e
    exact h0 (e.trans h1)
  | 1 =>
    have h0 := hi (hmem x2 hx2)
    exact h0 ((iteratedDeriv_sub_int_mul (hper u) 2 ⌊s / (2 * Real.pi)⌋ x2).trans hx20)
  | 2 =>
    have h0 := hi (hmem x3 hx3)
    exact h0 ((iteratedDeriv_sub_int_mul (hper u) 3 ⌊s / (2 * Real.pi)⌋ x3).trans hx30)

end Analysis
