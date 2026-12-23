/-
Making a smooth function of a time and a parameter periodic in the parameter at all times.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.Round

/-!
# Periodic extension in the parameter

A smooth function `f (u, s)` of a time `u` and a parameter `s` which has period `1` in `s` at
some times only is replaced by a smooth function which has period `1` in `s` at all times and
agrees with `f` at the times at which `f` is periodic.  Only the values of `f` at the parameters
of the interval `(-1, 2)` are used.

## Main results

* `PeriodicExtension.exists_contDiff_periodic`: the statement.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace PeriodicExtension

/-- A smooth weight of period `1` on the line, equal to `0` near the half-integers and to `1`
near the integers. -/
def weight (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * Real.cos (2 * Real.pi * s) + 1 / 2)

/-- The weight is smooth. -/
theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      contDiff_const)

/-- The weight has period `1`. -/
theorem weight_add_one (s : ℝ) : weight (s + 1) = weight s := by
  unfold weight
  rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- The weight vanishes where the cosine is at most `-1 / 4`. -/
theorem weight_eq_zero {s : ℝ} (h : Real.cos (2 * Real.pi * s) ≤ -1 / 4) : weight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The weight is `1` where the cosine is at least `1 / 4`. -/
theorem weight_eq_one {s : ℝ} (h : 1 / 4 ≤ Real.cos (2 * Real.pi * s)) : weight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- An integer at distance less than `1 / 2` from a real number is its rounding. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {m : ℤ} (h : |x - m| < 1 / 2) : round x = m := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- A real number whose cosine of `2π` times it is larger than `-1 / 2` is at distance less than
`1 / 2` from its rounding. -/
theorem abs_sub_round_lt_of_cos {s : ℝ} (h : -1 / 2 < Real.cos (2 * Real.pi * s)) :
    |s - round s| < 1 / 2 := by
  have h1 : |s - round s| ≤ 1 / 2 := abs_sub_round s
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact h2
  · exfalso
    have h3 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (s - round s)) := by
      have e : 2 * Real.pi * s = 2 * Real.pi * (s - round s) + (round s : ℤ) * (2 * Real.pi) := by
        ring
      rw [e, Real.cos_add_int_mul_two_pi]
    have h4 : Real.cos (2 * Real.pi * (s - round s)) = -1 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h2 with h5 | h5
      · rw [h5]
        have e : 2 * Real.pi * (1 / 2) = Real.pi := by ring
        rw [e, Real.cos_pi]
      · rw [h5]
        have e : 2 * Real.pi * (-(1 / 2)) = -Real.pi := by ring
        rw [e, Real.cos_neg, Real.cos_pi]
    rw [h3, h4] at h
    linarith

/-- A real number whose cosine of `2π` times it is smaller than `1 / 2` is, shifted by `1 / 2`,
at distance less than `1 / 2` from its rounding. -/
theorem abs_sub_round_lt_of_cos' {s : ℝ} (h : Real.cos (2 * Real.pi * s) < 1 / 2) :
    |s - 1 / 2 - round (s - 1 / 2)| < 1 / 2 := by
  apply abs_sub_round_lt_of_cos
  have e : 2 * Real.pi * (s - 1 / 2) = 2 * Real.pi * s - Real.pi := by ring
  rw [e, Real.cos_sub_pi]
  linarith

/-- **Periodic extension in the parameter.**  Let `f (u, s)` be smooth at all points with
`-1 < s < 2`.  Then there is a smooth function `g` on the plane which has period `1` in `s` at
all times `u` and agrees with `f` at the times `u` at which `f (u, ·)` has period `1`. -/
theorem exists_contDiff_periodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} (hf : ∀ u s, s ∈ Ioo (-1 : ℝ) 2 → ContDiffAt ℝ ∞ f (u, s)) :
    ∃ g : ℝ × ℝ → V, ContDiff ℝ ∞ g ∧ (∀ u s, g (u, s + 1) = g (u, s)) ∧
      ∀ u, (∀ s, f (u, s + 1) = f (u, s)) → ∀ s, g (u, s) = f (u, s) := by
  refine ⟨fun q => weight q.2 • f (q.1, q.2 - round q.2) +
    (1 - weight q.2) • f (q.1, q.2 - round (q.2 - 1 / 2)), ?_, fun u s => ?_, fun u hu s => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨u₀, s₀⟩
    have hcos : Continuous fun q : ℝ × ℝ => Real.cos (2 * Real.pi * q.2) := by fun_prop
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => weight q.2) (u₀, s₀) :=
      (contDiff_weight.comp contDiff_snd).contDiffAt
    refine ContDiffAt.add ?_ ?_
    · -- the first term
      by_cases hc : Real.cos (2 * Real.pi * s₀) < -1 / 4
      · have hev : (fun q : ℝ × ℝ => weight q.2 • f (q.1, q.2 - round q.2)) =ᶠ[𝓝 (u₀, s₀)]
            fun _ => 0 := by
          filter_upwards [(isOpen_lt hcos continuous_const).mem_nhds hc] with q hq
          rw [weight_eq_zero (le_of_lt hq), zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hc' : -1 / 2 < Real.cos (2 * Real.pi * s₀) := by
          have := not_lt.1 hc
          linarith
        have hlt := abs_sub_round_lt_of_cos hc'
        have hev : (fun q : ℝ × ℝ => weight q.2 • f (q.1, q.2 - round q.2)) =ᶠ[𝓝 (u₀, s₀)]
            fun q => weight q.2 • f (q.1, q.2 - round s₀) := by
          have hopen : IsOpen {q : ℝ × ℝ | |q.2 - round s₀| < 1 / 2} :=
            isOpen_lt (by fun_prop) continuous_const
          filter_upwards [hopen.mem_nhds (show (u₀, s₀) ∈ {q : ℝ × ℝ | |q.2 - round s₀| < 1 / 2}
            from hlt)] with q hq
          rw [round_eq_of_abs_sub_lt hq]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        have hmem : s₀ - round s₀ ∈ Ioo (-1 : ℝ) 2 := by
          rw [abs_lt] at hlt
          constructor <;> linarith [hlt.1, hlt.2]
        have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ((q.1, q.2 - round s₀) : ℝ × ℝ)) (u₀, s₀) :=
          contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
        exact hw.smul ((hf u₀ (s₀ - round s₀) hmem).comp (u₀, s₀) h1)
    · -- the second term
      by_cases hc : 1 / 4 < Real.cos (2 * Real.pi * s₀)
      · have hev : (fun q : ℝ × ℝ => (1 - weight q.2) • f (q.1, q.2 - round (q.2 - 1 / 2)))
            =ᶠ[𝓝 (u₀, s₀)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const hcos).mem_nhds hc] with q hq
          rw [weight_eq_one (le_of_lt hq), sub_self, zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hc' : Real.cos (2 * Real.pi * s₀) < 1 / 2 := by
          have := not_lt.1 hc
          linarith
        have hlt := abs_sub_round_lt_of_cos' hc'
        have hev : (fun q : ℝ × ℝ => (1 - weight q.2) • f (q.1, q.2 - round (q.2 - 1 / 2)))
            =ᶠ[𝓝 (u₀, s₀)]
            fun q => (1 - weight q.2) • f (q.1, q.2 - round (s₀ - 1 / 2)) := by
          have hopen : IsOpen {q : ℝ × ℝ | |q.2 - 1 / 2 - round (s₀ - 1 / 2)| < 1 / 2} :=
            isOpen_lt (by fun_prop) continuous_const
          filter_upwards [hopen.mem_nhds
            (show (u₀, s₀) ∈ {q : ℝ × ℝ | |q.2 - 1 / 2 - round (s₀ - 1 / 2)| < 1 / 2}
              from hlt)] with q hq
          rw [round_eq_of_abs_sub_lt hq]
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        have hmem : s₀ - round (s₀ - 1 / 2) ∈ Ioo (-1 : ℝ) 2 := by
          rw [abs_lt] at hlt
          constructor <;> linarith [hlt.1, hlt.2]
        have h1 : ContDiffAt ℝ ∞
            (fun q : ℝ × ℝ => ((q.1, q.2 - round (s₀ - 1 / 2)) : ℝ × ℝ)) (u₀, s₀) :=
          contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
        exact (contDiffAt_const.sub hw).smul
          ((hf u₀ (s₀ - round (s₀ - 1 / 2)) hmem).comp (u₀, s₀) h1)
  · simp only
    have e1 : s + 1 - round (s + 1) = s - round s := by
      rw [round_add_one]
      push_cast
      ring
    have e2 : s + 1 - round (s + 1 - 1 / 2) = s - round (s - 1 / 2) := by
      have : s + 1 - 1 / 2 = s - 1 / 2 + 1 := by ring
      rw [this, round_add_one]
      push_cast
      ring
    rw [weight_add_one, e1, e2]
  · have hint : ∀ (m : ℤ) (s : ℝ), f (u, s - m) = f (u, s) := by
      intro m s
      have hper : Function.Periodic (fun s => f (u, s)) 1 := hu
      have := hper.sub_int_mul_eq (x := s) m
      simpa using this
    simp only
    rw [hint, hint, ← add_smul]
    simp

end PeriodicExtension
