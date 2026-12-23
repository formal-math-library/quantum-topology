/-
Real cubic polynomials with two different roots.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real cubics with two different roots

* `ComplementaryLemmas.SingularityIndex.exists_two_roots`: a real cubic that goes down through zero has
  two different roots.
* `ComplementaryLemmas.SingularityIndex.eventually_two_roots`: if `t ^ 3 - r t ^ 2 + x t`, with `r > 0`,
  takes the value `v` twice for all `x` near `x₀`, then it takes twice the values a little smaller
  than `v` too.
-/

open Set Filter
open scoped Topology

namespace ComplementaryLemmas.SingularityIndex

/-- Two different roots of a monic cubic determine a third one. -/
theorem exists_third_root {A B C t t' : ℝ} (h : t ≠ t') (ht : t ^ 3 + A * t ^ 2 + B * t + C = 0)
    (ht' : t' ^ 3 + A * t' ^ 2 + B * t' + C = 0) :
    ∃ u, A = -(t + t' + u) ∧ B = t * t' + t * u + t' * u ∧ C = -(t * t' * u) := by
  have h1 : (t - t') * (t ^ 2 + t * t' + t' ^ 2 + A * (t + t') + B) = 0 := by
    linear_combination ht - ht'
  have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h)
  refine ⟨-A - t - t', by ring, by linear_combination h2, ?_⟩
  linear_combination ht - t * h2

/-- A real cubic that is not negative at a point and negative at a larger one has two different
roots. -/
theorem exists_two_roots {A B C X Y : ℝ} (hXY : X < Y) (hX : 0 ≤ X ^ 3 + A * X ^ 2 + B * X + C)
    (hY : Y ^ 3 + A * Y ^ 2 + B * Y + C < 0) :
    ∃ t t', t ≠ t' ∧ t ^ 3 + A * t ^ 2 + B * t + C = 0 ∧ t' ^ 3 + A * t' ^ 2 + B * t' + C = 0 := by
  have hc : Continuous fun t : ℝ => t ^ 3 + A * t ^ 2 + B * t + C := by fun_prop
  -- the cubic is positive at a large point
  set T := |Y| + 1 + |A| + |B| + |C| with hT
  have hA := neg_abs_le A
  have hB := neg_abs_le B
  have hC := neg_abs_le C
  have a0 := abs_nonneg A
  have b0 := abs_nonneg B
  have c0 := abs_nonneg C
  have y0 := abs_nonneg Y
  have hT1 : 1 ≤ T := by linarith
  have hYT : Y ≤ T := (le_abs_self Y).trans (by linarith)
  have hT2 : T ≤ T ^ 2 := le_self_pow₀ hT1 two_ne_zero
  have hpos : 0 ≤ T ^ 3 + A * T ^ 2 + B * T + C := by
    have h0 : 0 ≤ T ^ 2 := sq_nonneg T
    have h1 : T ^ 3 = |Y| * T ^ 2 + T ^ 2 + |A| * T ^ 2 + |B| * T ^ 2 + |C| * T ^ 2 := by
      linear_combination T ^ 2 * hT
    have h2 := mul_le_mul_of_nonneg_right hA h0
    have h3 := mul_le_mul_of_nonneg_right hB (zero_le_one.trans hT1)
    have h4 := mul_le_mul_of_nonneg_left hT2 b0
    have h5 := mul_le_mul_of_nonneg_left (hT1.trans hT2) c0
    linarith [mul_nonneg y0 h0]
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hXY.le hc.continuousOn
    (⟨hY.le, hX⟩ : (0 : ℝ) ∈ Icc _ _)
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hYT hc.continuousOn
    (⟨hY.le, hpos⟩ : (0 : ℝ) ∈ Icc _ _)
  refine ⟨t, u, ?_, ht', hu'⟩
  rintro rfl
  have : t = Y := le_antisymm ht.2 hu.1
  rw [this] at ht'
  exact hY.ne ht'

/-- Between three different roots a monic cubic is first positive and then negative. -/
theorem exists_pos_neg_of_lt {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    ∃ X Y, X < Y ∧ 0 < (X - a) * (X - b) * (X - c) ∧ (Y - a) * (Y - b) * (Y - c) < 0 := by
  refine ⟨(a + b) / 2, (b + c) / 2, by linarith, ?_, ?_⟩
  · have h1 : 0 < (a + b) / 2 - a := by linarith
    have h2 : (a + b) / 2 - b < 0 := by linarith
    have h3 : (a + b) / 2 - c < 0 := by linarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h2) h3
  · have h1 : 0 < (b + c) / 2 - a := by linarith
    have h2 : 0 < (b + c) / 2 - b := by linarith
    have h3 : (b + c) / 2 - c < 0 := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos h1 h2) h3

theorem exists_pos_neg {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ X Y, X < Y ∧ 0 < (X - a) * (X - b) * (X - c) ∧ (Y - a) * (Y - b) * (Y - c) < 0 := by
  have key : ∀ {a b c a' b' c' : ℝ}, (∀ X : ℝ, (X - a) * (X - b) * (X - c) =
      (X - a') * (X - b') * (X - c')) → a' < b' → b' < c' →
      ∃ X Y, X < Y ∧ 0 < (X - a) * (X - b) * (X - c) ∧ (Y - a) * (Y - b) * (Y - c) < 0 := by
    intro a b c a' b' c' h h1 h2
    obtain ⟨X, Y, h3, h4, h5⟩ := exists_pos_neg_of_lt h1 h2
    exact ⟨X, Y, h3, by rwa [h], by rwa [h]⟩
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2 <;>
    rcases hac.lt_or_gt with h3 | h3
  · exact key (fun X => rfl) h1 h2
  · exact absurd (h1.trans h2) h3.not_gt
  · exact key (fun X => by ring) h3 h2
  · exact key (fun X => by ring) h3 h1
  · exact key (fun X => by ring) h1 h3
  · exact key (fun X => by ring) h2 h3
  · exact absurd (h2.trans h1) h3.not_gt
  · exact key (fun X => by ring) h2 h1

/-- Let `r > 0`. If `t ^ 3 - r t ^ 2 + x t` takes the value `v` twice for all `x` near `x₀`, then,
for `x` near `x₀`, it also takes the values a little smaller than `v` twice. -/
theorem eventually_two_roots {r x₀ v : ℝ} (hr : 0 < r)
    (h : ∀ᶠ x in 𝓝 x₀, ∃ t t' : ℝ, t ≠ t' ∧ t ^ 3 + -r * t ^ 2 + x * t + -v = 0 ∧
      t' ^ 3 + -r * t' ^ 2 + x * t' + -v = 0) :
    ∀ᶠ q in 𝓝 (x₀, v), q.2 < v → ∃ t t' : ℝ, t ≠ t' ∧
      t ^ 3 + -r * t ^ 2 + q.1 * t + -q.2 = 0 ∧ t' ^ 3 + -r * t' ^ 2 + q.1 * t' + -q.2 = 0 := by
  obtain ⟨t, t', htt, e1, e2⟩ := h.self_of_nhds
  obtain ⟨u, hA, hB, hC⟩ := exists_third_root htt e1 e2
  have hval : ∀ X : ℝ, X ^ 3 + -r * X ^ 2 + x₀ * X + -v = (X - t) * (X - t') * (X - u) := by
    intro X
    rw [hA, hB, hC]
    ring
  by_cases hu : t ≠ u ∧ t' ≠ u
  · -- three different roots
    obtain ⟨X, Y, hXY, hX, hY⟩ := exists_pos_neg htt hu.2 hu.1
    rw [← hval] at hX hY
    have c1 : Continuous fun q : ℝ × ℝ => X ^ 3 + -r * X ^ 2 + q.1 * X + -q.2 := by fun_prop
    have c2 : Continuous fun q : ℝ × ℝ => Y ^ 3 + -r * Y ^ 2 + q.1 * Y + -q.2 := by fun_prop
    filter_upwards [c1.continuousAt.eventually (lt_mem_nhds hX),
      c2.continuousAt.eventually (gt_mem_nhds hY)] with q h1 h2 _
    exact exists_two_roots hXY h1.le h2
  -- a double root `p` and a simple root `s`
  obtain ⟨p, s, hps, hr', hx, hv⟩ : ∃ p s : ℝ, p ≠ s ∧ r = 2 * p + s ∧ x₀ = p ^ 2 + 2 * p * s ∧
      v = p ^ 2 * s := by
    rcases not_and_or.1 hu with h1 | h1
    · obtain rfl := not_not.1 h1
      exact ⟨t, t', htt, by linarith, by rw [hB]; ring, by linarith⟩
    · obtain rfl := not_not.1 h1
      exact ⟨t', t, htt.symm, by linarith, by rw [hB]; ring, by linarith⟩
  -- the discriminant is not negative near `x₀` and vanishes there
  let Δ : ℝ → ℝ := fun x => r ^ 2 * x ^ 2 - 4 * x ^ 3 - 4 * r ^ 3 * v - 27 * v ^ 2 + 18 * r * x * v
  have h0 : Δ x₀ = 0 := by
    simp only [Δ, hr', hx, hv]
    ring
  have hmin : IsLocalMin Δ x₀ := by
    filter_upwards [h] with x ⟨t, t', htt, e1, e2⟩
    obtain ⟨u, hA, hB, hC⟩ := exists_third_root htt e1 e2
    have : Δ x = ((t - t') * (t' - u) * (u - t)) ^ 2 := by
      have h1 : r = t + t' + u := by linarith
      have h2 : v = t * t' * u := by linarith
      simp only [Δ, h1, h2, hB]
      ring
    rw [h0, this]
    positivity
  have hd : HasDerivAt Δ (2 * r ^ 2 * x₀ - 12 * x₀ ^ 2 + 18 * r * v) x₀ := by
    have h1 := ((((hasDerivAt_pow 2 x₀).const_mul (r ^ 2)).sub
      ((hasDerivAt_pow 3 x₀).const_mul 4)).sub_const (4 * r ^ 3 * v)).sub_const (27 * v ^ 2)
    have h2 := h1.add (((hasDerivAt_id x₀).const_mul (18 * r)).mul_const v)
    refine h2.congr_deriv ?_
    simp
    ring
  have h1 := hmin.hasDerivAt_eq_zero hd
  have h2 : p * (p - s) ^ 3 = 0 := by
    rw [hr', hx, hv] at h1
    linear_combination (-1 / 4) * h1
  have hp : p = 0 := (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 3 (sub_ne_zero.2 hps))
  subst hp
  obtain rfl : x₀ = 0 := by rw [hx]; ring
  obtain rfl : v = 0 := by rw [hv]; ring
  have c2 : Continuous fun q : ℝ × ℝ => (r / 2) ^ 3 + -r * (r / 2) ^ 2 + q.1 * (r / 2) + -q.2 := by
    fun_prop
  have hY : (r / 2) ^ 3 + -r * (r / 2) ^ 2 + ((0 : ℝ), (0 : ℝ)).1 * (r / 2) +
      -((0 : ℝ), (0 : ℝ)).2 < 0 := by
    have : 0 < r ^ 3 := by positivity
    simp
    nlinarith
  filter_upwards [c2.continuousAt.eventually (gt_mem_nhds hY)] with q h1 h2
  exact exists_two_roots (half_pos hr) (by simpa using h2.le) h1

end ComplementaryLemmas.SingularityIndex
