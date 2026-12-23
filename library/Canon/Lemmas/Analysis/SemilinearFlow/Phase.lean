/-
An equation for an angle which tends to zero.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An equation for an angle

The direction of a point of the plane which tends to a point of the positive axis can be followed
by an angle which solves a differential equation, and this angle tends to zero.

## Main results

* `SemilinearFlow.tendsto_zero_of_deriv_lt`: functions which decrease unless they are small.
* `SemilinearFlow.exists_phase`: the angle.
-/

open Filter Topology Set
open scoped NNReal

namespace SemilinearFlow

/-- A function which is small at some time and decreases late, as long as it is not large, at a rate
proportional to itself, up to a term which tends to zero. -/
theorem tendsto_zero_of_deriv_lt {f f' r : ℝ → ℝ} {c T : ℝ} (hc : 0 < c) (hf0 : ∀ t, 0 ≤ f t)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hr : Tendsto r atTop (𝓝 0)) (hrT : ∀ t, T ≤ t → r t < c)
    (hfT : f T ≤ 1) (h : ∀ t, T ≤ t → f t ≤ 1 → f' t ≤ r t - c * f t) : Tendsto f atTop (𝓝 0) := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have h1 (t : ℝ) (ht : T ≤ t) : f t ≤ 1 := by
    refine image_le_of_deriv_right_lt_deriv_boundary hcont.continuousOn
      (fun x _ => (hf x).hasDerivWithinAt) hfT (B' := 0) (fun x => hasDerivAt_const x 1)
      (fun x hx hx1 => (h x hx.1 hx1.le).trans_lt ?_) ⟨ht, le_rfl⟩
    rw [hx1, mul_one, Pi.zero_apply, sub_neg]
    exact hrT x hx.1
  refine (Metric.tendsto_atTop).2 fun ε hε => ?_
  obtain ⟨T', hT'⟩ := eventually_atTop.1 ((hr.eventually_lt_const (show 0 < c * (ε / 2) by
    positivity)).and (eventually_ge_atTop T))
  have h2 (t : ℝ) (ht : T' ≤ t) : f t ≤ ε / 2 + Real.exp (-c * (t - T')) := by
    refine image_le_of_deriv_right_lt_deriv_boundary hcont.continuousOn
      (fun x _ => (hf x).hasDerivWithinAt) (B := fun t => ε / 2 + Real.exp (-c * (t - T')))
      (B' := fun t => Real.exp (-c * (t - T')) * -c) ?_ (fun x => ?_)
      (fun x hx hx1 => (h x (hT' x hx.1).2 (h1 x (hT' x hx.1).2)).trans_lt ?_) ⟨ht, le_rfl⟩
    · simp only [sub_self, mul_zero, Real.exp_zero]
      linarith [h1 T' (hT' T' le_rfl).2]
    · simpa using ((((hasDerivAt_id x).sub_const T').const_mul (-c)).exp).const_add (ε / 2)
    · rw [hx1]
      linarith [(hT' x hx.1).1]
  have h3 : Tendsto (fun t => Real.exp (-c * (t - T'))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right _ (-T') tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hc))
  obtain ⟨T'', h4⟩ := eventually_atTop.1 ((h3.eventually_lt_const (half_pos hε)).and
    (eventually_ge_atTop T'))
  refine ⟨T'', fun t ht => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hf0 t)]
  linarith [h2 t (h4 t ht).2, (h4 t ht).1]

/-- **An angle which tends to zero.** -/
theorem exists_phase {a b : ℝ → ℝ} {β M : ℝ} (ha : Continuous a) (hb : Continuous b)
    (haM : ∀ t, |a t| ≤ M) (hbM : ∀ t, |b t| ≤ M) (ha₀ : Tendsto a atTop (𝓝 0))
    (hb₀ : Tendsto b atTop (𝓝 β)) (hβ : 0 < β) : ∃ θ : ℝ → ℝ,
      (∀ t, HasDerivAt θ (-(Real.cos (θ t) * a t + Real.sin (θ t) * b t)) t) ∧
        Tendsto θ atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((ha₀.abs.eventually_lt_const (show |0| < β / 8 by
    simpa using by positivity)).and (hb₀.eventually_const_le (half_lt_self hβ)))
  have hd (t θ : ℝ) : HasDerivAt (fun θ => -(Real.cos θ * a t + Real.sin θ * b t))
      (-(-Real.sin θ * a t + Real.cos θ * b t)) θ :=
    (((Real.hasDerivAt_cos θ).mul_const _).add ((Real.hasDerivAt_sin θ).mul_const _)).neg
  have hM (c s t : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) : ‖-(c * a t + s * b t)‖ ≤ M + M := by
    rw [norm_neg, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (haM t)
    · exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hbM t)
  have hM0 : 0 ≤ M + M := by linarith [(abs_nonneg _).trans (haM 0)]
  obtain ⟨θ, hθT, hθ⟩ := LipschitzFlow.exists_isSol
    (v := fun t θ => -(Real.cos θ * a t + Real.sin θ * b t)) (K := ⟨M + M, hM0⟩)
    (C := ⟨M + M, hM0⟩) (fun t => lipschitzWith_of_nnnorm_deriv_le
      (fun θ => (hd t θ).differentiableAt) fun θ => by
        rw [(hd t θ).deriv]
        exact hM _ _ t (by simpa using Real.abs_sin_le_one θ) (Real.abs_cos_le_one θ))
    (fun θ => by fun_prop)
    (fun t θ => hM _ _ t (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)) T 0
  have hsin (x : ℝ) (hx : |x| ≤ 1) : x ^ 2 / 2 ≤ x * Real.sin x := by
    have h1 (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1) : x ^ 2 / 2 ≤ x * Real.sin x := by
      have h2 := Real.mul_le_sin hx0 (by linarith [Real.two_le_pi])
      have h3 : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ two_pos Real.pi_pos]
        linarith [Real.pi_le_four]
      nlinarith [mul_le_mul_of_nonneg_right h3 hx0]
    obtain h2 | h2 := le_total 0 x
    · exact h1 x h2 (abs_le.1 hx).2
    · simpa using h1 (-x) (neg_nonneg.2 h2) (by linarith [(abs_le.1 hx).1])
  have h1 : Tendsto (fun t => θ t ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_deriv_lt (r := fun t => 2 * |a t|) (c := β / 2) (T := T)
      (by positivity) (fun t => sq_nonneg _) (fun t => (hθ t).pow 2)
      (by simpa using ha₀.abs.const_mul 2) (fun t ht => by linarith [(hT t ht).1]) (by simp [hθT])
      fun t ht h => ?_
    have h2 := hsin _ ((sq_le_one_iff_abs_le_one _).1 h)
    have h3 : |θ t * Real.cos (θ t) * a t| ≤ |a t| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ ((sq_le_one_iff_abs_le_one _).1 h)
        (abs_nonneg _) (Real.abs_cos_le_one _))
    have h4 := mul_le_mul h2 (hT t ht).2 (by positivity)
      ((by positivity : 0 ≤ θ t ^ 2 / 2).trans h2)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith [(abs_le.1 h3).1]
  refine ⟨θ, hθ, (tendsto_zero_iff_abs_tendsto_zero _).2 ?_⟩
  simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using h1.sqrt

end SemilinearFlow
