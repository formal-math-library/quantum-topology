/-
Differential inequalities of the second order on a half line and exponential decay.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Differential inequalities that force exponential decay

These are the one-dimensional steps in the proof that a finite-energy flow line converges
exponentially fast.

## Main results

* `DecayInequality.exists_le_integral_of_cubic`: a non-negative `f` with `f'' ≥ -C (f + f³)` on
  `[t - 1, t + 1]` and small integral there is at `t` at most a multiple of the integral.
* `DecayInequality.le_exp_mul_of_sq_mul_le_deriv2`: a bounded `f` with `f'' ≥ δ² f` decays as
  `exp (-δ t)`.
* `DecayInequality.exists_limit_of_deriv_exp_bound`: a curve whose velocity decays exponentially
  converges at the same rate.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace DecayInequality

/-- If `f'' ≥ -K` on `[a - ρ, a + ρ]`, the integral of `f` there is at least `2 ρ (f a - K ρ²)`. -/
theorem le_integral_of_deriv2_bound {f f' f'' : ℝ → ℝ} {a ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K)
    (hf : ∀ x ∈ Icc (a - ρ) (a + ρ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc (a - ρ) (a + ρ), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Icc (a - ρ) (a + ρ), -K ≤ f'' x) :
    2 * ρ * (f a - K * ρ ^ 2) ≤ ∫ x in (a - ρ)..(a + ρ), f x := by
  set h : ℝ → ℝ := fun x => f x + K / 2 * (x - a) ^ 2 with hh
  have hcf : ContinuousOn f (Icc (a - ρ) (a + ρ)) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Icc (a - ρ) (a + ρ), HasDerivAt h (f' x + K * (x - a)) x := by
    intro x hx
    refine ((hf x hx).fun_add ((((hasDerivAt_id x).sub_const a).fun_pow 2).const_mul (K / 2))).congr_deriv ?_
    simp
    ring
  have hd' : ∀ x ∈ Icc (a - ρ) (a + ρ), HasDerivAt (fun x => f' x + K * (x - a)) (f'' x + K) x := by
    intro x hx
    simpa using (hf' x hx).fun_add (((hasDerivAt_id x).sub_const a).const_mul K)
  have hconv : ConvexOn ℝ (Icc (a - ρ) (a + ρ)) h :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hd' x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by linarith [hb x (interior_subset hx)])
  have hmid : ∀ u ∈ Icc (0 : ℝ) ρ, 2 * f a - K * ρ ^ 2 ≤ f (a - u) + f (a + u) := by
    intro u hu
    have h2 : h ((1 / 2 : ℝ) • (a - u) + (1 / 2 : ℝ) • (a + u)) ≤
        (1 / 2 : ℝ) • h (a - u) + (1 / 2 : ℝ) • h (a + u) :=
      hconv.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        (by norm_num) (by norm_num) (by norm_num)
    have e : (1 / 2 : ℝ) • (a - u) + (1 / 2 : ℝ) • (a + u) = a := by
      simp only [smul_eq_mul]
      ring
    rw [e] at h2
    simp only [hh, smul_eq_mul, sub_self, sub_sub_cancel_left, add_sub_cancel_left] at h2
    have hu2 : u ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
    nlinarith [h2, mul_le_mul_of_nonneg_left hu2 hK]
  have hs1 : IntervalIntegrable f volume (a - ρ) a :=
    (hcf.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hs2 : IntervalIntegrable f volume a (a + ρ) :=
    (hcf.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hg1 : ContinuousOn (fun u => f (a - u)) (Icc 0 ρ) :=
    hcf.comp (by fun_prop) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hg2 : ContinuousOn (fun u => f (a + u)) (Icc 0 ρ) :=
    hcf.comp (by fun_prop) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hint : (∫ x in (a - ρ)..(a + ρ), f x) = ∫ u in (0 : ℝ)..ρ, (f (a - u) + f (a + u)) := by
    rw [intervalIntegral.integral_add (hg1.intervalIntegrable_of_Icc hρ)
        (hg2.intervalIntegrable_of_Icc hρ), intervalIntegral.integral_comp_sub_left f a,
      intervalIntegral.integral_comp_add_left f a, sub_zero, add_zero,
      intervalIntegral.integral_add_adjacent_intervals hs1 hs2]
  calc 2 * ρ * (f a - K * ρ ^ 2) ≤ ρ * (2 * f a - K * ρ ^ 2) := by
        nlinarith [mul_nonneg (mul_nonneg hρ hK) (sq_nonneg ρ)]
    _ = ∫ _ in (0 : ℝ)..ρ, (2 * f a - K * ρ ^ 2) := by
        simp
        ring
    _ ≤ _ := by
        rw [hint]
        exact intervalIntegral.integral_mono_on hρ intervalIntegrable_const
          ((hg1.add hg2).intervalIntegrable_of_Icc hρ) hmid

/-- **Mean value inequality with small integral.**  For every `C` there are `ε` and `K` such that
a non-negative `f` with `f'' ≥ -C (f + f³)` on `[t - 1, t + 1]` and integral at most `ε` there has
`f t` at most `K` times the integral. -/
theorem exists_le_integral_of_cubic {C : ℝ} (hC : 0 < C) :
    ∃ ε > 0, ∃ K > 0, ∀ (f f' f'' : ℝ → ℝ) (t : ℝ),
      (∀ x ∈ Icc (t - 1) (t + 1), HasDerivAt f (f' x) x) →
      (∀ x ∈ Icc (t - 1) (t + 1), HasDerivAt f' (f'' x) x) →
      (∀ x ∈ Icc (t - 1) (t + 1), 0 ≤ f x) →
      (∀ x ∈ Icc (t - 1) (t + 1), -C * (f x + f x ^ 3) ≤ f'' x) →
      (∫ x in (t - 1)..(t + 1), f x) ≤ ε →
        f t ≤ K * ∫ x in (t - 1)..(t + 1), f x := by
  set D : ℝ := 4 * Real.sqrt (1 + C) with hD
  have hC1 : 0 < Real.sqrt (1 + C) := Real.sqrt_pos.2 (by linarith)
  have hDpos : 0 < D := by positivity
  refine ⟨1 / (4 * D), by positivity, 8 * D + 4, by positivity, fun f f' f'' t hf hf' h0 hineq
    hsmall => ?_⟩
  set I : Set ℝ := Icc (t - 1) (t + 1) with hI
  set S := ∫ x in (t - 1)..(t + 1), f x with hS
  have hcf : ContinuousOn f I := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  -- the weighted maximum
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : t - 1 ≤ t + 1))
    ((continuousOn_const.sub (continuousOn_id.sub continuousOn_const).abs).mul hcf :
      ContinuousOn (fun x => (1 - |x - t|) * f x) I)
  have hmax' : ∀ x ∈ I, (1 - |x - t|) * f x ≤ (1 - |s - t|) * f s := fun x hx => hmax hx
  set r : ℝ := (1 - |s - t|) / 2 with hr
  set c := f s with hc
  have hc0 : 0 ≤ c := h0 s hs
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg (by linarith) fun x hx => h0 x hx
  have hst : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    linarith
  have hr1 : r ≤ 1 / 2 := by
    rw [hr]
    linarith [abs_nonneg (s - t)]
  have hft : f t ≤ 2 * r * c := by
    have := hmax' t htI
    simp only [sub_self, abs_zero, sub_zero, one_mul] at this
    rw [hr]
    linarith
  rcases eq_or_lt_of_le hr0 with hr00 | hrpos
  · rw [← hr00] at hft
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * D + 4) hS0]
  -- the function is at most `2 c` near the maximum
  have hsub : ∀ x ∈ Icc (s - r) (s + r), x ∈ I ∧ f x ≤ 2 * c := by
    intro x hx
    have h1 : |x - s| ≤ r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : |x - t| ≤ |x - s| + |s - t| := abs_sub_le x s t
    have h3 : |x - t| ≤ 1 - r := by
      rw [hr] at h1 ⊢
      linarith
    have hxI : x ∈ I := by
      have := abs_le.1 (h3.trans (by linarith : 1 - r ≤ (1 : ℝ)))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine ⟨hxI, ?_⟩
    have h4 := hmax' x hxI
    have h5 : r * f x ≤ (1 - |x - t|) * f x :=
      mul_le_mul_of_nonneg_right (by linarith) (h0 x hxI)
    have h6 : r * f x ≤ r * (2 * c) := by
      have : (1 - |s - t|) * c = r * (2 * c) := by rw [hr]; ring
      linarith
    exact le_of_mul_le_mul_left h6 hrpos
  -- the scale on which the inequality does not matter
  set σ : ℝ := 1 / (D * (1 + c)) with hσ
  have hσpos : 0 < σ := by positivity
  set ρ : ℝ := min r σ with hρ
  have hρ0 : 0 ≤ ρ := le_min hr0 hσpos.le
  have hmem : ∀ x ∈ Icc (s - ρ) (s + ρ), x ∈ I ∧ f x ≤ 2 * c := fun x hx =>
    hsub x ⟨by linarith [hx.1, min_le_left r σ], by linarith [hx.2, min_le_left r σ]⟩
  have hlow : ∀ x ∈ Icc (s - ρ) (s + ρ), -(8 * C * c * (1 + c) ^ 2) ≤ f'' x := by
    intro x hx
    obtain ⟨hxI, hxc⟩ := hmem x hx
    have h1 := hineq x hxI
    have h2 : f x ^ 3 ≤ (2 * c) ^ 3 := pow_le_pow_left₀ (h0 x hxI) hxc 3
    have h4 : f x + f x ^ 3 ≤ 8 * (c * (1 + c) ^ 2) := by
      have h5 : c * (1 + c) ^ 2 = c + 2 * (c * c) + c ^ 3 := by ring
      nlinarith [h5, mul_nonneg hc0 hc0]
    nlinarith [mul_le_mul_of_nonneg_left h4 hC.le]
  have hkey := le_integral_of_deriv2_bound hρ0 (by positivity)
    (fun x hx => hf x (hmem x hx).1) (fun x hx => hf' x (hmem x hx).1) hlow
  have hle : (∫ x in (s - ρ)..(s + ρ), f x) ≤ S := by
    refine intervalIntegral.integral_mono_interval ?_ (by linarith) ?_ ?_
      (hcf.intervalIntegrable_of_Icc (by linarith))
    · exact (hmem _ (left_mem_Icc.2 (by linarith))).1.1
    · exact (hmem _ (right_mem_Icc.2 (by linarith))).1.2
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => h0 x (Ioc_subset_Icc_self hx)
  have hρc : ρ * c ≤ S := by
    have hσ2 : ρ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hρ0 (min_le_right _ _) 2
    have h1 : 8 * C * c * (1 + c) ^ 2 * σ ^ 2 ≤ c / 2 := by
      have e : 8 * C * c * (1 + c) ^ 2 * σ ^ 2 = c / 2 * (C / (1 + C)) := by
        rw [hσ, hD]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
        ring
      rw [e]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one (by linarith)).2 (by linarith))
    have h2 : 8 * C * c * (1 + c) ^ 2 * ρ ^ 2 ≤ c / 2 :=
      (mul_le_mul_of_nonneg_left hσ2 (by positivity)).trans h1
    calc ρ * c = 2 * ρ * (c - c / 2) := by ring
      _ ≤ 2 * ρ * (c - 8 * C * c * (1 + c) ^ 2 * ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := hkey
      _ ≤ S := hle
  rcases le_total r σ with hrσ | hrσ
  · rw [hρ, min_eq_left hrσ] at hρc
    nlinarith [mul_nonneg hDpos.le hS0]
  · rw [hρ, min_eq_right hrσ, hσ, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)] at hρc
    have hSD : S * D ≤ 1 / 4 := by
      calc S * D ≤ 1 / (4 * D) * D := mul_le_mul_of_nonneg_right hsmall hDpos.le
        _ = 1 / 4 := by field_simp
    have hSDc : S * D * c ≤ 1 / 4 * c := mul_le_mul_of_nonneg_right hSD hc0
    nlinarith [mul_le_mul_of_nonneg_right hr1 hc0, mul_nonneg hDpos.le hS0]

/-- **Exponential decay.**  A function bounded above on `[T, ∞)` with `f'' ≥ δ² f` there is at
most `f T * exp (-δ (t - T))`. -/
theorem le_exp_mul_of_sq_mul_le_deriv2 {f f' f'' : ℝ → ℝ} {T δ B : ℝ} (hδ : 0 < δ)
    (hf : ∀ t ≥ T, HasDerivAt f (f' t) t) (hf' : ∀ t ≥ T, HasDerivAt f' (f'' t) t)
    (hineq : ∀ t ≥ T, δ ^ 2 * f t ≤ f'' t) (hB : ∀ t ≥ T, f t ≤ B) :
    ∀ t ≥ T, f t ≤ f T * Real.exp (-δ * (t - T)) := by
  have hexp : ∀ (a t : ℝ), HasDerivAt (fun s => Real.exp (a * (s - T)))
      (Real.exp (a * (t - T)) * a) t := fun a t => by
    simpa using (((hasDerivAt_id t).sub_const T).const_mul a).exp
  set k : ℝ → ℝ := fun t => f' t + δ * f t with hk
  have hke : MonotoneOn (fun t => k t * Real.exp (-δ * (t - T))) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (f' := fun t => (f'' t - δ ^ 2 * f t) * Real.exp (-δ * (t - T))) ?_ ?_ ?_
    · exact fun t ht => ((((hf' t ht).fun_add ((hf t ht).const_mul δ)).mul
        (hexp (-δ) t)).continuousAt).continuousWithinAt
    · intro t ht
      have ht' : T ≤ t := interior_subset (s := Ici T) ht
      refine HasDerivAt.hasDerivWithinAt ((((hf' t ht').fun_add ((hf t ht').const_mul δ)).mul
        (hexp (-δ) t)).congr_deriv ?_)
      ring
    · exact fun t ht => mul_nonneg (by linarith [hineq t (interior_subset (s := Ici T) ht)])
        (Real.exp_pos _).le
  -- the combination cannot become positive
  have hk0 : ∀ t ≥ T, k t ≤ 0 := by
    intro t₁ ht₁
    by_contra hpos
    push Not at hpos
    set k₁ := k t₁ * Real.exp (-δ * (t₁ - T)) with hk₁
    have hk₁pos : 0 < k₁ := mul_pos hpos (Real.exp_pos _)
    have hgrow : MonotoneOn (fun t => f t * Real.exp (δ * (t - T)) -
        k₁ / (2 * δ) * Real.exp (2 * δ * (t - T))) (Ici t₁) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₁)
        (f' := fun t => k t * Real.exp (δ * (t - T)) - k₁ * Real.exp (2 * δ * (t - T))) ?_ ?_ ?_
      · exact fun t ht => ((((hf t (le_trans ht₁ ht)).mul (hexp δ t)).fun_sub
          ((hexp (2 * δ) t).const_mul (k₁ / (2 * δ)))).continuousAt).continuousWithinAt
      · intro t ht
        have ht' : T ≤ t := le_trans ht₁ (interior_subset (s := Ici t₁) ht)
        refine HasDerivAt.hasDerivWithinAt ((((hf t ht').mul (hexp δ t)).fun_sub
          ((hexp (2 * δ) t).const_mul (k₁ / (2 * δ)))).congr_deriv ?_)
        simp only [hk]
        field_simp
      · intro t ht
        have htI : t₁ ≤ t := interior_subset (s := Ici t₁) ht
        have h1 : k₁ ≤ k t * Real.exp (-δ * (t - T)) := hke ht₁ (le_trans ht₁ htI) htI
        have h2 : k t * Real.exp (δ * (t - T)) =
            k t * Real.exp (-δ * (t - T)) * Real.exp (2 * δ * (t - T)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
        rw [h2, ← sub_mul]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
    -- hence `f` grows exponentially
    have hlim : Tendsto (fun t => k₁ / (2 * δ) * Real.exp (δ * (t - T))) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop hδ (tendsto_atTop_add_const_right atTop (-T) tendsto_id)))
    set c₁ := f t₁ * Real.exp (δ * (t₁ - T)) - k₁ / (2 * δ) * Real.exp (2 * δ * (t₁ - T))
    obtain ⟨t, htt₁, htbig⟩ := ((eventually_ge_atTop t₁).and
      (hlim.eventually_ge_atTop (B + |c₁| + 1))).exists
    have h1 : c₁ ≤ _ := hgrow self_mem_Ici htt₁ htt₁
    have h2 : Real.exp (2 * δ * (t - T)) = Real.exp (δ * (t - T)) * Real.exp (δ * (t - T)) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : 1 ≤ Real.exp (δ * (t - T)) := Real.one_le_exp (by nlinarith)
    simp only [h2] at h1
    nlinarith [hB t (le_trans ht₁ htt₁), abs_nonneg c₁, neg_abs_le c₁,
      mul_le_mul_of_nonneg_left h3 (abs_nonneg c₁)]
  intro t ht
  have hanti : AntitoneOn (fun t => f t * Real.exp (δ * (t - T))) (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun t => k t * Real.exp (δ * (t - T))) ?_ ?_ ?_
    · exact fun t ht => ((hf t ht).mul (hexp δ t)).continuousAt.continuousWithinAt
    · intro t ht
      refine HasDerivAt.hasDerivWithinAt
        (((hf t (interior_subset (s := Ici T) ht)).mul (hexp δ t)).congr_deriv ?_)
      simp only [hk]
      ring
    · exact fun t ht => mul_nonpos_of_nonpos_of_nonneg (hk0 t (interior_subset (s := Ici T) ht))
        (Real.exp_pos _).le
  have h1 : f t * Real.exp (δ * (t - T)) ≤ f T * Real.exp (δ * (T - T)) :=
    hanti self_mem_Ici ht ht
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at h1
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Exponentially Cauchy curves.**  A curve whose velocity has norm at most `C exp (-δ t)` on
`[T, ∞)` tends to a limit, at distance at most `C / δ * exp (-δ t)` from it at the time `t`. -/
theorem exists_limit_of_deriv_exp_bound {c c' : ℝ → V} {T δ C : ℝ} (hδ : 0 < δ)
    (hc : ∀ t ≥ T, HasDerivWithinAt c (c' t) (Ici t) t) (hcont : ContinuousOn c (Ici T))
    (hb : ∀ t ≥ T, ‖c' t‖ ≤ C * Real.exp (-δ * t)) :
    ∃ L, Tendsto c atTop (𝓝 L) ∧ ∀ t ≥ T, ‖c t - L‖ ≤ C / δ * Real.exp (-δ * t) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb T le_rfl)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hdiff : ∀ a ≥ T, ∀ b ≥ a, ‖c b - c a‖ ≤ C / δ * Real.exp (-δ * a) := by
    intro a ha b hab
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x => c x - c a)
      (f' := c') (B := fun x => C / δ * (Real.exp (-δ * a) - Real.exp (-δ * x)))
      (B' := fun x => C * Real.exp (-δ * x)) (a := a) (b := b)
      ((hcont.mono fun x hx => le_trans ha hx.1).sub continuousOn_const)
      (fun x hx => (hc x (le_trans ha hx.1)).sub_const (c a))
      (by simp) (fun x => ?_) (fun x hx => hb x (le_trans ha hx.1)) (right_mem_Icc.2 hab)
    · refine h.trans ?_
      have : 0 ≤ C / δ := by positivity
      nlinarith [Real.exp_pos (-δ * b)]
    · have h1 : HasDerivAt (fun y => Real.exp (-δ * y)) (Real.exp (-δ * x) * -δ) x := by
        simpa using ((hasDerivAt_id x).const_mul (-δ)).exp
      refine ((h1.const_sub (Real.exp (-δ * a))).const_mul (C / δ)).congr_deriv ?_
      field_simp
  have hzero : Tendsto (fun a => C / δ * Real.exp (-δ * a)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul (C / δ)
  have hcauchy : Cauchy (map c atTop) := by
    refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
    obtain ⟨a, haT, ha⟩ := ((eventually_ge_atTop T).and
      (hzero.eventually_lt_const (half_pos hε))).exists
    refine ⟨c '' Ici a, image_mem_map (Ici_mem_atTop a), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    calc dist (c x) (c y) ≤ dist (c x) (c a) + dist (c y) (c a) := dist_triangle_right _ _ _
      _ < ε := by
        rw [dist_eq_norm, dist_eq_norm]
        linarith [hdiff a haT x hx, hdiff a haT y hy]
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  refine ⟨L, hL, fun t ht => ?_⟩
  refine le_of_tendsto ((tendsto_const_nhds.sub (show Tendsto c atTop (𝓝 L) from hL)).norm) ?_
  filter_upwards [eventually_ge_atTop t] with x hx
  rw [norm_sub_rev]
  exact hdiff t ht x hx

end DecayInequality
