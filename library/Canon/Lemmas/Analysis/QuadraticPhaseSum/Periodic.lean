/-
Leading term of the quadratic phase sum of a periodic function with simple poles.
-/
import Canon.Lemmas.Analysis.QuadraticPhaseSum.Pole
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Quadratic phase sums of periodic functions with simple poles

Let `F` be `N`-periodic with residue `R m` at each integer `m` and Lipschitz after the polar part
is removed, and let `2 c N`, `c N ^ 2` and `b N` be integers.  Then, with `e x = exp (2 π i x)`,

  `r⁻¹ ∑_{n < N r, r ∤ n} e (c n ^ 2 / r + b n) F (n / r)`

differs by `o (1)` from `∑_{m < N} R m e ((c m ^ 2 + b m) r) L (2 c m + b)`, `L` the principal
value of the pole sum.  Only the poles count: the smooth part is killed by the
cancellation in the phase.

## Main results

* `QuadraticPhaseSum.tendsto_inv_mul_sum_lipschitz`: the smooth part.
* `QuadraticPhaseSum.tendsto_inv_mul_sum_periodic_sub`: the leading term.
-/

open Real Finset Filter
open scoped FourierTransform Topology NNReal

namespace QuadraticPhaseSum

/-- A Lipschitz amplitude has a quadratic phase sum that is `o (r)`. -/
theorem tendsto_inv_mul_sum_lipschitz {g : ℝ → ℂ} {b : ℝ} {L : ℝ≥0} (hb : 0 ≤ b)
    (hg : LipschitzOnWith L g (Set.Icc 0 b)) (a : ℝ) {c : ℝ} (hc : c ≠ 0) {T : ℕ → ℕ}
    (hT : ∀ᶠ r in atTop, T r ≤ r ∧ (T r : ℝ) ≤ b * r) :
    Tendsto (fun r : ℕ => (r : ℂ)⁻¹ * ∑ t ∈ range (T r), g ((t + 1 : ℕ) / r) *
        (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hWeyl⟩ := exists_norm_sum_range_shift_le hc
  have hlim := tendsto_sqrt_mul_one_add_log_div.const_mul (C * (‖g 0‖ + L * b + L))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hT, eventually_gt_atTop 0] with r ⟨hTr, hTb⟩ hr
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  obtain h0 | ⟨n, hn⟩ : T r = 0 ∨ ∃ n, T r = n + 1 := by
    rcases T r with _ | n <;> simp
  · have := log_natCast_nonneg r
    rw [h0, range_zero, sum_empty, mul_zero, norm_zero]
    positivity
  rw [hn] at hTr hTb ⊢
  have hmem : ∀ t ≤ n, ((t + 1 : ℕ) : ℝ) / r ∈ Set.Icc 0 b := fun t ht =>
    ⟨by positivity, (div_le_iff₀ hrpos).2 (le_trans (Nat.cast_le.2 (by omega)) hTb)⟩
  have hlast : ‖g ((n + 1 : ℕ) / r)‖ ≤ ‖g 0‖ + L * b := by
    have h := hg.norm_sub_le (hmem n le_rfl) (Set.left_mem_Icc.2 hb)
    rw [sub_zero, Real.norm_of_nonneg (hmem n le_rfl).1] at h
    linarith [norm_le_norm_add_norm_sub' (g ((n + 1 : ℕ) / r)) (g 0),
      mul_le_mul_of_nonneg_left (hmem n le_rfl).2 L.coe_nonneg]
  have hvar : ∀ t ∈ range n, ‖g ((t + 1 + 1 : ℕ) / r) - g ((t + 1 : ℕ) / r)‖ ≤ L / r := by
    intro t ht
    have ht := mem_range.1 ht
    refine (hg.norm_sub_le (hmem _ (by omega)) (hmem _ ht.le)).trans_eq ?_
    rw [← sub_div, norm_div, Real.norm_natCast, Nat.cast_add_one, add_sub_cancel_left, norm_one,
      mul_one_div]
  have hsum := norm_sum_range_smul_le (T := n) (w := fun t => g ((t + 1 : ℕ) / r))
    (z := fun t => (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ))
    (B := C * √(r * (1 + log r))) fun m hm => by
      refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun t _ => ?_))
        (hWeyl a 1 r m hr (by omega))
      push_cast
      ring_nf
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (r : ℝ)⁻¹ * _ ≤ (r : ℝ)⁻¹ * (C * √(r * (1 + log r)) * (‖g 0‖ + L * b + L)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (add_le_add hlast ?_) (by
          have := log_natCast_nonneg r; positivity)
        refine (sum_le_sum hvar).trans ?_
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hrpos, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) L.coe_nonneg
    _ = _ := by ring

variable {F : ℝ → ℂ} {N : ℕ} {b c : ℝ}

/-- The summand is periodic of period `N r` in the integer variable. -/
theorem coe_fourierChar_mul_periodic (hF : Function.Periodic F (N : ℝ))
    (h1 : ∃ k : ℤ, 2 * c * N = k) (h2 : ∃ k : ℤ, c * (N : ℝ) ^ 2 = k)
    (h3 : ∃ k : ℤ, b * N = k) {r : ℕ} (hr : 0 < r) (n : ℤ) :
    (𝐞 (c * (n + N * r : ℝ) ^ 2 / r + b * (n + N * r : ℝ)) : ℂ) * F ((n + N * r : ℝ) / r) =
      (𝐞 (c * (n : ℝ) ^ 2 / r + b * n) : ℂ) * F ((n : ℝ) / r) := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  obtain ⟨j, hj⟩ := h3
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [show (n + N * r : ℝ) / r = n / r + N by field_simp, hF,
    show c * (n + N * r : ℝ) ^ 2 / r + b * (n + N * r : ℝ) =
        c * (n : ℝ) ^ 2 / r + b * n + ((k * n + l * r + j * r : ℤ) : ℝ) by
      push_cast
      rw [← hk, ← hl, ← hj]
      field_simp
      ring,
    coe_fourierChar_add_intCast]

/-- The multiples of `r` cut `[0, N r)` into `N` blocks. -/
theorem sum_filter_not_dvd {M : Type*} [AddCommMonoid M] (f : ℕ → M) {r : ℕ} (hr : 0 < r) (N : ℕ) :
    ∑ n ∈ range (N * r) with ¬ r ∣ n, f n =
      ∑ m ∈ range N, ∑ t ∈ range (r - 1), f (m * r + (t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_filter, Nat.succ_mul, sum_range_add, ← sum_filter, ih, sum_range_succ _ N]
    congr 1
    conv_lhs => rw [show r = r - 1 + 1 by omega, sum_range_succ']
    simp only [show r - 1 + 1 = r by omega, add_zero, dvd_mul_left, not_true_eq_false, if_false]
    refine sum_congr rfl fun t ht => if_pos ?_
    rw [Nat.dvd_add_right (dvd_mul_left r N)]
    exact Nat.not_dvd_of_pos_of_lt t.succ_pos (by have := mem_range.1 ht; omega)

/-- The sum over `[0, N r)` as sums over the two sides of the integers `m < N`. -/
theorem sum_filter_not_dvd_eq_sum_sides {f : ℤ → ℂ} {r : ℕ} (hr : 0 < r) (N : ℕ)
    (hf : ∀ n, f (n + N * r) = f n) :
    ∑ n ∈ range (N * r) with ¬ r ∣ n, f n =
      ∑ m ∈ range N, ((∑ t ∈ range (r / 2), f (m * r + (t + 1 : ℕ))) +
        ∑ t ∈ range (r - 1 - r / 2), f (m * r - (t + 1 : ℕ))) := by
  rw [sum_filter_not_dvd (fun n : ℕ => f n) hr, sum_add_distrib]
  set g : ℕ → ℂ := fun m => ∑ t ∈ range (r - 1 - r / 2), f (m * r - (t + 1 : ℕ)) with hg
  have hwrap : ∑ m ∈ range N, g (m + 1) = ∑ m ∈ range N, g m := by
    have h : g N = g 0 := sum_congr rfl fun t _ => by
      rw [Nat.cast_zero, zero_mul, sub_eq_add_neg, add_comm, hf, zero_sub]
    have := (sum_range_succ' g N).symm.trans (sum_range_succ g N)
    rw [h] at this
    exact add_right_cancel this
  rw [← hwrap, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hrefl : g (m + 1) = ∑ t ∈ range (r - 1 - r / 2),
      f ((m + 1 : ℕ) * r - (r - 1 - r / 2 - 1 - t + 1 : ℕ)) :=
    (sum_range_reflect (fun t => f ((m + 1 : ℕ) * r - (t + 1 : ℕ))) _).symm
  rw [hrefl]
  conv_lhs => rw [show r - 1 = r / 2 + (r - 1 - r / 2) by omega, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t _ => by push_cast; rfl)
    (sum_congr rfl fun t ht => congrArg f ?_)
  have ht := mem_range.1 ht
  push_cast
  rw [show ((r - 1 - r / 2 - 1 - t : ℕ) : ℤ) = (r : ℤ) - 1 - (r / 2 : ℕ) - 1 - t by omega]
  push_cast
  ring

/-- The leading term of the quadratic phase sum of a periodic function with simple poles. -/
theorem tendsto_inv_mul_sum_periodic_sub (hc : c ≠ 0) (hF : Function.Periodic F (N : ℝ))
    (h1 : ∃ k : ℤ, 2 * c * N = k) (h2 : ∃ k : ℤ, c * (N : ℝ) ^ 2 = k)
    (h3 : ∃ k : ℤ, b * N = k)
    {R : ℕ → ℂ} {G : ℕ → ℝ → ℂ} {L : ℝ≥0}
    (hG : ∀ m < N, LipschitzOnWith L (G m) (Set.Icc (-(1 / 2)) (1 / 2)))
    (hFm : ∀ m < N, ∀ u : ℝ, u ≠ 0 → |u| ≤ 1 / 2 → F (m + u) = R m / u + G m u) :
    Tendsto (fun r : ℕ => (r : ℂ)⁻¹ * ∑ n ∈ range (N * r) with ¬ r ∣ n,
        (𝐞 (c * (n : ℝ) ^ 2 / r + b * n) : ℂ) * F (n / r) -
      ∑ m ∈ range N, R m * (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) *
        (Complex.log (1 - (𝐞 (-(2 * c * m + b)) : ℂ)) -
          Complex.log (1 - (𝐞 (2 * c * m + b) : ℂ))))
      atTop (𝓝 0) := by
  set T : ℕ → ℕ := fun r => r / 2 with hTdef
  set S : ℕ → ℕ := fun r => r - 1 - r / 2 with hSdef
  set P : ℝ → (ℕ → ℕ) → ℕ → ℂ := fun a U r => ∑ t ∈ range (U r), (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
    (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)
  set Q : (ℝ → ℂ) → ℝ → (ℕ → ℕ) → ℕ → ℂ := fun g a U r => (r : ℂ)⁻¹ *
    ∑ t ∈ range (U r), g ((t + 1 : ℕ) / r) *
      (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)
  set Lim : ℕ → ℂ := fun m =>
    Complex.log (1 - (𝐞 (-(2 * c * m + b)) : ℂ)) - Complex.log (1 - (𝐞 (2 * c * m + b) : ℂ))
  set D : ℕ → ℕ → ℂ := fun m r => R m * (P (2 * c * m + b) T r - P (-(2 * c * m + b)) S r - Lim m) +
    Q (G m) (2 * c * m + b) T r + Q (fun u => G m (-u)) (-(2 * c * m + b)) S r with hD
  have hhalf : ∀ r : ℕ, ((r / 2 : ℕ) : ℝ) ≤ 1 / 2 * r := fun r => by
    have : ((2 * (r / 2) : ℕ) : ℝ) ≤ r := Nat.cast_le.2 (Nat.mul_div_le r 2)
    push_cast at this
    linarith
  have hD0 : ∀ m < N, Tendsto (D m) atTop (𝓝 0) := by
    intro m hm
    have hS : Tendsto S atTop atTop := tendsto_atTop_atTop.2 fun b =>
      ⟨2 * b + 2, fun r hr => by simp only [hSdef]; omega⟩
    have hP := (tendsto_sum_inv_mul_sub (a := 2 * c * m + b) (T := T) hc hS
      (Eventually.of_forall fun r => by simp only [hSdef, hTdef]; omega)).sub_const (Lim m)
    rw [sub_self] at hP
    have hGT : LipschitzOnWith L (G m) (Set.Icc 0 (1 / 2)) :=
      (hG m hm).mono (Set.Icc_subset_Icc_left (by norm_num))
    have hGS : LipschitzOnWith L (fun u => G m (-u)) (Set.Icc 0 (1 / 2)) := by
      have h := (hG m hm).comp (g := G m) (LipschitzWith.id.neg.lipschitzOnWith (s := Set.Icc
        (0 : ℝ) (1 / 2))) fun u hu => ⟨by simp; linarith [hu.2],
          by simp; linarith [hu.1]⟩
      simpa [Function.comp_def] using h
    have h := ((hP.const_mul (R m)).add
      (tendsto_inv_mul_sum_lipschitz (T := T) (by norm_num) hGT (2 * c * m + b) hc
        (Eventually.of_forall fun r => ⟨Nat.div_le_self r 2, hhalf r⟩))).add
      (tendsto_inv_mul_sum_lipschitz (T := S) (by norm_num) hGS (-(2 * c * m + b)) hc
        (Eventually.of_forall fun r => ⟨by simp only [hSdef]; omega,
          le_trans (Nat.cast_le.2 (show S r ≤ r / 2 by simp only [hSdef]; omega)) (hhalf r)⟩))
    simpa only [hD, mul_zero, add_zero] using h
  have hlim : Tendsto (fun r : ℕ => ∑ m ∈ range N, (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) * D m r)
      atTop (𝓝 0) := by
    rw [← sum_const_zero (s := range N)]
    refine tendsto_finsetSum _ fun m hm => squeeze_zero_norm (fun r => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (hD0 m (mem_range.1 hm)))
    rw [norm_mul, Circle.norm_coe, one_mul]
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hr'' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  set f : ℤ → ℂ := fun n => (𝐞 (c * (n : ℝ) ^ 2 / r + b * n) : ℂ) * F ((n : ℝ) / r) with hf
  have hper : ∀ n, f (n + N * r) = f n := fun n => by
    simp only [hf]
    push_cast
    exact coe_fourierChar_mul_periodic hF h1 h2 h3 hr n
  have hterm : ∀ m < N, ∀ (σ : ℤ) (x : ℕ), σ = 1 ∨ σ = -1 → 0 < x → x ≤ r / 2 →
      (r : ℂ)⁻¹ * f (m * r + σ * x) = (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) *
        ((σ : ℂ) * R m * (((x : ℝ)⁻¹ : ℂ) *
            (𝐞 ((σ : ℝ) * (2 * c * m + b) * x + c * (x : ℝ) ^ 2 / r) : ℂ)) +
          (r : ℂ)⁻¹ * (G m ((σ : ℝ) * (x / r)) *
            (𝐞 ((σ : ℝ) * (2 * c * m + b) * x + c * (x : ℝ) ^ 2 / r) : ℂ))) := by
    intro m hm σ x hσ hx hxT
    have hx' : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
    have hσ' : ((σ : ℝ)) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hu : |(σ : ℝ) * (x / r)| ≤ 1 / 2 := by
      rw [abs_mul, ← sqrt_sq_eq_abs (σ : ℝ), hσ', sqrt_one, one_mul,
        abs_of_nonneg (by positivity), div_le_iff₀ (Nat.cast_pos.2 hr)]
      exact le_trans (Nat.cast_le.2 hxT) (hhalf r)
    have hu0 : (σ : ℝ) * (x / r) ≠ 0 := by
      rcases hσ with rfl | rfl <;> simp [hx.ne', hr.ne']
    simp only [hf]
    push_cast
    rw [show (m * r + σ * x : ℝ) / r = m + σ * (x / r) by field_simp, hFm m hm _ hu0 hu,
      show c * (m * r + σ * x : ℝ) ^ 2 / r + b * (m * r + σ * x : ℝ) =
        (c * (m : ℝ) ^ 2 + b * m) * r + ((σ : ℝ) * (2 * c * m + b) * x + c * (x : ℝ) ^ 2 / r) by
          field_simp
          linear_combination c * (x : ℝ) ^ 2 * hσ',
      coe_fourierChar_add]
    push_cast
    rcases hσ with rfl | rfl <;> · push_cast; field_simp
  beta_reduce
  rw [show (∑ n ∈ range (N * r) with ¬ r ∣ n, (𝐞 (c * (n : ℝ) ^ 2 / r + b * n) : ℂ) * F (n / r)) =
      ∑ n ∈ range (N * r) with ¬ r ∣ n, f n from sum_congr rfl fun n _ => by simp [hf],
    sum_filter_not_dvd_eq_sum_sides hr N hper, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  have hpos : ∀ t ∈ range (T r), (r : ℂ)⁻¹ * f (m * r + (t + 1 : ℕ)) =
      (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) * (R m * ((((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
          (𝐞 ((2 * c * m + b) * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)) +
        (r : ℂ)⁻¹ * (G m ((t + 1 : ℕ) / r) *
          (𝐞 ((2 * c * m + b) * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ))) :=
      fun t ht => by
    simpa using hterm m hm 1 (t + 1) (.inl rfl) t.succ_pos (mem_range.1 ht)
  have hneg : ∀ t ∈ range (S r), (r : ℂ)⁻¹ * f (m * r - (t + 1 : ℕ)) =
      (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) * (-R m * ((((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
          (𝐞 (-(2 * c * m + b) * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)) +
        (r : ℂ)⁻¹ * (G m (-((t + 1 : ℕ) / r)) *
          (𝐞 (-(2 * c * m + b) * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ))) :=
      fun t ht => by
    simpa [sub_eq_add_neg] using hterm m hm (-1) (t + 1) (.inr rfl) t.succ_pos (by
      have := mem_range.1 ht; simp only [hSdef] at this; omega)
  have hA : (r : ℂ)⁻¹ * ∑ t ∈ range (r / 2), f (m * r + (t + 1 : ℕ)) =
      (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) *
        (R m * P (2 * c * m + b) T r + Q (G m) (2 * c * m + b) T r) := by
    rw [mul_sum, sum_congr rfl hpos, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hB : (r : ℂ)⁻¹ * ∑ t ∈ range (r - 1 - r / 2), f (m * r - (t + 1 : ℕ)) =
      (𝐞 ((c * (m : ℝ) ^ 2 + b * m) * r) : ℂ) *
        (-R m * P (-(2 * c * m + b)) S r + Q (fun u => G m (-u)) (-(2 * c * m + b)) S r) := by
    rw [mul_sum, sum_congr rfl hneg, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [mul_add ((r : ℂ)⁻¹), hA, hB]
  simp only [hD, Lim]
  ring

end QuadraticPhaseSum
