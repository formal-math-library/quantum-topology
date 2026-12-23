/-
The weight of the spectral flow given by an infinite product.
-/
import Canon.Lemmas.Analysis.StretchedExpWeight
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The product weight of the spectral flow

For positive steps `a n` of sum `γ / 2` the product of the functions `(sin (a n t) / (a n t)) ^ 2`
is even, nonnegative and integrable, and divided by its integral it is a weight of the spectral
flow at the gap `γ`: the band is `[-γ, γ]` for the Fourier integral against `exp (-i ω t)`, without
a factor `2 π`.
-/

open MeasureTheory Filter Set Real
open scoped Topology

namespace Checks.SpectralWeight

/-- The product of the functions `(sin (a n t) / (a n t)) ^ 2`. -/
noncomputable def sincProduct (a : ℕ → ℝ) (t : ℝ) : ℝ := ∏' n, sinc (a n * t) ^ 2

/-- Near zero the function `sin x / x` is close to one: the difference is at most `2 |x|`. -/
theorem one_sub_sinc_le (x : ℝ) : 1 - sinc x ≤ 2 * |x| := by
  rcases le_or_gt 1 |x| with h | h
  · linarith [neg_one_le_sinc x]
  · have key : ∀ y : ℝ, 0 < y → y < 1 → 1 - sinc y ≤ 2 * y := fun y hy hy1 => by
      have hs := sin_gt_sub_cube hy
      rw [sinc_of_ne_zero hy.ne', sub_le_comm, le_div_iff₀ hy]
      nlinarith [mul_pos hy hy, mul_pos (mul_pos hy hy) hy,
        mul_pos (mul_pos hy hy) (sub_pos.2 hy1)]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [abs_of_neg hx] at h ⊢
      simpa using key (-x) (by linarith) h
    · simp
    · rw [abs_of_pos hx] at h ⊢
      exact key x hx h

/-- The square of `sin x / x` is at most one. -/
theorem sinc_sq_le_one (x : ℝ) : sinc x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)

/-- The square of `sin x / x` differs from one by at most `4 |x|`. -/
theorem one_sub_sinc_sq_le (x : ℝ) : 1 - sinc x ^ 2 ≤ 4 * |x| := by
  nlinarith [one_sub_sinc_le x, sinc_le_one x, neg_one_le_sinc x]

/-- The square of `sin (b t) / (b t)` is integrable over the line for `b > 0`. -/
theorem integrable_sinc_sq {b : ℝ} (hb : 0 < b) : Integrable fun t => sinc (b * t) ^ 2 := by
  have h : Integrable fun t : ℝ => 2 * (1 + (b * t) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hb.ne').const_mul 2
  refine h.mono' ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow
    2).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 := sinc_sq_le_one (b * t)
  have h2 : sinc (b * t) ^ 2 * (b * t) ^ 2 ≤ 1 := by
    rcases eq_or_ne (b * t) 0 with h0 | h0
    · simp [h0]
    · rw [← mul_pow, sinc_of_ne_zero h0, div_mul_cancel₀ _ h0, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  linarith

variable {a : ℕ → ℝ} {γ : ℝ}

/-- For positive steps with a finite sum the finite products converge to the infinite product at
every point. -/
theorem tendsto_sincProduct (ha : ∀ n, 0 < a n) (hs : Summable a) (t : ℝ) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2) atTop (𝓝 (sincProduct a t)) := by
  have h : Multipliable fun n => 1 + (sinc (a n * t) ^ 2 - 1) :=
    Real.multipliable_one_add_of_summable <|
      (hs.mul_right (4 * |t|)).of_norm_bounded fun n => by
        rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.2 (sinc_sq_le_one _))]
        refine (one_sub_sinc_sq_le _).trans_eq ?_
        rw [abs_mul, abs_of_pos (ha n)]
        ring
  simp only [add_sub_cancel] at h
  exact h.hasProd.tendsto_prod_nat

/-- A finite product of the squares is at most its first factor. -/
theorem prod_le_first (a : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    ∏ n ∈ Finset.range (N + 1), sinc (a n * t) ^ 2 ≤ sinc (a 0 * t) ^ 2 := by
  rw [Finset.prod_range_succ']
  exact mul_le_of_le_one_left (sq_nonneg _)
    (Finset.prod_le_one (fun n _ => sq_nonneg _) fun n _ => sinc_sq_le_one _)

/-- The product weight is nowhere negative. -/
theorem sincProduct_nonneg (ha : ∀ n, 0 < a n) (hs : Summable a) (t : ℝ) : 0 ≤ sincProduct a t :=
  ge_of_tendsto' (tendsto_sincProduct ha hs t) fun _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- The product weight is at most its first factor. -/
theorem sincProduct_le (ha : ∀ n, 0 < a n) (hs : Summable a) (t : ℝ) :
    sincProduct a t ≤ sinc (a 0 * t) ^ 2 :=
  le_of_tendsto' ((tendsto_sincProduct ha hs t).comp (tendsto_add_atTop_nat 1)) fun N =>
    prod_le_first a N t

/-- The product weight is an even function. -/
theorem sincProduct_neg (a : ℕ → ℝ) (t : ℝ) : sincProduct a (-t) = sincProduct a t := by
  simp only [sincProduct, mul_neg, sinc_neg]

/-- The product weight is integrable. -/
theorem integrable_sincProduct (ha : ∀ n, 0 < a n) (hs : Summable a) :
    Integrable (sincProduct a) := by
  have hm : AEStronglyMeasurable (sincProduct a) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (continuous_finsetProd (Finset.range N) fun n _ =>
        (continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable)
      (.of_forall fun t => tendsto_sincProduct ha hs t)
  refine (integrable_sinc_sq (ha 0)).mono' hm (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sincProduct_nonneg ha hs t)]
  exact sincProduct_le ha hs t

/-- Near the origin the product is close to one. -/
theorem one_sub_sincProduct_le (ha : ∀ n, 0 < a n) (hs : Summable a) (t : ℝ) :
    1 - sincProduct a t ≤ 4 * |t| * ∑' n, a n := by
  have hN : ∀ N, 1 - ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 ≤
      4 * |t| * ∑ n ∈ Finset.range N, a n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 := one_sub_sinc_sq_le (a N * t)
      rw [abs_mul, abs_of_pos (ha N)] at h1
      have h2 : ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 ≤ 1 :=
        Finset.prod_le_one (fun n _ => sq_nonneg _) fun n _ => sinc_sq_le_one _
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (sinc_sq_le_one (a N * t)))]
  refine le_of_tendsto' ((tendsto_sincProduct ha hs t).const_sub 1) fun N => (hN N).trans ?_
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun n _ => (ha n).le) (by positivity)

/-- The integral of the product weight is positive. -/
theorem integral_sincProduct_pos (ha : ∀ n, 0 < a n) (hs : Summable a) :
    0 < ∫ t, sincProduct a t := by
  have hS : 0 < ∑' n, a n := hs.tsum_pos (fun n => (ha n).le) 0 (ha 0)
  refine (integral_pos_iff_support_of_nonneg (sincProduct_nonneg ha hs)
    (integrable_sincProduct ha hs)).2 ?_
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 (1 / (4 * ∑' n, a n))) fun t ht => ?_)
  · rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    simpa using hS
  · have h := one_sub_sincProduct_le ha hs t
    rw [abs_of_pos ht.1] at h
    have h2 := (lt_div_iff₀ (by positivity)).1 ht.2
    exact (show 0 < sincProduct a t by nlinarith).ne'

/-- The Fourier integral of the product vanishes outside the band of twice the sum of the steps. -/
theorem integral_sincProduct_mul_exp_eq_zero (ha : ∀ n, 0 < a n) (hs : Summable a) {c : ℝ}
    (hc : 2 * ∑' n, a n ≤ |c|) :
    ∫ t, (sincProduct a t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0 := by
  obtain ⟨g, hcont, -, ⟨G, hG⟩, hmom, hone, hfourier⟩ :=
    exists_even_kernel_fourier_eq_zero one_pos
  have hg : Integrable g := (hmom 0).mono' hcont.aestronglyMeasurable (.of_forall fun u => by simp)
  obtain ⟨u, hu⟩ : ∃ u, g u ≠ 0 := by
    by_contra! h
    simp [funext h] at hone
  set S := ∑' n, a n
  set ε : ℕ → ℝ := fun N => S - ∑ n ∈ Finset.range (N + 1), a n
  have hε : ∀ N, 0 < ε N := fun N => by
    have h1 := hs.sum_le_tsum (Finset.range (N + 2)) fun n _ => (ha n).le
    rw [Finset.sum_range_succ] at h1
    have := ha (N + 1)
    simp only [ε]
    linarith
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub S
    simpa [S, ε] using h
  -- the kernel of band `ε N`
  set f : ℕ → ℝ → ℝ := fun N t => g (u + ε N * t)
  have hfc : ∀ N, Continuous (f N) := fun N => hcont.comp (by fun_prop)
  have hfi : ∀ N, Integrable (f N) := fun N =>
    (hg.comp_add_left u).comp_mul_left' (hε N).ne'
  have hfz : ∀ N (c : ℝ), ε N ≤ |c| →
      ∫ t, (f N t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0 := by
    intro N c hc
    have h1 := hfourier (c / ε N) (by
      rw [abs_div, abs_of_pos (hε N), le_div_iff₀ (hε N), one_mul]; exact hc)
    have h2 := Measure.integral_comp_mul_left (fun s : ℝ =>
      (g (u + s) : ℂ) * Complex.exp ((c / ε N * s : ℝ) * Complex.I)) (ε N)
    have h3 := integral_add_left_eq_self (μ := volume) (fun s : ℝ =>
      (g s : ℂ) * Complex.exp ((c / ε N * (s - u) : ℝ) * Complex.I)) u
    have h4 : ∀ s : ℝ, (g s : ℂ) * Complex.exp ((c / ε N * (s - u) : ℝ) * Complex.I) =
        Complex.exp (-(c / ε N * u : ℝ) * Complex.I) *
          ((g s : ℂ) * Complex.exp ((c / ε N * s : ℝ) * Complex.I)) := fun s => by
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast
      ring_nf
    simp only [add_sub_cancel_left] at h3
    rw [h3, integral_congr_ae (.of_forall h4), integral_const_mul, h1, mul_zero, smul_zero] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [f]
    rw [← mul_assoc, div_mul_cancel₀ _ (hε N).ne']
  have hpc : ∀ N, Continuous fun t => ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 := fun N =>
    continuous_finsetProd _ fun n _ =>
      (continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hp0 : ∀ N t, 0 ≤ ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 := fun N t =>
    Finset.prod_nonneg fun n _ => sq_nonneg _
  have hp1 : ∀ N t, ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 ≤ 1 := fun N t =>
    Finset.prod_le_one (fun n _ => sq_nonneg _) fun n _ => sinc_sq_le_one _
  have hgp : ∀ M N, Integrable fun t => f M t * ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 :=
    fun M N => (hfi M).norm.mono' ((hfc M).mul (hpc N)).aestronglyMeasurable (.of_forall fun t => by
      rw [norm_mul, Real.norm_of_nonneg (hp0 N t)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hp1 N t))
  have hzero : ∀ M N (c : ℝ), ε M + 2 * ∑ n ∈ Finset.range N, a n < |c| →
      ∫ t, ((f M t * ∏ n ∈ Finset.range N, sinc (a n * t) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((c * t : ℝ) * Complex.I) = 0 := by
    intro M N
    induction N with
    | zero => intro c hc; simpa using hfz M c (by simpa using hc.le)
    | succ N ih =>
      intro c hc
      rw [Finset.sum_range_succ] at hc
      have h1 : Integrable fun t =>
          f M t * (∏ n ∈ Finset.range N, sinc (a n * t) ^ 2) * sinc (a N * t) :=
        (hgp M N).norm.mono' ((hgp M N).aestronglyMeasurable.mul
          (continuous_sinc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          (.of_forall fun t => by
            rw [norm_mul _ (sinc _)]
            exact mul_le_of_le_one_right (norm_nonneg _) (abs_sinc_le_one _))
      have h := integral_mul_sinc_mul_exp_eq_zero h1 (ha N)
        (b := ε M + 2 * ∑ n ∈ Finset.range N, a n + a N)
        (fun c hc => integral_mul_sinc_mul_exp_eq_zero (hgp M N) (ha N) ih hc) (c := c)
        (by linarith)
      simpa [Finset.prod_range_succ, pow_two, mul_assoc] using h
  have hlim : Tendsto (fun N => ∫ t,
      ((f N t * ∏ n ∈ Finset.range (N + 1), sinc (a n * t) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((c * t : ℝ) * Complex.I)) atTop
      (𝓝 (∫ t, ((g u * sincProduct a t : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => G * sinc (a 0 * t) ^ 2)
      (fun N => (hgp N (N + 1)).ofReal.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      ((integrable_sinc_sq (ha 0)).const_mul G) (fun N => .of_forall fun t => ?_)
      (.of_forall fun t => ((Complex.continuous_ofReal.tendsto _).comp
        (Tendsto.mul ?_ ((tendsto_sincProduct ha hs t).comp
          (tendsto_add_atTop_nat 1)))).mul_const _)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_mul,
        Real.norm_of_nonneg (hp0 _ t)]
      exact mul_le_mul (hG _) (prod_le_first a N t) (hp0 _ t) ((abs_nonneg _).trans (hG 0))
    · have h := (hcont.tendsto (u + 0 * t)).comp ((hε0.mul_const t).const_add u)
      rw [zero_mul, add_zero] at h
      exact h
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => (hzero N (N + 1) c (by
    have := hε N
    simp only [ε] at this ⊢
    linarith)).symm)
  have h1 : ∀ t : ℝ, ((g u * sincProduct a t : ℝ) : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) =
      (g u : ℂ) * ((sincProduct a t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I)) := fun t => by
    rw [Complex.ofReal_mul, mul_assoc]
  rw [integral_congr_ae (.of_forall h1), integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hu)

/-- For positive steps of sum `γ / 2` the product divided by its integral is a weight of the
spectral flow at the gap `γ`, even and nonnegative. -/
theorem isWeight_sincProduct (ha : ∀ n, 0 < a n) (hs : HasSum a (γ / 2)) :
    Quantum.SpectralFlow.IsWeight γ (fun t => sincProduct a t / ∫ u, sincProduct a u) ∧
      (∀ t, sincProduct a (-t) = sincProduct a t) ∧ ∀ t, 0 ≤ sincProduct a t := by
  refine ⟨⟨(integrable_sincProduct ha hs.summable).div_const _, ?_, fun ω hω => ?_⟩,
    sincProduct_neg a, sincProduct_nonneg ha hs.summable⟩
  · rw [integral_div, div_self (integral_sincProduct_pos ha hs.summable).ne']
  · have h := integral_sincProduct_mul_exp_eq_zero ha hs.summable (c := -ω)
      (by rw [hs.tsum_eq, abs_neg]; linarith)
    simp only [Complex.ofReal_div, div_mul_eq_mul_div]
    rw [integral_div, div_eq_zero_iff]
    refine Or.inl (Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) h)
    simp only
    push_cast
    ring_nf

end Checks.SpectralWeight
