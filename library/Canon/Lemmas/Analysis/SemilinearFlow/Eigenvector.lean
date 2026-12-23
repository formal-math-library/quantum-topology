/-
Limits of paths of unit vectors which follow the gradient of a quadratic form.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RayleighQuotient

/-!
# Paths of unit vectors converge to eigenvectors

Let `φ` be a path of unit vectors which follows the downward gradient of the quadratic form of a
diagonal operator, up to an error which decays exponentially.  If the form is bounded below along
the path, then the path converges to an eigenvector.  For near a value of the form its distance from
the value is at most a multiple of the square of the gradient, so the path has finite length.

## Main results

* `SemilinearFlow.mul_inner_sub_le`: the form is controlled by its gradient.
* `SemilinearFlow.exists_tendsto_eigenvector`: the path converges.
-/

open Set MeasureTheory Filter Topology
open FurtherProofs.InstantonKnot (IsDiagonal)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- **The quadratic form is controlled by its gradient** near a value. -/
theorem mul_inner_sub_le {x p : H} (hx : IsDiagonal b lam x p) (hx1 : ‖x‖ = 1) {κ l : ℝ}
    (hκ : ∀ k, lam k ≠ l → κ ≤ |lam k - l|) (h : |⟪x, p⟫ - l| ≤ κ / 2) :
    κ * (⟪x, p⟫ - l) ≤ 4 * ‖p - ⟪x, p⟫ • x‖ ^ 2 := by
  set μ := ⟪x, p⟫
  have h0 : 0 ≤ κ := by linarith [abs_nonneg (μ - l)]
  have h1 := hasSum_le (fun k => ?_) ((b.hasSum_inner_mul_inner x (p - l • x)).mul_left κ)
    ((b.hasSum_inner_mul_inner (p - μ • x) (p - μ • x)).mul_left 4)
  · rwa [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx1, one_pow, mul_one,
      real_inner_self_eq_norm_sq] at h1
  have h2 : κ * (lam k - l) ≤ 4 * (lam k - μ) ^ 2 := by
    obtain hk | hk := eq_or_ne (lam k) l
    · rw [hk, sub_self, mul_zero]
      positivity
    have h3 := hκ k hk
    have h4 := abs_sub_abs_le_abs_sub (lam k - l) (μ - l)
    rw [sub_sub_sub_cancel_right] at h4
    have h5 : |lam k - l| ≤ 2 * |lam k - μ| := by linarith
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [mul_pow, sq_abs (lam k - μ)] at h6
    have h7 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (lam k - l))
    have h8 := mul_le_mul_of_nonneg_left (le_abs_self (lam k - l)) h0
    linarith
  rw [real_inner_comm (b k) x, real_inner_comm (b k) (p - μ • x), inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, hx k]
  linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ⟪b k, x⟫)]

section Path

variable {φ ψ E : ℝ → H} (hψ : Continuous ψ) (hφψ : ∀ t, IsDiagonal b lam (φ t) (ψ t))
  (hφ : ∀ t, ‖φ t‖ = 1) (h : ∀ t, HasDerivAt φ (⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)) t)
  {C δ L : ℝ} (hδ : 0 < δ) (hEt : ∀ t, 0 ≤ t → ‖E t‖ ≤ C * Real.exp (-δ * t))
  (hL : ∀ t, 0 ≤ t → L ≤ ⟪φ t, ψ t⟫)

include hψ hφψ hφ h hδ hEt hL

/-- The form converges. -/
private theorem exists_tendsto_rayleigh : ∃ (l c : ℝ) (m m' : ℝ → ℝ), 0 ≤ c ∧
    (∀ t, m t = ⟪φ t, ψ t⟫ + c * Real.exp (-δ * t) ^ 2) ∧ (∀ t, HasDerivAt m (m' t) t) ∧
      (∀ t, 0 ≤ t → m' t ≤ -‖ψ t - ⟪φ t, ψ t⟫ • φ t‖ ^ 2) ∧ (∀ t, 0 ≤ t → l ≤ m t) ∧
        Tendsto m atTop (𝓝 l) := by
  have h1 := hasDerivAt_rayleigh hψ hφψ hφ h
  have h2 (t : ℝ) : HasDerivAt (fun t => Real.exp (-δ * t) ^ 2)
      (-(2 * δ) * Real.exp (-δ * t) ^ 2) t :=
    ((((hasDerivAt_id t).const_mul (-δ)).exp).pow 2).congr_deriv (by simp only [id]; ring)
  let c : ℝ := C ^ 2 / (2 * δ)
  have hc : 0 ≤ c := by positivity
  have hcδ : c * (2 * δ) = C ^ 2 := div_mul_cancel₀ _ (by positivity)
  let m (t : ℝ) : ℝ := ⟪φ t, ψ t⟫ + c * Real.exp (-δ * t) ^ 2
  let m' (t : ℝ) : ℝ := -2 * ‖ψ t - ⟪φ t, ψ t⟫ • φ t‖ ^ 2 - 2 * ⟪ψ t - ⟪φ t, ψ t⟫ • φ t, E t⟫ +
    c * (-(2 * δ) * Real.exp (-δ * t) ^ 2)
  have hm (t : ℝ) : HasDerivAt m (m' t) t := (h1 t).add ((h2 t).const_mul c)
  have hm' (t : ℝ) (ht : 0 ≤ t) : m' t ≤ -‖ψ t - ⟪φ t, ψ t⟫ • φ t‖ ^ 2 := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hEt t ht) 2
    rw [mul_pow, ← hcδ] at h3
    have h4 := (abs_le.1 (abs_real_inner_le_norm (ψ t - ⟪φ t, ψ t⟫ • φ t) (E t))).1
    simp only [m']
    linarith [sq_nonneg (‖ψ t - ⟪φ t, ψ t⟫ • φ t‖ - ‖E t‖)]
  have h3 : AntitoneOn m (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hm t).continuousAt.continuousWithinAt)
    (fun t _ => (hm t).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [(hm t).deriv]
      exact (hm' t (interior_subset ht)).trans (neg_nonpos.2 (sq_nonneg _))
  have h4 : Antitone fun t => m (max t 0) := fun s t hst =>
    h3 (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have h5 : BddBelow (range fun t => m (max t 0)) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hL _ (le_max_right t 0)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨⨅ t, m (max t 0), c, m, m', hc, fun _ => rfl, hm, hm', fun t ht => ?_,
    (tendsto_atTop_ciInf h4 h5).congr' ?_⟩
  · simpa only [max_eq_left ht] using ciInf_le h5 t
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]

/-- The path has finite length. -/
private theorem exists_integrableOn (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hE : Continuous E) : ∃ l T : ℝ, Tendsto (fun t => ⟪φ t, ψ t⟫) atTop (𝓝 l) ∧
      IntegrableOn (fun t => ⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)) (Ioi T) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (h t).continuousAt
  have h0 := exists_tendsto_rayleigh hψ hφψ hφ h hδ hEt hL
  obtain ⟨l, c, m, m', hc, hmμ, hm, hm', hlm, hml⟩ := h0
  set μ : ℝ → ℝ := fun t => ⟪φ t, ψ t⟫
  let a (t : ℝ) : ℝ := Real.exp (-δ * t)
  have ha (t : ℝ) : HasDerivAt a (-δ * a t) t :=
    ((hasDerivAt_id t).const_mul (-δ)).exp.congr_deriv (by simp only [a, id]; ring)
  have ha0 : Tendsto a atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))
  have hμ : Tendsto μ atTop (𝓝 l) := by
    have h1 := hml.sub ((ha0.pow 2).const_mul c)
    rw [zero_pow two_ne_zero, mul_zero, sub_zero] at h1
    exact h1.congr fun t => by rw [hmμ, add_sub_cancel_right]
  obtain ⟨κ, hκ, hκl⟩ := exists_le_abs_sub hfin l
  have h1 : ∀ᶠ t in atTop, |μ t - l| ≤ κ / 2 := by
    have h2 := (hμ.sub_const l).abs
    rw [sub_self, abs_zero] at h2
    exact h2.eventually_le_const (half_pos hκ)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 0))
  refine ⟨l, T, hμ, ?_⟩
  let B : ℝ := 4 / κ + (c + 1) / (2 * δ)
  have hB : 0 < B := by positivity
  let w (t : ℝ) : ℝ := m t - l + a t ^ 2
  let w' (t : ℝ) : ℝ := m' t + 2 * a t ^ 1 * (-δ * a t)
  let Y (t : ℝ) : ℝ := ‖ψ t - μ t • φ t‖ ^ 2 + 2 * δ * a t ^ 2
  have hw (t : ℝ) : HasDerivAt w (w' t) t := ((hm t).sub_const l).add ((ha t).pow 2)
  have hw0 (t : ℝ) (ht : T ≤ t) : 0 < w t := by
    have h2 := hlm t (hT t ht).2
    have h3 : 0 < a t := Real.exp_pos _
    have h4 : 0 < a t ^ 2 := by positivity
    simp only [w]
    linarith
  have hwY (t : ℝ) (ht : T ≤ t) : w t ≤ B * Y t := by
    have h2 := mul_inner_sub_le (hφψ t) (hφ t) hκl (hT t ht).1
    have h3 : μ t - l ≤ 4 / κ * ‖ψ t - μ t • φ t‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      linarith
    have h4 : (c + 1) * a t ^ 2 = (c + 1) / (2 * δ) * (2 * δ * a t ^ 2) := by
      field_simp
    have h5 : 0 ≤ 4 / κ * (2 * δ * a t ^ 2) := by positivity
    have h6 : 0 ≤ (c + 1) / (2 * δ) * ‖ψ t - μ t • φ t‖ ^ 2 := by positivity
    simp only [w, hmμ, B, Y]
    linarith
  have hw' (t : ℝ) (ht : T ≤ t) : w' t ≤ -Y t := by
    have h2 := hm' t (hT t ht).2
    simp only [w', Y]
    linarith
  let Z (t : ℝ) : ℝ := 2 * √(B * w t) + 2 * C / δ * a t
  let Z' (t : ℝ) : ℝ := 2 * (B * w' t / (2 * √(B * w t))) + 2 * C / δ * (-δ * a t)
  have hZ (t : ℝ) (ht : T ≤ t) : HasDerivAt Z (Z' t) t :=
    ((((hw t).const_mul B).sqrt (mul_pos hB (hw0 t ht)).ne').const_mul 2).add ((ha t).const_mul _)
  have hZ0 : Tendsto Z atTop (𝓝 0) := by
    have h2 := ((hml.sub_const l).add (ha0.pow 2)).const_mul B
    have h3 := (h2.sqrt.const_mul 2).add (ha0.const_mul (2 * C / δ))
    simpa using h3
  have hn (t : ℝ) (ht : T ≤ t) : ‖⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)‖ ≤ -Z' t := by
    have h2 : ⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t) =
        ⟪φ t, E t⟫ • φ t - (ψ t - μ t • φ t) - E t := by
      rw [inner_add_right, add_smul]
      abel
    have h3 : ‖⟪φ t, E t⟫ • φ t‖ ≤ ‖E t‖ := by
      rw [norm_smul, hφ, mul_one]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hφ, one_mul])
    have h4 := (norm_sub_le (⟪φ t, E t⟫ • φ t - (ψ t - μ t • φ t)) (E t)).trans
      (add_le_add_left (norm_sub_le _ _) _)
    have h5 : 0 < √(B * w t) := Real.sqrt_pos.2 (mul_pos hB (hw0 t ht))
    have hY : 0 ≤ Y t := by positivity
    have h6 : ‖ψ t - μ t • φ t‖ * √(B * w t) ≤ B * Y t := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
        Real.sq_sqrt (mul_pos hB (hw0 t ht)).le]
      have h7 : ‖ψ t - μ t • φ t‖ ^ 2 ≤ Y t := le_add_of_nonneg_right (by positivity)
      refine (mul_le_mul h7 (mul_le_mul_of_nonneg_left (hwY t ht) hB.le)
        (mul_pos hB (hw0 t ht)).le hY).trans_eq (by ring)
    have h7 : ‖ψ t - μ t • φ t‖ ≤ -(2 * (B * w' t / (2 * √(B * w t)))) := by
      rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, ← neg_div, le_div_iff₀ h5]
      linarith [mul_le_mul_of_nonneg_left (hw' t ht) hB.le]
    have h8 : 2 * C / δ * (-δ * a t) = -2 * (C * a t) := by
      field_simp
    rw [h2]
    simp only [Z', h8]
    linarith [hEt t (hT t ht).2]
  have h2 := integrableOn_Ioi_deriv_of_nonpos' hZ
    (fun t ht => neg_nonneg.1 ((norm_nonneg _).trans (hn t (le_of_lt ht)))) hZ0
  have h3 : Continuous fun t => ⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t) := by fun_prop
  exact h2.neg.mono' h3.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hn t (le_of_lt ht))

end Path

/-- **Paths of unit vectors converge to eigenvectors**. -/
theorem exists_tendsto_eigenvector [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {φ ψ E : ℝ → H} (hE : Continuous E)
    (hψ : Differentiable ℝ ψ) (hφψ : ∀ t, IsDiagonal b lam (φ t) (ψ t)) (hφ : ∀ t, ‖φ t‖ = 1)
    (h : ∀ t, HasDerivAt φ (⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)) t) {C δ L : ℝ} (hδ : 0 < δ)
    (hEt : ∀ t, 0 ≤ t → ‖E t‖ ≤ C * Real.exp (-δ * t)) (hL : ∀ t, 0 ≤ t → L ≤ ⟪φ t, ψ t⟫) :
    ∃ (x : H) (l : ℝ), ‖x‖ = 1 ∧ IsDiagonal b lam x (l • x) ∧ Tendsto φ atTop (𝓝 x) ∧
      Tendsto (fun t => ⟪φ t, ψ t⟫) atTop (𝓝 l) := by
  obtain ⟨l, T, hl, hi⟩ := exists_integrableOn hψ.continuous hφψ hφ h hδ hEt hL hfin hE
  have h1 := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => h t) hi
  set x := limUnder atTop φ
  refine ⟨x, l, tendsto_nhds_unique h1.norm (by simp only [hφ, tendsto_const_nhds_iff]),
    fun k => ?_, h1, hl⟩
  have h2 : Tendsto E atTop (𝓝 0) := by
    have h3 := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    rw [mul_zero] at h3
    exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono hEt) h3
  have hk {f : ℝ → H} {y : H} (hf : Tendsto f atTop (𝓝 y)) :
      Tendsto (fun t => ⟪b k, f t⟫) atTop (𝓝 ⟪b k, y⟫) := tendsto_const_nhds.inner hf
  have h3 : Tendsto (fun t => ⟪b k, ⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)⟫) atTop
      (𝓝 (l * ⟪b k, x⟫ - lam k * ⟪b k, x⟫)) := by
    have h4 := (hl.add (h1.inner (𝕜 := ℝ) h2)).mul (hk h1)
    have h5 := h4.sub (((hk h1).const_mul (lam k)).add (hk h2))
    simpa only [inner_zero_right, add_zero, inner_sub_right, real_inner_smul_right,
      inner_add_right, hφψ _ k] using h5
  have h4 : IntegrableAtFilter (fun t => ⟪b k, ⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)⟫) atTop :=
    ⟨Ioi T, Ioi_mem_atTop T, (innerSL ℝ (b k)).integrable_comp hi⟩
  have h5 := h4.eq_zero_of_tendsto (fun s hs => ?_) h3
  · rw [real_inner_smul_right]
    exact sub_eq_zero.1 h5
  · obtain ⟨r, hr⟩ := mem_atTop_sets.1 hs
    exact top_unique (Real.volume_Ici.ge.trans (measure_mono hr))

end SemilinearFlow
