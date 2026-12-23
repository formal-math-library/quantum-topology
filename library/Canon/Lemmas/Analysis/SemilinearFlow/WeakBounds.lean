/-
Solutions of a linear equation are bounded by weaker norms.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Duhamel

/-!
# Weak bounds give bounds

Let `v' + D v = f` for a diagonal operator `D`, where `f` is bounded by `v`, and let `R` be a
diagonal operator that decreases no faster than a power of the eigenvalues of `D`.  Then `v` at a
time is bounded by `R v` near the time.

## Main result

* `SemilinearFlow.exists_norm_le_of_diagonal`
-/

open Set MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution cut cut_apply sum_inner_sq_le)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {R : H →L[ℝ] H} {ρ : ι → ℝ} (hR : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {c : ℝ}
  {m : ℕ} (hc : 0 < c) (hρ : ∀ k, c ≤ |ρ k| * (1 + |lam k|) ^ m)

include hR hc hρ

/-- The slow coordinates are bounded by the weak norm. -/
private theorem norm_cut_le_of_abs_lt {L : ℝ} (hL : 0 ≤ L) {F : Finset ι}
    (hF : ∀ k ∈ F, |lam k| < L) (x : H) : ‖cut b F x‖ ≤ c⁻¹ * (1 + L) ^ m * ‖R x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [cut_apply, norm_sq_sum_smul, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inner_sq_le (b := b) F (R x)) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [hR, ← mul_pow, ← mul_assoc, mul_pow _ ⟪b k, x⟫]
  refine le_mul_of_one_le_left (sq_nonneg _) ((one_le_sq_iff_one_le_abs _).2 ?_)
  have h0 : 0 ≤ c⁻¹ * (1 + L) ^ m := by positivity
  rw [abs_mul, abs_of_nonneg h0, mul_assoc, inv_mul_eq_div, one_le_div hc, mul_comm]
  refine (hρ k).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact pow_le_pow_left₀ (by positivity) (by linarith [hF k hk]) m

/-- **Weak bounds give bounds** for the solutions of a linear equation. -/
theorem exists_norm_le_of_diagonal (K : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ f v : ℝ → H, Continuous f → Continuous v → IsSolution b lam f v →
      ∀ t A B : ℝ, 0 ≤ B → (∀ s, |s - t| ≤ d → ‖f s‖ ≤ K * ‖v s‖ + B) →
        (∀ s, |s - t| ≤ d → ‖R (v s)‖ ≤ A) → ‖v t‖ ≤ C * (A + B) := by
  -- the coordinates are cut at `a` over the distance from the ends of the window
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧
      2 ^ (m + 1) * (2 * Real.exp (-a / 2) + 2 * d * |K| / a) ≤ 1 / 2 := by
    have h1 : Tendsto (fun a : ℝ => 2 ^ (m + 1) * (2 * Real.exp (-a / 2) + 2 * d * |K| / a)) atTop
        (𝓝 (2 ^ (m + 1) * (2 * 0 + 0))) := by
      refine (((Real.tendsto_exp_atBot.comp ?_).const_mul 2).add
        (tendsto_const_nhds.div_atTop tendsto_id)).const_mul _
      exact tendsto_neg_atTop_atBot.atBot_div_const two_pos
    obtain ⟨a, h2, h3⟩ := ((h1.eventually_le_const (u := 1 / 2) (by norm_num)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨a, h3, h2⟩
  refine ⟨2 * (2 / a * d ^ (m + 2) + c⁻¹ * (d * (d + a) ^ m)) / d ^ (m + 1),
    fun f v hf hv h t A B hB hfB hA => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA t (by simpa using hd.le))
  let g : ℝ → ℝ := fun s => (d - |s - t|) ^ (m + 1) * ‖v s‖
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc (a := t - d) (b := t + d)).exists_isMaxOn
    ⟨t, by constructor <;> linarith⟩ (f := g) (by fun_prop)
  have hmem {s : ℝ} : s ∈ Icc (t - d) (t + d) ↔ |s - t| ≤ d := by
    rw [abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hs₀' := hmem.1 hs₀
  set N := g s₀
  have hN : N ≤ N / 2 + (2 / a * d ^ (m + 2) * B + c⁻¹ * (d * (d + a) ^ m) * A) := by
    obtain h0 | h0 := hs₀'.eq_or_lt
    · have h1 : N = 0 := by simp [N, g, h0]
      rw [h1]
      positivity
    · set r := d - |s₀ - t| with hr
      have hr0 : 0 < r := sub_pos.2 h0
      have hrd : r ≤ d := by linarith [abs_nonneg (s₀ - t)]
      set V := 2 ^ (m + 1) * N / r ^ (m + 1) with hV
      have h1 {s : ℝ} (hs : |s - s₀| ≤ r / 2) : |s - t| ≤ d ∧ ‖v s‖ ≤ V := by
        have h2 : r / 2 ≤ d - |s - t| := by linarith [abs_sub_le s s₀ t]
        have h3 : |s - t| ≤ d := by linarith
        refine ⟨h3, ?_⟩
        have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 (m + 1))
          (norm_nonneg (v s))
        have h5 := h4.trans (hmax (hmem.2 h3))
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hV0 : 0 ≤ V := (norm_nonneg _).trans (h1 (s := s₀) (by
        rw [sub_self, abs_zero]
        positivity)).2
      have h2 := norm_le_window hf h (μ := a / r) (r := r / 2) (t := s₀)
        (C := c⁻¹ * (1 + a / r) ^ m * A) (by positivity) fun F hF =>
          (norm_cut_le_of_abs_lt hR hc hρ (by positivity) hF _).trans
            (mul_le_mul_of_nonneg_left (hA s₀ hs₀') (by positivity))
      have h3 : ∫ s in (s₀ - r / 2)..(s₀ + r / 2), Real.exp (-(a / r) * |s - s₀|) * ‖f s‖ ≤
          2 * r / a * (|K| * V + B) := by
        have h4 := mul_le_mul_of_nonneg_right (integral_exp_neg_mul_abs_le (div_pos ha hr0)
          (half_pos hr0).le s₀) (by positivity : 0 ≤ |K| * V + B)
        rw [← intervalIntegral.integral_mul_const] at h4
        refine (intervalIntegral.integral_mono_on (by linarith)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_).trans
            (h4.trans_eq (by field_simp))
        have h5 := h1 (s := s) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        refine mul_le_mul_of_nonneg_left ((hfB s h5.1).trans (add_le_add_left ?_ _))
          (Real.exp_nonneg _)
        exact (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h5.2 (abs_nonneg K))
      have h4 : Real.exp (-(a / r) * (r / 2)) * (‖v (s₀ - r / 2)‖ + ‖v (s₀ + r / 2)‖) ≤
          Real.exp (-a / 2) * (V + V) := by
        rw [show -(a / r) * (r / 2) = -a / 2 by field_simp]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (h1 (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr0)])).2
          (h1 (by rw [add_sub_cancel_left, abs_of_pos (half_pos hr0)])).2) (Real.exp_nonneg _)
      have h5 : r ^ (m + 1) * V = 2 ^ (m + 1) * N := mul_div_cancel₀ _ (by positivity)
      have h6 : N = r ^ (m + 1) * ‖v s₀‖ := rfl
      have h7 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_left (add_le_add h4 h3) _))
        (show 0 ≤ r ^ (m + 1) by positivity)
      have h8 : r ^ (m + 1) * (c⁻¹ * (1 + a / r) ^ m * A) = c⁻¹ * (r * (r + a) ^ m) * A := by
        have h9 : r + a = r * (1 + a / r) := by field_simp
        rw [h9, mul_pow]
        ring
      have h9 : r ^ (m + 1) * (Real.exp (-a / 2) * (V + V) + 2 * r / a * (|K| * V + B)) =
          2 ^ (m + 1) * (2 * Real.exp (-a / 2) + 2 * r * |K| / a) * N +
            2 / a * r ^ (m + 2) * B := by
        linear_combination (2 * Real.exp (-a / 2) + 2 * r * |K| / a) * h5
      rw [← h6, mul_add, h9, h8] at h7
      have hN0 : 0 ≤ N := by positivity
      have h10 : c⁻¹ * (r * (r + a) ^ m) * A ≤ c⁻¹ * (d * (d + a) ^ m) * A := by gcongr
      have h11 : 2 / a * r ^ (m + 2) * B ≤ 2 / a * d ^ (m + 2) * B := by gcongr
      have h12 : 2 ^ (m + 1) * (2 * Real.exp (-a / 2) + 2 * r * |K| / a) * N ≤ 1 / 2 * N := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ha' hN0)
        gcongr
      linarith
  have h1 : d ^ (m + 1) * ‖v t‖ ≤ N := by
    simpa [g] using hmax (show t ∈ Icc (t - d) (t + d) by constructor <;> linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  refine h1.trans ?_
  have h2 : 0 ≤ 2 / a * d ^ (m + 2) := by positivity
  have h3 : 0 ≤ c⁻¹ * (d * (d + a) ^ m) := by positivity
  nlinarith [mul_nonneg h2 hA0, mul_nonneg h3 hB]

end SemilinearFlow
