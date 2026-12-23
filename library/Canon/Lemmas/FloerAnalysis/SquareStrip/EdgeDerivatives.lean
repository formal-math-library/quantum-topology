/-
Derivatives in the time behind the edges of a page.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripIntegrals
import Canon.Lemmas.FloerAnalysis.SquareStrip.TimeBounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives in the time behind the edges

Let the walls of a wide strip stand in thin layers and move slowly. Then the operator on the strip
bounds the derivatives of functions in the time. Behind the edges of `[0, 1] × ℝ` the values of the
functions hardly enter this bound.

## Main result

* `FloerAnalysis.exists_stripTest_fderiv_le`
-/

open Complex MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff
open FurtherProofs.InstantonKnot (IsSlowWall wallField)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {α β : ℝ}

/-- A cut-off function that is one off `[0, 1]`. Near the ends it changes on the logarithmic
scale. -/
private theorem exists_edgeCutoff {η : ℝ} (hη : 0 < η) : ∃ L₀ > 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ s, ψ s ∈ Icc 0 1) ∧ (∀ s ∉ Ioo 0 1, ψ s = 1 ∧ deriv ψ s = 0) ∧ ∫ s in 0..1, ψ s ≤ η ∧
      ∀ L ∈ Icc 0 L₀, ∫ s in 0..1, deriv ψ s ^ 2 * (L + min s (1 - s)) ≤ η := by
  obtain ⟨δ, w, hδ, hδσ, hw, hw1, hw2, hw3, hw4⟩ := exists_logCutoff (η := η / 8)
    (σ := min (1 / 2) (η / 2)) (by positivity) (by positivity)
  have hσ1 := min_le_left (1 / 2) (η / 2)
  have hσ2 := min_le_right (1 / 2) (η / 2)
  set σ := min (1 / 2) (η / 2)
  have hσ : 0 < σ := by positivity
  have hwc := hw.continuous
  have hw' : Continuous (deriv w) := hw.continuous_deriv (by simp)
  have hwd (s : ℝ) : HasDerivAt w (deriv w s) s := (hw.differentiable (by simp) s).hasDerivAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hw'.continuousOn
  have hψ (s : ℝ) : HasDerivAt (fun s => w s + w (1 - s)) (deriv w s - deriv w (1 - s)) s :=
    ((hwd s).add ((hwd (1 - s)).comp_const_sub 1 s)).congr_deriv (by ring)
  have h0 (s : ℝ) (hs : s < δ) : deriv w s = 0 := by
    have h1 : w =ᶠ[nhds s] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds hs] with y hy using hw2 y hy.le
    rw [h1.deriv_eq, deriv_const]
  have h1 (s : ℝ) (hs : σ < s) : deriv w s = 0 := by
    have h1 : w =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs] with y hy using hw3 y hy.le
    rw [h1.deriv_eq, deriv_const]
  refine ⟨η / (16 * (M ^ 2 + 1)), by positivity, fun s => w s + w (1 - s),
    hw.add (hw.comp (contDiff_const.sub contDiff_id)), fun s => ?_, fun s hs => ?_, ?_,
    fun L hL => ?_⟩
  · rcases le_total s (1 / 2) with h | h
    · simp only [hw3 (1 - s) (by linarith), add_zero]
      exact hw1 s
    · simp only [hw3 s (by linarith), zero_add]
      exact hw1 _
  · rw [(hψ s).deriv]
    rcases lt_or_ge 0 s with h | h
    · have h2 : 1 ≤ s := not_lt.1 fun h2 => hs ⟨h, h2⟩
      simp [hw3 s (by linarith), hw2 (1 - s) (by linarith), h0 (1 - s) (by linarith),
        h1 s (by linarith)]
    · simp [hw2 s (by linarith), hw3 (1 - s) (by linarith), h0 s (by linarith),
        h1 (1 - s) (by linarith)]
  · have h2 : ∫ s in 0..1, w s ≤ σ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hwc.intervalIntegrable 0 σ)
        (hwc.intervalIntegrable σ 1), intervalIntegral.integral_zero_ae (a := σ)
          (.of_forall fun s hs => hw3 s ?_), add_zero]
      · refine (intervalIntegral.integral_mono_on hσ.le (hwc.intervalIntegrable 0 σ)
          intervalIntegrable_const fun s _ => (hw1 s).2).trans_eq (by simp)
      · rw [uIoc_of_le (by linarith)] at hs
        exact hs.1.le
    have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) w 1
    rw [sub_self, sub_zero] at h3
    have h4 : Continuous fun s => w (1 - s) := by fun_prop
    simp only
    rw [intervalIntegral.integral_add (hwc.intervalIntegrable _ _) (h4.intervalIntegrable _ _), h3]
    linarith
  · simp only [(hψ _).deriv]
    have h2 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ -deriv w s ∧ deriv w s ^ 2 * s ≤ η / 8 * -deriv w s := by
      rcases hs.eq_or_lt with rfl | hs
      · simp [h0 0 hδ]
      · have h3 : deriv w s ≤ 0 := nonpos_of_mul_nonpos_right (hw4 s hs.le).2 hs
        refine ⟨neg_nonneg.2 h3, ?_⟩
        have := mul_le_mul_of_nonneg_right (neg_le.1 (hw4 s hs.le).1) (neg_nonneg.2 h3)
        linarith
    have h3 (s : ℝ) (hs : s ∈ Icc 0 1) : (deriv w s - deriv w (1 - s)) ^ 2 * (L + min s (1 - s)) ≤
        4 * M ^ 2 * L + η / 4 * (-deriv w s - deriv w (1 - s)) := by
      have h4 (s : ℝ) (hs : s ∈ Icc 0 1) : deriv w s ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM s hs) 2
      have hs' : 1 - s ∈ Icc 0 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h5 := mul_le_mul_of_nonneg_right (add_le_add (h4 s hs) (h4 _ hs')) hL.1
      have h6 := mul_le_mul_of_nonneg_left (min_le_left s (1 - s)) (sq_nonneg (deriv w s))
      have h7 := mul_le_mul_of_nonneg_left (min_le_right s (1 - s)) (sq_nonneg (deriv w (1 - s)))
      have h8 := mul_nonneg (sq_nonneg (deriv w s + deriv w (1 - s)))
        (add_nonneg hL.1 (le_min hs.1 hs'.1))
      linarith [(h2 s hs.1).2, (h2 _ hs'.1).2]
    have h4 : ∫ s in 0..1, deriv w s = -1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hwd s)
        (hw'.intervalIntegrable _ _), hw3 1 (by linarith), hw2 0 hδ.le, zero_sub]
    have h5 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (deriv w) 1
    rw [sub_self, sub_zero, h4] at h5
    have hi : Continuous fun s => deriv w (1 - s) := hw'.comp (by fun_prop)
    refine (intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h3).trans ?_
    have hi' : Continuous fun s => -deriv w s := hw'.neg
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (hi'.intervalIntegrable _ _) (hi.intervalIntegrable _ _), intervalIntegral.integral_neg,
      h4, h5]
    have h6 := hL.2
    rw [le_div_iff₀ (by positivity)] at h6
    simp only [sub_zero, one_smul]
    linarith [hL.1]

/-- The cut-off function at one time: the terms that come from the edges and the walls are small. -/
private theorem exists_slice_le (d : ℕ) {K κ η : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ L₀ > 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc 0 1) ∧ (∀ s ∉ Ioo 0 1, ψ s = 1) ∧
      ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m c : Fin d → ℝ →ᵇ ℝ} {q : Fin d → ℝ → ℝ}
        {u T P : ℝ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 →
        β ∈ Icc 1 (1 + L) → (∀ j, IsThinWall K r α β (B j) (m j) (c j)) → (∀ j, Continuous (q j)) →
        (∀ j s, 0 ≤ q j s) → (∀ j, ∀ s ∈ Icc α β, q j s ≤
          κ * (|m j s| + (B j).indicator (fun _ => K / r) s)) → (∀ j, ∀ s ∈ Icc 0 1, q j s = 0) →
        ContDiff ℝ 1 u → Continuous T → Continuous P →
        (∀ s ∈ Icc α β, deriv u s = T s - I • wallMap (fun j => m j s) (fun j => c j s) (u s)) →
        conjVector d (u α) = u α → conjVector d (u β) = u β →
          let H := ∫ s in α..β, (‖P s‖ ^ 2 + ‖T s‖ ^ 2 + ‖u s‖ ^ 2)
          ∫ s in α..β, ∑ j, 2 * (|deriv ψ s| * ‖P s j‖ + ψ s * (q j s * ‖u s j‖)) * |(u s j).im| ≤
            η * H ∧ ∫ s in 0..1, ψ s * ‖u s‖ ^ 2 ≤ η * H := by
  obtain ⟨C, hC, h⟩ := exists_layers_le (d := d) hK
  obtain ⟨L₁, hL₁, ψ, hψ, hψ1, hψ0, hψη, hψL⟩ := exists_edgeCutoff
    (η := min (η ^ 2 / (16 * C)) (η / C)) (by positivity)
  refine ⟨min (min 1 L₁) (η ^ 2 / (32 * κ ^ 2 * C ^ 2)), by positivity, ψ, hψ, hψ1,
    fun s hs => (hψ0 s hs).1, ?_⟩
  intro r L α β B m c q u T P hr hL hα hβ hw hq hq0 hqm hqp hu hT hP hd hua hub H
  simp only [le_min_iff] at hL
  obtain ⟨⟨hL1, hL2⟩, hL3⟩ := hL
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hαβ : α ≤ β := hα.2.trans (zero_le_one.trans hβ.1)
  obtain ⟨-, h1, h2, h3⟩ := h hr hL1 hα hβ hw hu hT hd hua hub
  have h1 := h1 1 (by simp)
  set E := ∫ s in α..β, ‖T s‖ ^ 2 with hE
  set N := ∫ s in α..β, ‖u s‖ ^ 2 with hN
  have huc := hu.continuous
  have hψc := hψ.continuous
  have hψ' := hψ.continuous_deriv (by simp)
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg hαβ fun s _ => sq_nonneg _
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hαβ fun s _ => sq_nonneg _
  have hX0 : 0 ≤ ∫ s in α..β, ‖P s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hαβ fun s _ => sq_nonneg _
  have hH : H = (∫ s in α..β, ‖P s‖ ^ 2) + E + N := by
    rw [hE, hN, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsplit {F : ℝ → ℝ} (hF : Continuous F) : ∫ s in α..β, F s =
      (∫ s in 0..1, F s) + ((∫ s in α..0, F s) + ∫ s in 1..β, F s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable α 1)
      (hF.intervalIntegrable 1 β), ← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable α 0) (hF.intervalIntegrable 0 1)]
    ring
  refine ⟨?_, ?_⟩
  · set δ := η / (8 * κ * C) with hδ
    have hδ0 : 0 < δ := by positivity
    let F (s : ℝ) : ℝ := ∑ j, q j s * (δ * ‖u s j‖ ^ 2 + δ⁻¹ * (u s j).im ^ 2)
    have hF : Continuous F := by fun_prop
    have h4 (s : ℝ) : ∑ j, 2 * (|deriv ψ s| * ‖P s j‖ + ψ s * (q j s * ‖u s j‖)) * |(u s j).im| ≤
        η / 4 * ‖P s‖ ^ 2 + 4 / η * (deriv ψ s ^ 2 * ∑ j, (u s j).im ^ 2) + F s := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h5 : 2 * (|deriv ψ s| * ‖P s j‖) * |(u s j).im| ≤
          η / 4 * ‖P s j‖ ^ 2 + 4 / η * (deriv ψ s ^ 2 * (u s j).im ^ 2) := by
        have h6 := two_mul_le_add_mul_sq (a := ‖P s j‖) (b := |deriv ψ s| * |(u s j).im|)
          (ε := η / 4) (by positivity)
        rw [mul_pow, sq_abs, sq_abs, inv_div] at h6
        linarith
      have h6 : 2 * (ψ s * (q j s * ‖u s j‖)) * |(u s j).im| ≤
          q j s * (δ * ‖u s j‖ ^ 2 + δ⁻¹ * (u s j).im ^ 2) := by
        have h6 := mul_le_mul_of_nonneg_left (two_mul_le_add_mul_sq (a := ‖u s j‖)
          (b := |(u s j).im|) hδ0) (hq0 j s)
        rw [sq_abs] at h6
        have h7 := mul_le_mul_of_nonneg_right (hψ1 s).2
          (mul_nonneg (mul_nonneg (hq0 j s) (norm_nonneg (u s j))) (abs_nonneg (u s j).im))
        linarith
      linarith
    have h5 : ∫ s in α..β, deriv ψ s ^ 2 * ∑ j, (u s j).im ^ 2 ≤ η ^ 2 / 16 * E := by
      have h6 {a b : ℝ} (hab : a ≤ b) (h : b ≤ 0 ∨ 1 ≤ a) :
          ∫ s in a..b, deriv ψ s ^ 2 * ∑ j, (u s j).im ^ 2 = 0 := by
        refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
        rw [uIoc_of_le hab] at hs
        rw [(hψ0 s fun hs' => ?_).2, sq, zero_mul, zero_mul]
        rcases h with h | h
        · linarith [hs.2, hs'.1]
        · linarith [hs.1, hs'.2]
      rw [hsplit (by fun_prop), h6 hα.2 (.inl le_rfl), h6 hβ.1 (.inr le_rfl), add_zero, add_zero]
      calc _ ≤ ∫ s in 0..1, deriv ψ s ^ 2 * (L + min s (1 - s)) * (C * E) :=
            intervalIntegral.integral_mono_on zero_le_one
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => by
                linarith [mul_le_mul_of_nonneg_left (h3 s hs).1 (sq_nonneg (deriv ψ s))]
        _ ≤ η ^ 2 / (16 * C) * (C * E) := by
            rw [intervalIntegral.integral_mul_const]
            exact mul_le_mul_of_nonneg_right ((hψL L ⟨hL0, hL2⟩).trans (min_le_left _ _))
              (by positivity)
        _ = η ^ 2 / 16 * E := by field_simp
    have h6 : ∫ s in α..β, F s ≤
        κ * δ * (C * ((L + 1) * E + 1⁻¹ * N)) + κ * δ⁻¹ * (C * (L * E)) := by
      let w (f : Fin d → ℝ → ℝ) (s : ℝ) : ℝ :=
        ∑ j, (|m j s| + (B j).indicator (fun _ => K / r) s) * f j s ^ 2
      have hw' {f : Fin d → ℝ → ℝ} (hf : ∀ j, Continuous (f j)) (a b : ℝ) :
          IntervalIntegrable (w f) volume a b := by
        simp only [w]
        rw [← Finset.sum_fn]
        exact .sum _ fun j _ => intervalIntegrable_weight (hw j).measurableSet (m j).continuous
          ((hf j).pow 2) a b
      have h7 {a b : ℝ} (hab : a ≤ b) (h : Icc a b ⊆ Icc α β) : ∫ s in a..b, F s ≤
          κ * δ * (∫ s in a..b, w (fun j s => ‖u s j‖) s) +
            κ * δ⁻¹ * ∫ s in a..b, w (fun j s => (u s j).im) s := by
        have h8 := (hw' (f := fun j s => ‖u s j‖) (fun j => by fun_prop) a b).const_mul (κ * δ)
        have h9 := (hw' (f := fun j s => (u s j).im) (fun j => by fun_prop) a b).const_mul (κ * δ⁻¹)
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add h8 h9]
        refine intervalIntegral.integral_mono_on hab (hF.intervalIntegrable _ _) (h8.add h9)
          fun s hs => ?_
        simp only [F, w, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_right (hqm j s (h hs))
          (show 0 ≤ δ * ‖u s j‖ ^ 2 + δ⁻¹ * (u s j).im ^ 2 by positivity)
        linarith
      have h8 : ∫ s in 0..1, F s = 0 := by
        refine intervalIntegral.integral_zero_ae (.of_forall fun s hs => ?_)
        rw [uIoc_of_le zero_le_one] at hs
        simp only [F, hqp _ s ⟨hs.1.le, hs.2⟩, zero_mul, Finset.sum_const_zero]
      rw [hsplit hF, h8, zero_add]
      have h9 := add_le_add (h7 hα.2 (Icc_subset_Icc le_rfl (zero_le_one.trans hβ.1)))
        (h7 hβ.1 (Icc_subset_Icc (hα.2.trans zero_le_one) le_rfl))
      have h10 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ κ * δ by positivity)
      have h11 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ κ * δ⁻¹ by positivity)
      linarith
    have h7 : κ * δ * (C * ((L + 1) * E + 1⁻¹ * N)) + κ * δ⁻¹ * (C * (L * E)) ≤
        η / 2 * E + η / 8 * N := by
      rw [le_div_iff₀ (by positivity)] at hL3
      have h8 : κ * δ * (C * ((L + 1) * E + 1⁻¹ * N)) = η / 8 * ((L + 1) * E + N) := by
        rw [hδ]
        field_simp
      have h9 : κ * δ⁻¹ * (C * (L * E)) = L * (32 * κ ^ 2 * C ^ 2) * (E / (4 * η)) := by
        rw [hδ]
        field_simp
        ring
      have h10 := mul_le_mul_of_nonneg_right hL3 (show 0 ≤ E / (4 * η) by positivity)
      have h11 : η ^ 2 * (E / (4 * η)) = η / 4 * E := by field_simp
      have h12 := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ η / 8 * E by positivity)
      rw [h8, h9]
      linarith
    refine (intervalIntegral.integral_mono_on hαβ (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => h4 s).trans ?_
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hF.intervalIntegrable _ _), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hH]
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 4 / η by positivity)
    have h9 : 4 / η * (η ^ 2 / 16 * E) = η / 4 * E := by
      field_simp
      ring
    have h10 := mul_nonneg hη.le hX0
    have h11 := mul_nonneg hη.le hE0
    have h12 := mul_nonneg hη.le hN0
    linarith
  · have h4 : ∫ s in 0..1, ψ s * ‖u s‖ ^ 2 ≤ ∫ s in 0..1, ψ s * (C * (E + N)) :=
      intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs =>
          mul_le_mul_of_nonneg_left (h3 s hs).2 (hψ1 s).1
    rw [intervalIntegral.integral_mul_const] at h4
    calc _ ≤ η / C * (C * (E + N)) :=
          h4.trans (mul_le_mul_of_nonneg_right (hψη.trans (min_le_right _ _)) (by positivity))
      _ = η * (E + N) := by field_simp
      _ ≤ η * H := by
          gcongr
          linarith

/-- The terms that come from the edges and the walls are small on the whole strip. -/
private theorem exists_strip_le (d : ℕ) {K κ η : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ L₀ > 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, ψ s ∈ Icc 0 1) ∧ (∀ s ∉ Ioo 0 1, ψ s = 1) ∧
      ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
        {a : ℂ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
        (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → IsStripTest α β a →
          let H := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖fderiv ℝ a z I‖ ^ 2 +
            ‖wallField m c (z.re, z.im) (a z) - I • fderiv ℝ a z 1‖ ^ 2 + ‖a z‖ ^ 2)
          ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, 2 * (|deriv ψ z.re| * ‖fderiv ℝ a z I j‖ +
            ψ z.re * ((|m' j (z.re, z.im)| + 2 * |c' j (z.re, z.im)|) * ‖a z j‖)) *
              |(a z j).im| ≤ η * H ∧
            ∫ z in {z : ℂ | z.re ∈ Icc 0 1}, ψ z.re * ‖a z‖ ^ 2 ≤ η * H := by
  obtain ⟨L₀, hL₀, ψ, hψ, hψ1, hψ0, h⟩ := exists_slice_le d hK hκ hη
  refine ⟨L₀, hL₀, ψ, hψ, hψ1, hψ0, fun {r L α β B m m' c c' a} hr hL hα hβ hw ha => ?_⟩
  have hαβ : α ≤ β := hα.2.trans (zero_le_one.trans hβ.1)
  have hac := ha.contDiff.continuous
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc := hψ.continuous
  have hψ' := hψ.continuous_deriv (by simp)
  have hc {F : ℂ → ℝ} (hF0 : ∀ z, a z = 0 → fderiv ℝ a z = 0 → F z = 0) : HasCompactSupport F :=
    .intro ha.hasCompactSupport.isCompact fun z hz => hF0 z
      (image_eq_zero_of_notMem_tsupport hz) (fderiv_of_notMem_tsupport ℝ hz)
  have hs (t : ℝ) : ContDiff ℝ 1 fun s : ℝ => (⟨s, t⟩ : ℂ) := by
    simpa only [mk_eq_add_mul_I, ofRealCLM_apply] using ofRealCLM.contDiff.add contDiff_const
  have hs' (t s : ℝ) : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
    simpa [← mk_eq_add_mul_I] using (hasDerivAt_id s).ofReal_comp.add_const (t * I)
  have h1 (t : ℝ) := h (B := B) (m := fun j => timeSlice (m j) t) (c := fun j => timeSlice (c j) t)
    (q := fun j s => |m' j (s, t)| + 2 * |c' j (s, t)|) (u := fun s => a ⟨s, t⟩)
    (T := fun s => I • (wallField m c (s, t) (a ⟨s, t⟩) - I • fderiv ℝ a ⟨s, t⟩ 1))
    (P := fun s => fderiv ℝ a ⟨s, t⟩ I) hr hL hα hβ (fun j => (hw j).isThinWall t)
    (fun j => by fun_prop) (fun j s => by positivity) (fun j s hs => (hw j).rate hs t)
    (fun j s hs => by
      have h1 := Icc_subset_Icc hα.2 hβ.1 hs
      have h2 := hasDerivAt_const t (0 : ℝ)
      rw [((hw j).hasDerivAt_mass h1 t).unique (h2.congr_of_eventuallyEq
          (.of_forall fun t => (((hw j).isThinWall t).page hs).1)),
        ((hw j).hasDerivAt_shear h1 t).unique (h2.congr_of_eventuallyEq
          (.of_forall fun t => (((hw j).isThinWall t).page hs).2)), abs_zero, mul_zero, add_zero])
    ((ha.contDiff.of_le (by simp)).comp (hs t))
    (by have := (hs t).continuous; fun_prop) ((hd I).comp (hs t).continuous)
    (fun s _ => by
      refine ((ha.contDiff.differentiable (by simp) ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt s
        (hs' t s)).deriv.trans ?_
      rw [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
      exact (add_sub_cancel_left _ _).symm) (ha.left t) (ha.right t)
  intro H
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    refine setIntegral_strip_le (by fun_prop) (hc fun z h1 h2 => by simp [h1]) (by fun_prop)
      (hc fun z h1 h2 => by simp [h1, h2]) fun t => ?_
    have h2 := (h1 t).1
    simp only [norm_smul, norm_I, one_mul] at h2
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hαβ, ← intervalIntegral.integral_of_le hαβ]
    exact h2
  · rw [← integral_const_mul]
    refine setIntegral_strip_le (by fun_prop) (hc fun z h1 h2 => by simp [h1]) (by fun_prop)
      (hc fun z h1 h2 => by simp [h1, h2]) fun t => ?_
    have h2 := (h1 t).2
    simp only [norm_smul, norm_I, one_mul] at h2
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hαβ, ← intervalIntegral.integral_of_le zero_le_one]
    exact h2

/-- The derivative in the time of one component, with a cut-off function `ψ`. -/
private theorem setIntegral_fderiv_I_sq_le (hαβ : α ≤ β) {a : ℂ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (ha0 : ∀ t, (a ⟨α, t⟩).im = 0) (ha1 : ∀ t, (a ⟨β, t⟩).im = 0)
    {m m' c c' : ℂ → ℝ} (hm : Continuous m) (hm' : Continuous m') (hc : Continuous c)
    (hc' : Continuous c')
    (hmd : ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => m ⟨s, t⟩) (m' ⟨s, t⟩) t)
    (hcd : ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => c ⟨s, t⟩) (c' ⟨s, t⟩) t) {τ : ℝ}
    (hτ : τ * τ = 1) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ s, 0 ≤ ψ s) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, ψ z.re * ‖fderiv ℝ a z I‖ ^ 2 ≤
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, (ψ z.re * ‖τ * fderiv ℝ a z I - I * fderiv ℝ a z 1 +
        I * (m z * conj (a z) - 2 * c z * (a z).im)‖ ^ 2 + 2 * (|deriv ψ z.re| * ‖fderiv ℝ a z I‖ +
          ψ z.re * ((|m' z| + 2 * |c' z|) * ‖a z‖)) * |(a z).im|) := by
  have hd (v : ℂ) : ContDiff ℝ 1 fun z => fderiv ℝ a z v :=
    ((ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp)
  have hdc (v : ℂ) : HasCompactSupport fun z => fderiv ℝ a z v := hac.fderiv_apply ℝ v
  have hψr : ContDiff ℝ 1 fun z : ℂ => ψ z.re := (hψ.of_le (by simp)).comp reCLM.contDiff
  have hψc := hψ.continuous
  have hψ' := hψ.continuous_deriv (by simp)
  have hac' := ha.continuous
  have hdc' (v : ℂ) := (hd v).continuous
  set f : ℂ → ℂ := fun z => τ * fderiv ℝ a z I - I * fderiv ℝ a z 1 +
    I * (m z * conj (a z) - 2 * c z * (a z).im) with hf
  have hfc : Continuous f := by fun_prop
  -- functions whose derivatives are integrated
  let G (v : ℂ) (z : ℂ) : ℝ := ψ z.re * ((fderiv ℝ a z v).re * (a z).im)
  have hG (v : ℂ) : ContDiff ℝ 1 (G v) := hψr.mul ((reCLM.contDiff.comp (hd v)).mul
    (imCLM.contDiff.comp (ha.of_le (by simp))))
  have hGc (v : ℂ) : HasCompactSupport (G v) := hac.mono fun z hz hz' => hz (by simp [G, hz'])
  have hGd (v w z : ℂ) : fderiv ℝ (G v) z w = w.re * deriv ψ z.re * ((fderiv ℝ a z v).re *
      (a z).im) + ψ z.re * ((fderiv ℝ (fderiv ℝ a) z w v).re * (a z).im +
        (fderiv ℝ a z v).re * (fderiv ℝ a z w).im) := by
    have h1 := (ha.differentiable (by simp) z).hasFDerivAt
    have h2 := ((hψ.differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
      reCLM.hasFDerivAt)
    have h3 := ((ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
      z).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have h4 : HasFDerivAt (G v) _ z := h2.mul ((reCLM.hasFDerivAt.comp z h3).mul
      (imCLM.hasFDerivAt.comp z h1))
    rw [h4.fderiv]
    simp
    ring
  have hsym (z : ℂ) : fderiv ℝ (fderiv ℝ a) z 1 I = fderiv ℝ (fderiv ℝ a) z I 1 :=
    ((ha.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt (by simp)) 1 I
  have hτ1 : |τ| = 1 := by rcases mul_self_eq_one_iff.1 hτ with rfl | rfl <;> simp
  let F (z : ℂ) : ℝ := ψ z.re * (2 * m z * ((a z).re * (a z).im) - 2 * c z * (a z).im ^ 2)
  let F' (z : ℂ) : ℝ := ψ z.re * (2 * m' z * ((a z).re * (a z).im) - 2 * c' z * (a z).im ^ 2 +
    2 * m z * ((fderiv ℝ a z I).re * (a z).im + (a z).re * (fderiv ℝ a z I).im) -
      4 * c z * ((a z).im * (fderiv ℝ a z I).im))
  have hF : Continuous F := by fun_prop
  have hF' : Continuous F' := by fun_prop
  have hFd (s : ℝ) (hs : s ∈ Icc α β) (t : ℝ) : HasDerivAt (fun t => F ⟨s, t⟩) (F' ⟨s, t⟩) t := by
    have h1 : HasDerivAt (fun t : ℝ => (⟨s, t⟩ : ℂ)) I t := by
      simpa [← mk_eq_add_mul_I] using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
    have h2 := (ha.differentiable (by simp) ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := reCLM.hasFDerivAt.comp_hasDerivAt t h2
    have h4 := imCLM.hasFDerivAt.comp_hasDerivAt t h2
    refine ((((hmd s hs t).const_mul 2).mul (h3.mul h4)).sub
      (((hcd s hs t).const_mul 2).mul (h4.pow 2))).const_mul (ψ s) |>.congr_deriv
        (congrArg (ψ s * ·) ?_)
    simp
    ring
  have hp (z : ℂ) : ψ z.re * ‖fderiv ℝ a z I‖ ^ 2 ≤ ψ z.re * ‖f z‖ ^ 2 +
      2 * (|deriv ψ z.re| * ‖fderiv ℝ a z I‖ + ψ z.re * ((|m' z| + 2 * |c' z|) * ‖a z‖)) *
        |(a z).im| - τ * (2 * fderiv ℝ (G I) z 1 - 2 * fderiv ℝ (G 1) z I + F' z) := by
    obtain ⟨g, hg⟩ : ∃ g, g = -(I * fderiv ℝ a z 1) +
      I * (m z * conj (a z) - 2 * c z * (a z).im) := ⟨_, rfl⟩
    have h1 : ψ z.re * ‖fderiv ℝ a z I‖ ^ 2 = ψ z.re * ‖f z‖ ^ 2 - ψ z.re * ‖g‖ ^ 2 +
        τ * (2 * deriv ψ z.re * ((fderiv ℝ a z I).re * (a z).im)) +
        τ * (ψ z.re * (2 * m' z * ((a z).re * (a z).im) - 2 * c' z * (a z).im ^ 2)) -
          τ * (2 * fderiv ℝ (G I) z 1 - 2 * fderiv ℝ (G 1) z I + F' z) := by
      simp only [← normSq_eq_norm_sq, normSq_apply, hf, hGd, hsym, hg, F']
      simp
      linear_combination (-(ψ z.re * ((fderiv ℝ a z I).re * (fderiv ℝ a z I).re +
        (fderiv ℝ a z I).im * (fderiv ℝ a z I).im))) * hτ
    have h2 (x : ℝ) : τ * x ≤ |x| := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, hτ1, one_mul]
    have h3 := h2 (2 * deriv ψ z.re * ((fderiv ℝ a z I).re * (a z).im))
    have h4 := h2 (ψ z.re * (2 * m' z * ((a z).re * (a z).im) - 2 * c' z * (a z).im ^ 2))
    have h5 : |2 * deriv ψ z.re * ((fderiv ℝ a z I).re * (a z).im)| ≤
        2 * |deriv ψ z.re| * (‖fderiv ℝ a z I‖ * |(a z).im|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      gcongr
      exact abs_re_le_norm _
    have h6 : |ψ z.re * (2 * m' z * ((a z).re * (a z).im) - 2 * c' z * (a z).im ^ 2)| ≤
        ψ z.re * (2 * |m' z| * (‖a z‖ * |(a z).im|) + 2 * |c' z| * (‖a z‖ * |(a z).im|)) := by
      rw [abs_mul, abs_of_nonneg (hψ0 _)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (hψ0 _)
      · rw [abs_mul, abs_mul, abs_mul, abs_two]
        gcongr
        exact abs_re_le_norm _
      · rw [abs_mul, abs_mul, abs_two, abs_pow, sq]
        gcongr
        exact abs_im_le_norm _
    have h7 := mul_nonneg (hψ0 z.re) (sq_nonneg ‖g‖)
    have h8 : 0 ≤ ψ z.re * (2 * |c' z| * (‖a z‖ * |(a z).im|)) :=
      mul_nonneg (hψ0 _) (by positivity)
    linarith
  have hi {F : ℂ → ℝ} (hF : Continuous F) (hF0 : ∀ z, a z = 0 → fderiv ℝ a z = 0 → F z = 0) :
      IntegrableOn F {z : ℂ | z.re ∈ Icc α β} :=
    (hF.integrable_of_hasCompactSupport (.intro hac.isCompact fun z hz => hF0 z
      (image_eq_zero_of_notMem_tsupport hz) (fderiv_of_notMem_tsupport ℝ hz))).integrableOn
  have hi' (v w : ℂ) : IntegrableOn (fun z => fderiv ℝ (G v) z w) {z : ℂ | z.re ∈ Icc α β} :=
    ((((hG v).continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport ((hGc v).fderiv_apply ℝ w)).integrableOn
  have hiF : IntegrableOn F' {z : ℂ | z.re ∈ Icc α β} := hi hF' fun z h1 h2 => by simp [F', h1]
  have h1 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, F' z = 0 :=
    setIntegral_eq_zero_of_hasDerivAt hF (.intro hac.isCompact fun z hz => by
      simp [F, image_eq_zero_of_notMem_tsupport hz]) hF' (.intro hac.isCompact fun z hz => by
        simp [F', image_eq_zero_of_notMem_tsupport hz]) hFd
  have h2 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, fderiv ℝ (G I) z 1 = 0 := by
    rw [setIntegral_fderiv_one hαβ (hG I) (hGc I)]
    simp [G, ha0, ha1]
  have hiR : IntegrableOn (fun z => ψ z.re * ‖f z‖ ^ 2 + 2 * (|deriv ψ z.re| * ‖fderiv ℝ a z I‖ +
      ψ z.re * ((|m' z| + 2 * |c' z|) * ‖a z‖)) * |(a z).im|) {z : ℂ | z.re ∈ Icc α β} :=
    hi (by fun_prop) fun z h1 h2 => by simp [f, h1, h2]
  have hiG := ((hi' I 1).const_mul 2).sub ((hi' 1 I).const_mul 2)
  refine (integral_mono (hi (by fun_prop) fun z h1 h2 => by simp [h2])
    (hiR.sub ((hiG.add hiF).const_mul τ)) hp).trans_eq ?_
  rw [integral_sub' hiR ((hiG.add hiF).const_mul τ), integral_const_mul, integral_add' hiG hiF,
    integral_sub' ((hi' I 1).const_mul 2) ((hi' 1 I).const_mul 2), integral_const_mul,
    integral_const_mul, h1, h2, setIntegral_fderiv_I (hG 1) (hGc 1)]
  simp only [mul_zero, sub_zero, add_zero, hf]

variable {d : ℕ} {a : ℂ → EuclideanSpace ℂ (Fin d)}

/-- The derivative in the time, with a cut-off function `ψ`. -/
private theorem IsStripTest.setIntegral_fderiv_I_sq_le (h : IsStripTest α β a) (hαβ : α ≤ β)
    {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
    (hmd : ∀ j, ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => m j (s, t)) (m' j (s, t)) t)
    (hcd : ∀ j, ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => c j (s, t)) (c' j (s, t)) t) {τ : ℝ}
    (hτ : τ * τ = 1) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ s, 0 ≤ ψ s) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, ψ z.re * ‖fderiv ℝ a z I‖ ^ 2 ≤
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, (ψ z.re * ‖τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 +
        wallField m c (z.re, z.im) (a z)‖ ^ 2 + ∑ j, 2 * (|deriv ψ z.re| * ‖fderiv ℝ a z I j‖ +
          ψ z.re * ((|m' j (z.re, z.im)| + 2 * |c' j (z.re, z.im)|) * ‖a z j‖)) *
            |(a z j).im|) := by
  have h1 (j : Fin d) (z v : ℂ) : fderiv ℝ (fun z => a z j) z v = fderiv ℝ a z v j :=
    congr($((((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp z (h.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv) v)
  have h2 : Continuous fun z : ℂ => (z.re, z.im) := by fun_prop
  have h3 (j : Fin d) := FloerAnalysis.setIntegral_fderiv_I_sq_le hαβ (a := fun z => a z j)
    (((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars
      ℝ).contDiff.comp h.contDiff) (h.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
    (fun t => conj_eq_iff_im.1 congr($(h.left t) j))
    (fun t => conj_eq_iff_im.1 congr($(h.right t) j)) ((m j).continuous.comp h2)
    ((m' j).continuous.comp h2) ((c j).continuous.comp h2) ((c' j).continuous.comp h2) (hmd j)
    (hcd j) hτ hψ hψ0
  have hac := h.contDiff.continuous
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc := hψ.continuous
  have hψ' := hψ.continuous_deriv (by simp)
  have hi {F : ℂ → ℝ} (hF : Continuous F) (hF0 : ∀ z, a z = 0 → fderiv ℝ a z = 0 → F z = 0) :
      IntegrableOn F {z : ℂ | z.re ∈ Icc α β} :=
    (hF.integrable_of_hasCompactSupport (.intro h.hasCompactSupport.isCompact fun z hz => hF0 z
      (image_eq_zero_of_notMem_tsupport hz) (fderiv_of_notMem_tsupport ℝ hz))).integrableOn
  simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun j _ => hi (by fun_prop) fun z h1 h2 => by simp [h2],
    integral_finsetSum _ fun j _ => hi (by fun_prop) fun z h1 h2 => by simp [h1, h2]]
  refine Finset.sum_le_sum fun j _ => ?_
  have h4 := h3 j
  simp only [h1] at h4
  exact h4

/-- **Derivatives in the time behind the edges** are bounded by the operator on a strip with thin
walls, for both directions of the time `τ = 1` and `τ = -1`. The values of the functions hardly
enter. -/
theorem exists_stripTest_fderiv_le (d : ℕ) {K κ A ε : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hε : 0 < ε) :
    ∃ L₀ > 0, ∀ {r L α β τ : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {a : ℂ → EuclideanSpace ℂ (Fin d)}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A → τ * τ = 1 →
      IsStripTest α β a →
        let N (s : Set ℝ) (f : ℂ → EuclideanSpace ℂ (Fin d)) := √(∫ z in {z | z.re ∈ s}, ‖f z‖ ^ 2)
        let f (z : ℂ) := τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)
        N (Icc α β \ Icc 0 1) (fun z => fderiv ℝ a z I) ≤
          (1 + ε) * N (Icc α β) f + ε * N (Icc α β) a := by
  obtain ⟨C, h⟩ := exists_stripTest_le d hK hκ hA
  obtain ⟨L₁, hL₁, h⟩ := h 1 one_pos
  let D : ℝ := 11 + 6 * C ^ 2 + 4 * A ^ 2
  let η : ℝ := min ε (ε ^ 2) / D
  have hη : 0 < η := by positivity
  let δ : ℝ := η / (1 + (1 + η⁻¹) * A ^ 2)
  have hδ : (1 + (1 + η⁻¹) * A ^ 2) * δ = η := mul_div_cancel₀ _ (by positivity)
  obtain ⟨L₂, hL₂, ψ, hψ, hψ1, hψ0, h'⟩ := exists_strip_le d hK hκ (η := δ) (by positivity)
  refine ⟨min L₁ L₂, by positivity, ?_⟩
  intro r L α β τ B m m' c c' S a hr hL hα hβ hw hS hτ ha N f
  rw [le_min_iff] at hL
  have hαβ : α ≤ β := hα.2.trans (zero_le_one.trans hβ.1)
  have h1 := (h hr hL.1 hα hβ hw hS hτ ha).1
  obtain ⟨h2, h3⟩ := h' hr hL.2 hα hβ hw ha
  have h4 := ha.setIntegral_fderiv_I_sq_le hαβ (fun j s hs t => (hw j).hasDerivAt_mass hs t)
    (fun j s hs t => (hw j).hasDerivAt_shear hs t) hτ hψ fun s => (hψ1 s).1
  have hτ1 : |τ| = 1 := by rcases mul_self_eq_one_iff.1 hτ with rfl | rfl <;> simp
  have hac := ha.contDiff.continuous
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψc := hψ.continuous
  have hψ' := hψ.continuous_deriv (by simp)
  have hi {F : ℂ → ℝ} (hF : Continuous F) (hF0 : ∀ z, a z = 0 → fderiv ℝ a z = 0 → F z = 0)
      (s : Set ℂ) : IntegrableOn F s :=
    (hF.integrable_of_hasCompactSupport (.intro ha.hasCompactSupport.isCompact fun z hz => hF0 z
      (image_eq_zero_of_notMem_tsupport hz) (fderiv_of_notMem_tsupport ℝ hz))).integrableOn
  have hf (s : Set ℂ) : IntegrableOn (fun z => ‖f z‖ ^ 2) s := by
    have h5 := ha.memLp_value S m c τ
    exact ((memLp_two_iff_integrable_sq_norm h5.1).1 h5).integrableOn
  let g (z : ℂ) : EuclideanSpace ℂ (Fin d) :=
    τ • fderiv ℝ a z I - I • fderiv ℝ a z 1 + wallField m c (z.re, z.im) (a z)
  let Y : Set ℂ := {z | z.re ∈ Icc 0 1}
  have hg {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : ‖g z‖ ^ 2 ≤
      (1 + δ) * ‖f z‖ ^ 2 + Y.indicator (fun z => (1 + δ⁻¹) * A ^ 2 * ‖a z‖ ^ 2) z := by
    by_cases hz : z ∈ Y
    · have h5 : g z = f z - S (z.re, z.im) (a z) := by
        simp only [g, f, wideField, Y, indicator_of_mem hz, add_apply]
        abel
      have h6 : ‖g z‖ ≤ ‖f z‖ + A * ‖a z‖ := by
        rw [h5]
        exact (norm_sub_le _ _).trans (add_le_add_right
          ((S _).le_of_opNorm_le ((S.norm_coe_le_norm _).trans hS) _) _)
      have h7 := two_mul_le_add_mul_sq (a := ‖f z‖) (b := A * ‖a z‖) hδ
      rw [indicator_of_mem hz]
      linarith [pow_le_pow_left₀ (norm_nonneg _) h6 2]
    · have h5 : g z = f z := by
        simp only [g, f, wideField, Y, indicator_of_notMem hz, zero_add]
      rw [indicator_of_notMem hz, h5, add_zero]
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  let X : Set ℂ := {z | z.re ∈ Icc α β}
  have hXm : MeasurableSet X := measurable_re measurableSet_Icc
  have hYm : MeasurableSet Y := measurable_re measurableSet_Icc
  have hY : X ∩ Y = Y := inter_eq_right.2 fun z hz => Icc_subset_Icc hα.2 hβ.1 hz
  have h5 : ∫ z in X, ψ z.re * ‖g z‖ ^ 2 ≤ (1 + η) * (∫ z in X, ‖f z‖ ^ 2) +
      (1 + η⁻¹) * A ^ 2 * ∫ z in Y, ψ z.re * ‖a z‖ ^ 2 := by
    have h6 := (hi (F := fun z => (1 + η⁻¹) * A ^ 2 * (ψ z.re * ‖a z‖ ^ 2)) (by fun_prop)
      (fun z h1 h2 => by simp [h1]) X).indicator hYm
    rw [← integral_const_mul, ← integral_const_mul, ← hY, ← setIntegral_indicator hYm,
      ← integral_add ((hf X).const_mul _) h6]
    refine integral_mono (hi (by fun_prop) (fun z h1 h2 => by simp [g, h1, h2]) X)
      (((hf X).const_mul _).add h6) fun z => ?_
    have h7 := mul_le_mul_of_nonneg_left (hg hη z) (hψ1 z.re).1
    have h8 := mul_le_mul_of_nonneg_right (hψ1 z.re).2
      (show 0 ≤ (1 + η) * ‖f z‖ ^ 2 by positivity)
    have h9 : Y.indicator (fun z => (1 + η⁻¹) * A ^ 2 * (ψ z.re * ‖a z‖ ^ 2)) z =
        ψ z.re * Y.indicator (fun z => (1 + η⁻¹) * A ^ 2 * ‖a z‖ ^ 2) z := by
      by_cases hz : z ∈ Y
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        ring
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    simp only [h9]
    linarith
  have h6 : ∫ z in X, (‖fderiv ℝ a z I‖ ^ 2 +
      ‖wallField m c (z.re, z.im) (a z) - I • fderiv ℝ a z 1‖ ^ 2 + ‖a z‖ ^ 2) ≤
        3 * (∫ z in X, ‖fderiv ℝ a z I‖ ^ 2) + 4 * (∫ z in X, ‖f z‖ ^ 2) +
          (4 * A ^ 2 + 1) * ∫ z in X, ‖a z‖ ^ 2 := by
    have h7 := (hi (F := fun z => ‖fderiv ℝ a z I‖ ^ 2) (by fun_prop)
      (fun z h1 h2 => by simp [h2]) X).const_mul 3
    have h8 := (hi (F := fun z => ‖a z‖ ^ 2) (by fun_prop)
      (fun z h1 h2 => by simp [h1]) X).const_mul (4 * A ^ 2 + 1)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h7 ((hf X).const_mul 4), ← integral_add (h7.fun_add ((hf X).const_mul 4)) h8]
    refine integral_mono (hi (by fun_prop) (fun z h1 h2 => by simp [h1, h2]) X)
      ((h7.add ((hf X).const_mul 4)).add h8) fun z => ?_
    have h9 : ‖wallField m c (z.re, z.im) (a z) - I • fderiv ℝ a z 1‖ ≤
        ‖g z‖ + ‖fderiv ℝ a z I‖ := by
      rw [show wallField m c (z.re, z.im) (a z) - I • fderiv ℝ a z 1 =
        g z - τ • fderiv ℝ a z I by simp only [g]; abel]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, hτ1, one_mul]
    have h10 : Y.indicator (fun z => (1 + 1⁻¹) * A ^ 2 * ‖a z‖ ^ 2) z ≤
        2 * A ^ 2 * ‖a z‖ ^ 2 := by
      refine (indicator_le_self' (fun z _ => by positivity) z).trans_eq ?_
      norm_num
    have h11 := add_sq_le (a := ‖g z‖) (b := ‖fderiv ℝ a z I‖)
    simp only
    linarith [pow_le_pow_left₀ (norm_nonneg _) h9 2, hg one_pos z]
  have h7 : ∫ z in X, ‖fderiv ℝ a z I‖ ^ 2 ≤
      2 * (∫ z in X, ‖f z‖ ^ 2) + 2 * C ^ 2 * ∫ z in X, ‖a z‖ ^ 2 := by
    have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h9 := h8.trans add_sq_le
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)] at h9
    refine h9.trans_eq ?_
    ring
  have h8 : ∫ z in {z : ℂ | z.re ∈ Icc α β \ Icc 0 1}, ‖fderiv ℝ a z I‖ ^ 2 ≤
      ∫ z in X, ψ z.re * ‖fderiv ℝ a z I‖ ^ 2 := by
    refine (setIntegral_congr_fun (hXm.diff hYm) fun z hz => ?_).trans_le
      (setIntegral_mono_set (hi (by fun_prop) (fun z h1 h2 => by simp [h2]) X)
        (.of_forall fun z => mul_nonneg (hψ1 _).1 (sq_nonneg _)) sdiff_subset.eventuallyLE)
    rw [hψ0 z.re fun h => hz.2 (Ioo_subset_Icc_self h), one_mul]
  rw [integral_add (hi (by fun_prop) (fun z h1 h2 => by simp [h1, h2]) X)
    (hi (by fun_prop) (fun z h1 h2 => by simp [h1]) X)] at h4
  have h9 : ∫ z in {z : ℂ | z.re ∈ Icc α β \ Icc 0 1}, ‖fderiv ℝ a z I‖ ^ 2 ≤
      (1 + ε) * (∫ z in X, ‖f z‖ ^ 2) + ε ^ 2 * ∫ z in X, ‖a z‖ ^ 2 := by
    have h10 : η * (11 + 6 * C ^ 2 + 4 * A ^ 2) = min ε (ε ^ 2) :=
      div_mul_cancel₀ _ (by positivity)
    have h11 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + η⁻¹) * A ^ 2 by positivity)
    have h12 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left h7 zero_le_three) _) _)) hη.le
    nth_rw 1 [← hδ] at h12
    have h13 : 0 ≤ ∫ z in X, ‖f z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h14 : 0 ≤ ∫ z in X, ‖a z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    have h15 := mul_le_mul_of_nonneg_right (h10.trans_le (min_le_left _ _)) h13
    have h16 := mul_le_mul_of_nonneg_right (h10.trans_le (min_le_right _ _)) h14
    have h17 : 0 ≤ η * (6 * C ^ 2 + 4 * A ^ 2) * ∫ z in X, ‖f z‖ ^ 2 := by positivity
    have h18 : 0 ≤ η * ∫ z in X, ‖a z‖ ^ 2 := by positivity
    refine h8.trans (h4.trans ((add_le_add h5 h2).trans ?_))
    linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, h9.trans ?_⟩
  have h10 : 0 ≤ ∫ z in X, ‖f z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have h11 : 0 ≤ ∫ z in X, ‖a z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  change _ ≤ ((1 + ε) * √(∫ z in X, ‖f z‖ ^ 2) + ε * √(∫ z in X, ‖a z‖ ^ 2)) ^ 2
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt h10, Real.sq_sqrt h11]
  have h12 : 0 ≤ 2 * ((1 + ε) * √(∫ z in X, ‖f z‖ ^ 2)) * (ε * √(∫ z in X, ‖a z‖ ^ 2)) := by
    positivity
  have h13 : 0 ≤ (ε + ε ^ 2) * ∫ z in X, ‖f z‖ ^ 2 := by positivity
  linarith

end FloerAnalysis
