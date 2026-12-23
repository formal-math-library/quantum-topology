/-
The zones of a coupling on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripStrength
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripWeights

/-!
# The zones of a coupling on a wide strip

The derivative of the strength of a coupling is small in terms of the square of the strength, except
where the coupling ends. Hence it is a sum of three products of weights, for the collars of the
pages, for the places where the strength falls behind the edges, and for the end.

## Main result

* `FloerAnalysis.StripStrength.exists_zones`
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.StripStrength

variable {d : ℕ}

private theorem measurableSet_zones (Q : StripStrength d) (i : Fin d) :
    MeasurableSet (Q.fallZone i) ∧ MeasurableSet (Q.slowZone i) := by
  have h1 (j : Fin d ⊕ Fin d) : Measurable (edgePlace j) := by
    rcases j with j | j
    exacts [measurable_const.sub measurable_id, measurable_id]
  have h2 (a b : Fin d ⊕ Fin d → ℝ) : MeasurableSet {x | ∃ j : Fin d ⊕ Fin d, j.elim id id = i ∧
      edgePlace j x ∈ Icc (a j) (b j)} := by
    simp only [ofPred_exists]
    exact .iUnion fun j => (MeasurableSet.const _).inter (measurableSet_Icc.preimage (h1 j))
  exact ⟨h2 _ _, h2 _ _⟩

private theorem planeMean_cutComponents_mul (c : ℝ) (k : Fin d → ℂ → ℝ)
    (x : ℂ → EuclideanSpace ℂ (Fin d)) :
    planeMean (cutComponents (fun i z => c * k i z) x) = |c| * planeMean (cutComponents k x) := by
  rw [← planeMean_smul]
  refine congrArg planeMean (funext fun z => PiLp.ext fun i => ?_)
  exact mul_smul c (k i z) (x z i)

/-- **The zones of a coupling**: the derivative of the strength is a sum of products of weights. -/
theorem exists_zones : ∃ C, 0 ≤ C ∧ ∀ {d : ℕ} (Q : StripStrength d) {t : ℝ} {W : Fin d → Set ℂ}
    {α β : ℝ} {θ : ℂ → ℝ}, t ∈ Icc 0 1 → IsStripWeight W α β θ (Q.strength t) →
    (∀ z : ℂ, z.re ∉ Icc Q.collar (1 - Q.collar) → θ z = 1) →
    ∃ (p q : Fin 3 → Fin d → ℂ → ℝ) (b : ℝ), (∀ j i, Measurable (p j i) ∧ Measurable (q j i)) ∧
      (∀ j i z, |p j i z| ≤ b ∧ |q j i z| ≤ b) ∧
      (∀ i z, |θ z * deriv (Q.strength t i) z.re| ≤ ∑ j, |p j i z * q j i z|) ∧
      ∀ x a : ℂ → EuclideanSpace ℂ (Fin d),
        let k := stripWeight θ (Q.strength t)
        ∑ j, planeMean (cutComponents (p j) x) * planeMean (cutComponents (q j) a) ≤
          t * (C / (Q.collar * Q.page)) * (planeMean (cutComponents k x) *
            planeMean (cutComponents k a)) +
          t * (C / (Q.fall * Q.ray)) * (planeMean (cutComponents k x) *
            planeMean (cutComponents (fun i z => (Q.fallZone i).indicator 1 z.re * k i z) a)) +
          C / Q.slow * Q.endStrength t *
            (planeMean (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) x) *
              planeMean (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) a)) := by
  obtain ⟨C, hC, hQ'⟩ := exists_abs_deriv_strength_le
  refine ⟨C, hC, fun {d} Q {t} {W} {α} {β} {θ} ht hk hθ => ?_⟩
  have hQ := hQ' Q ht
  obtain ⟨k, hk'⟩ : ∃ k, k = stripWeight θ (Q.strength t) := ⟨_, rfl⟩
  have hc := Q.collar_pos
  have hfa := Q.fall_pos
  have hsl := Q.slow_pos
  have hpa := Q.page_pos
  have hra := Q.ray_pos
  have ht0 := ht.1
  have hE := Q.page_pos.le.trans (Q.endStrength_mem ht).1
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = t * (C / (Q.collar * Q.page)) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = t * (C / (Q.fall * Q.ray)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = C / Q.slow * Q.endStrength t := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := hc₀ ▸ by positivity
  have hc₁0 : 0 ≤ c₁ := hc₁ ▸ by positivity
  have hc₂0 : 0 ≤ c₂ := hc₂ ▸ by positivity
  rw [← hc₀, ← hc₁, ← hc₂, ← hk']
  rw [← hc₀, ← hc₁, ← hc₂] at hQ
  let f (i : Fin d) (z : ℂ) : ℝ := (Q.fallZone i).indicator 1 z.re
  let s (i : Fin d) (z : ℂ) : ℝ := (Q.slowZone i).indicator 1 z.re
  have hf (i : Fin d) (z : ℂ) : f i z = 0 ∨ f i z = 1 := indicator_eq_zero_or_self _ _ _
  have hs (i : Fin d) (z : ℂ) : s i z = 0 ∨ s i z = 1 := indicator_eq_zero_or_self _ _ _
  obtain ⟨b, hb, hkb⟩ := hk.exists_abs_le
  have hkb' (i : Fin d) (z : ℂ) : |k i z| ≤ b := hk' ▸ hk.abs_cutoff_mul_le (hkb i _).1 z
  refine ⟨![fun i z => √c₀ * k i z, fun i z => √c₁ * k i z, fun i z => c₂ * s i z],
    ![fun i z => √c₀ * k i z, fun i z => √c₁ * (f i z * k i z), s],
    √c₀ * b + √c₁ * b + c₂ + 1, ?_, ?_, ?_, ?_⟩
  · have hkm (i : Fin d) : Measurable (k i) := hk' ▸ (hk.contDiff_cutoff.continuous.mul
      ((hk.contDiff i).continuous.comp continuous_re)).measurable
    have hfm (i : Fin d) : Measurable (f i) :=
      (measurable_one.indicator (measurableSet_zones Q i).1).comp measurable_re
    have hsm (i : Fin d) : Measurable (s i) :=
      (measurable_one.indicator (measurableSet_zones Q i).2).comp measurable_re
    intro j i
    fin_cases j
    · exact ⟨(hkm i).const_mul _, (hkm i).const_mul _⟩
    · exact ⟨(hkm i).const_mul _, ((hfm i).mul (hkm i)).const_mul _⟩
    · exact ⟨(hsm i).const_mul _, hsm i⟩
  · have h1 (c : ℝ) (hc : 0 ≤ c) (i : Fin d) (z : ℂ) : |√c * k i z| ≤ √c * b := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]
      exact mul_le_mul_of_nonneg_left (hkb' i z) (Real.sqrt_nonneg c)
    have h2 : 0 ≤ √c₀ * b := by positivity
    have h3 : 0 ≤ √c₁ * b := by positivity
    intro j i z
    fin_cases j
    · have h4 := (h1 c₀ hc₀0 i z).trans (by linarith : _ ≤ √c₀ * b + √c₁ * b + c₂ + 1)
      exact ⟨h4, h4⟩
    · have h4 := (h1 c₁ hc₁0 i z).trans (by linarith : _ ≤ √c₀ * b + √c₁ * b + c₂ + 1)
      refine ⟨h4, ?_⟩
      rcases hf i z with h5 | h5
      · change |√c₁ * (f i z * k i z)| ≤ _
        rw [h5, zero_mul, mul_zero, abs_zero]
        positivity
      · change |√c₁ * (f i z * k i z)| ≤ _
        rwa [h5, one_mul]
    · constructor
      · change |c₂ * s i z| ≤ _
        rcases hs i z with h5 | h5 <;> rw [h5] <;> simp only [mul_zero, abs_zero, mul_one]
        · positivity
        · rw [abs_of_nonneg hc₂0]
          linarith
      · change |s i z| ≤ _
        rcases hs i z with h5 | h5 <;> rw [h5] <;> simp only [abs_zero, abs_one]
        · positivity
        · linarith
  · intro i z
    rw [Fin.sum_univ_three]
    change _ ≤ |√c₀ * k i z * (√c₀ * k i z)| + |√c₁ * k i z * (√c₁ * (f i z * k i z))| +
      |c₂ * s i z * s i z|
    have h1 : |√c₀ * k i z * (√c₀ * k i z)| = c₀ * k i z ^ 2 := by
      rw [← sq, abs_sq, mul_pow, Real.sq_sqrt hc₀0]
    have h2 : |√c₁ * k i z * (√c₁ * (f i z * k i z))| = c₁ * (f i z * k i z ^ 2) := by
      rw [show √c₁ * k i z * (√c₁ * (f i z * k i z)) = √c₁ ^ 2 * (f i z * k i z ^ 2) by ring,
        Real.sq_sqrt hc₁0, abs_of_nonneg]
      rcases hf i z with h5 | h5 <;> rw [h5] <;> positivity
    have h3 : |c₂ * s i z * s i z| = c₂ * s i z := by
      rcases hs i z with h5 | h5 <;> rw [h5] <;> simp [abs_of_nonneg hc₂0]
    rw [h1, h2, h3, abs_mul]
    have h4 := hk.abs_cutoff_le z
    refine (mul_le_mul_of_nonneg_left (hQ i z.re) (abs_nonneg _)).trans ?_
    have key {c : ℝ} (hc : 0 ≤ c) {A : Set ℝ} (hA : z.re ∈ A → z.re ∉ Icc Q.collar (1 - Q.collar)) :
        |θ z| * (c * A.indicator (fun x => Q.strength t i x ^ 2) z.re) =
          c * (A.indicator 1 z.re * k i z ^ 2) := by
      by_cases h5 : z.re ∈ A
      · rw [indicator_of_mem h5, indicator_of_mem h5, hθ z (hA h5), hk', stripWeight, hθ z (hA h5)]
        simp
      · rw [indicator_of_notMem h5, indicator_of_notMem h5]
        simp
    rw [mul_add, mul_add, key hc₀0, key hc₁0]
    · have h5 : (Ioo 0 Q.collar ∪ Ioo (1 - Q.collar) 1).indicator (1 : ℝ → ℝ) z.re ≤ 1 :=
        indicator_le_self' (fun _ _ => zero_le_one) _
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (sq_nonneg (k i z))) hc₀0
      have h7 : |θ z| * (c₂ * (Q.slowZone i).indicator 1 z.re) ≤ c₂ * s i z :=
        mul_le_of_le_one_left (mul_nonneg hc₂0
          ((hs i z).elim (fun h => h.ge) fun h => zero_le_one.trans h.ge)) h4
      have h8 : c₁ * ((Q.fallZone i).indicator 1 z.re * k i z ^ 2) = c₁ * (f i z * k i z ^ 2) := rfl
      rw [one_mul] at h6
      linarith
    · rintro ⟨j, -, h5, h6⟩ ⟨h7, h8⟩
      have h9 := Q.front_add_le j
      rcases j with j | j
      · have h6 : 1 - z.re ≤ _ := h6
        linarith
      · have h6 : z.re ≤ _ := h6
        linarith
    · rintro (h5 | h5) ⟨h7, h8⟩ <;> linarith [h5.1, h5.2]
  · intro x a k'
    rw [Fin.sum_univ_three]
    change planeMean (cutComponents (fun i z => √c₀ * k i z) x) *
        planeMean (cutComponents (fun i z => √c₀ * k i z) a) +
      planeMean (cutComponents (fun i z => √c₁ * k i z) x) *
        planeMean (cutComponents (fun i z => √c₁ * (f i z * k i z)) a) +
      planeMean (cutComponents (fun i z => c₂ * s i z) x) * planeMean (cutComponents s a) ≤
      c₀ * (planeMean (cutComponents k x) * planeMean (cutComponents k a)) +
      c₁ * (planeMean (cutComponents k x) *
        planeMean (cutComponents (fun i z => f i z * k i z) a)) +
      c₂ * (planeMean (cutComponents s x) * planeMean (cutComponents s a))
    simp only [planeMean_cutComponents_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc₂0]
    refine le_of_eq ?_
    linear_combination (planeMean (cutComponents k x) * planeMean (cutComponents k a)) *
      Real.mul_self_sqrt hc₀0 + (planeMean (cutComponents k x) *
        planeMean (cutComponents (fun i z => f i z * k i z) a)) * Real.mul_self_sqrt hc₁0

end FloerAnalysis.StripStrength
