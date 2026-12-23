import Canon.Lemmas.EmbeddedContact.Flat.Bounds
import Mathlib.Analysis.ODE.Gronwall

/-!
# Small periodic solutions

Let the linear flow of the quadratic part of `H` have no periodic orbits but the axis. Then the
flattened functions have no others near the axis either, for a given number of turns and a radius of
the size of `δ`.

## Main result

* `EmbeddedContact.Flat.eventually_eq_zero_of_periodic`
-/

open Complex Set Topology
open scoped ContDiff

namespace EmbeddedContact.Flat

variable {T : ℝ} {H : ℝ × ℂ → ℝ}

/-- A solution of a field that is at most `C ‖z‖` for `‖z‖ ≤ 1` grows at most exponentially, as long
as this bound stays below one. -/
theorem norm_le_exp {f : ℝ → ℂ → ℂ} {C b : ℝ} (hf : ∀ t z, ‖z‖ ≤ 1 → ‖f t z‖ ≤ C * ‖z‖) {z : ℝ → ℂ}
    (hz : ∀ t ∈ Icc 0 b, HasDerivWithinAt z (f t (z t)) (Icc 0 b) t) (h0 : z 0 ≠ 0)
    (h1 : ‖z 0‖ * Real.exp ((C + 1) * b) ≤ 1) (hC : 0 ≤ C) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖z t‖ ≤ ‖z 0‖ * Real.exp ((C + 1) * t) := by
  have h0' := norm_pos_iff.2 h0
  have hB (t : ℝ) : HasDerivAt (fun t => ‖z 0‖ * Real.exp ((C + 1) * t))
      (‖z 0‖ * (Real.exp ((C + 1) * t) * (C + 1))) t := by
    simpa using (((hasDerivAt_id t).const_mul (C + 1)).exp).const_mul ‖z 0‖
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f' := fun t => f t (z t))
    (fun t ht => (hz t ht).continuousWithinAt)
    (fun t ht => (hz t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp) (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt) (fun t ht h => ?_) ht
  have h2 : ‖z t‖ ≤ 1 := h.trans_le (h1.trans' (by gcongr; exact ht.2.le))
  have h3 : 0 < ‖z t‖ := h ▸ by positivity
  calc _ ≤ C * ‖z t‖ := hf t _ h2
    _ < (C + 1) * ‖z t‖ := by gcongr; linarith
    _ = _ := by rw [h]; ring

/-- A solution for the flattened function stays near that of the quadratic part. -/
theorem norm_sub_le_of_bounds {C δ b : ℝ} (hC : 0 < C)
    (hQ : ∀ t z w, ‖gradient (fun v => quadraticPart H (t, v)) z -
        gradient (fun v => quadraticPart H (t, v)) w‖ ≤ C * ‖z - w‖)
    (hf : ∀ t z, ‖z‖ ≤ 1 → ‖gradient (fun w => flattened δ H (t, w)) z‖ ≤ C * ‖z‖ ∧
      ‖gradient (fun w => flattened δ H (t, w)) z - gradient (fun w => quadraticPart H (t, w)) z‖ ≤
        C * ‖z‖ ^ 2) {z w : ℝ → ℂ}
    (hz : ∀ t ∈ Icc 0 b, HasDerivWithinAt z (I * gradient (fun w => flattened δ H (t, w)) (z t))
      (Icc 0 b) t)
    (hw : ∀ t, HasDerivAt w (I * gradient (fun w => quadraticPart H (t, w)) (w t)) t)
    (h : z 0 = w 0) (h0 : z 0 ≠ 0) (h1 : ‖z 0‖ * Real.exp ((C + 1) * b) ≤ 1) {t : ℝ}
    (ht : t ∈ Icc 0 b) : ‖z t - w t‖ ≤ Real.exp ((C + 1) * b) ^ 3 * ‖z 0‖ ^ 2 := by
  have hI (a : ℂ) : ‖I * a‖ = ‖a‖ := by simp
  have hzb : ∀ t ∈ Icc 0 b, ‖z t‖ ≤ ‖z 0‖ * Real.exp ((C + 1) * b) := fun t ht =>
    (norm_le_exp (f := fun t z => I * gradient (fun w => flattened δ H (t, w)) z)
      (fun t z hz => by rw [hI]; exact (hf t z hz).1) hz h0 h1 hC.le ht).trans
        (by gcongr; exact ht.2)
  have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => z t - w t) (δ := 0)
    (K := C) (ε := C * (‖z 0‖ * Real.exp ((C + 1) * b)) ^ 2) (a := 0) (b := b)
    (fun t ht => ((hz t ht).sub (hw t).hasDerivWithinAt).continuousWithinAt)
    (fun t ht => ((hz t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).sub
      (hw t).hasDerivWithinAt) (by simp [h]) (fun t ht => ?_) t ht
  · refine h2.trans ?_
    rw [gronwallBound_of_K_ne_0 hC.ne']
    beta_reduce
    rw [zero_mul, zero_add, mul_div_cancel_left₀ _ hC.ne', sub_zero]
    have h3 : Real.exp (C * t) - 1 ≤ Real.exp ((C + 1) * b) := by
      have := Real.exp_le_exp.2 (mul_le_mul (lt_add_one C).le ht.2 ht.1 (by positivity))
      linarith
    calc _ ≤ (‖z 0‖ * Real.exp ((C + 1) * b)) ^ 2 * Real.exp ((C + 1) * b) := by gcongr
      _ = _ := by ring
  · have h3 := hzb t ⟨ht.1, ht.2.le⟩
    rw [← mul_sub, hI, ← sub_add_sub_cancel _ (gradient (fun w => quadraticPart H (t, w)) (z t))]
    refine (norm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add (hQ _ _ _) ((hf t _ (h3.trans h1)).2.trans ?_)
    gcongr

/-- **Small periodic solutions for the flattened functions vanish.** -/
theorem eventually_eq_zero_of_periodic (hT : 0 < T) (hH : ContDiff ℝ ∞ H)
    (hp : ∀ t z, H (t + T, z) = H (t, z)) (h0 : ∀ t, H (t, 0) = 0) (h1 : ∀ t, fderiv ℝ H (t, 0) = 0)
    {Φ : ℝ → ℂ →L[ℝ] ℂ} (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t v, HasDerivAt (fun s => Φ s v)
      (I * gradient (fun w => quadraticPart H (t, w)) (Φ t v)) t)
    (hn : ∀ k : ℕ, 0 < k → ∀ v, Φ (k * T) v = v → v = 0) (N : ℕ) (c : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℝ → ℂ,
      (∀ t ∈ Icc 0 (N * T), HasDerivWithinAt z (I * gradient (fun w => flattened δ H (t, w)) (z t))
        (Icc 0 (N * T)) t) →
      ‖z 0‖ ≤ c * δ → ∀ k : ℕ, 0 < k → k ≤ N → z (k * T) = z 0 → z 0 = 0 := by
  obtain ⟨C, hC, hQ, hb⟩ := exists_bounds hT hH hp h0 h1
  let M := Real.exp ((C + 1) * (N * T))
  have hk (k : ℕ) (hk0 : 0 < k) (hkN : k ≤ N) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℝ → ℂ,
      (∀ t ∈ Icc 0 (N * T), HasDerivWithinAt z (I * gradient (fun w => flattened δ H (t, w)) (z t))
        (Icc 0 (N * T)) t) → ‖z 0‖ ≤ c * δ → z (k * T) = z 0 → z 0 = 0 := by
    obtain ⟨K, hK, hK'⟩ := LinearMap.exists_antilipschitzWith
      (Φ (k * T) - ContinuousLinearMap.id ℝ ℂ).toLinearMap (LinearMap.ker_eq_bot'.2 fun v hv =>
        hn k hk0 v (sub_eq_zero.1 hv))
    have hδ₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * δ * M < 1 :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        |>.eventually_lt_const one_pos
    have hδ₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * (M ^ 3 * (c * δ)) < 1 :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
        |>.eventually_lt_const one_pos
    filter_upwards [hδ₁, hδ₂, self_mem_nhdsWithin] with δ h₁ h₂ hδ z hz hz0 hzk
    by_contra hne
    have hmem : (k * T : ℝ) ∈ Icc 0 (N * T) := ⟨by positivity, by gcongr⟩
    have h₃ := norm_sub_le_of_bounds (H := H) (δ := δ) (b := N * T) hC hQ
      (fun t z hz => (hb δ hδ t z hz).2) (w := fun t => Φ t (z 0)) hz (fun t => hΦ t (z 0))
      (by simp [hΦ0]) hne (le_of_lt (lt_of_le_of_lt (by gcongr) h₁)) hmem
    have h₄ : ‖z 0‖ ≤ K * ‖Φ (k * T) (z 0) - z 0‖ := by
      simpa using hK'.le_mul_dist (z 0) 0
    rw [hzk, norm_sub_rev] at h₃
    refine lt_irrefl ‖z 0‖ (h₄.trans_lt ?_)
    calc _ ≤ K * (M ^ 3 * ‖z 0‖ ^ 2) := by gcongr
      _ = K * (M ^ 3 * ‖z 0‖) * ‖z 0‖ := by ring
      _ ≤ K * (M ^ 3 * (c * δ)) * ‖z 0‖ := by gcongr
      _ < 1 * ‖z 0‖ := by
        have := norm_pos_iff.2 hne
        gcongr
      _ = _ := one_mul _
  filter_upwards [(Filter.eventually_all_finset (Finset.Icc 1 N)).2 fun k hk' =>
    hk k (Finset.mem_Icc.1 hk').1 (Finset.mem_Icc.1 hk').2] with δ h z hz hz0 k hk0 hkN
  exact h k (Finset.mem_Icc.2 ⟨hk0, hkN⟩) z hz hz0

end EmbeddedContact.Flat
