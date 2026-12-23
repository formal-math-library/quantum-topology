/-
The gradient of a solution of finite energy near an isolated puncture.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DerivBounds

/-!
# The gradient near a puncture

A solution with values in a compact set on a punctured neighbourhood of a point of the closed
strip, whose energy near the point is finite, has gradient small compared with the inverse of the
distance to the point: small energy on the disc of a quarter of the distance bounds the gradient,
makes it Lipschitz on that scale, and is then bounded below by the fourth power of the gradient.

## Main results

* `FloerAnalysis.exists_small_setLIntegral_closedBall`: a finite lower integral is small on small
  discs.
* `FloerAnalysis.IsScaleLipschitz.pow_four_mul_pow_four_le_energy`: the scale invariant lower
  bound of the energy by the gradient.
* `FloerAnalysis.IsStripSolution.exists_gradient_decay_puncture`: the decay of the gradient.
-/

open Set Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

/-- A function with finite lower integral over the part of a set in a disc has small lower
integrals over its parts in small concentric discs. -/
theorem exists_small_setLIntegral_closedBall {f : ℝ × ℝ → ℝ≥0∞} {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}
    {r : ℝ} (hr : 0 < r) (hE : ∫⁻ w in U ∩ closedBall z₀ r, f w ≠ ⊤) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ R > 0, R ≤ r ∧ ∫⁻ w in U ∩ closedBall z₀ R, f w < η := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hE hη
  obtain ⟨c, hc0, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < δ := by
    rcases eq_or_ne δ ⊤ with rfl | h
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · exact ⟨δ.toReal / 2, half_pos (ENNReal.toReal_pos hδ.ne' h), by
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h]
        linarith [ENNReal.toReal_pos hδ.ne' h]⟩
  set R := min r (min 1 (c / 4))
  have hR : 0 < R := lt_min hr (lt_min one_pos (by positivity))
  have hvol : volume (closedBall z₀ R) < δ := by
    refine lt_of_le_of_lt ?_ hcδ
    rw [← ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume)).ne, ← measureReal_def,
      measureReal_closedBall_plane z₀ hR.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : R ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  have h := hsmall (closedBall z₀ R) ((Measure.restrict_apply_le _ _).trans_lt hvol)
  rw [Measure.restrict_restrict measurableSet_closedBall] at h
  refine ⟨R, hR, min_le_left _ _, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono_set ?_) h
  exact fun w hw => ⟨hw.2, hw.1, closedBall_subset_closedBall (min_le_left _ _) hw.2⟩

variable {S D : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {L r₀ : ℝ}

/-- The scale invariant form of the lower bound of the energy by the gradient: if all discs of
radius `r` carry small energy, then `(r ρ)⁴` at the centre of a disc is at most a constant times
the energy of the disc. -/
theorem IsScaleLipschitz.pow_four_mul_pow_four_le_energy (h : IsScaleLipschitz S D L r₀ ρ)
    (hS : HasInnerDiscs S) (hScl : IsClosed S) (hρ : ContinuousOn ρ (S ∩ D))
    (h0 : ∀ w ∈ S, 0 ≤ ρ w) {r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) (hr1 : r ≤ 1)
    (hE : ∀ z ∈ S, closedBall z r ⊆ D →
      ∫ w in S ∩ closedBall z r, ρ w ^ 2 < gradientQuantum L)
    {z : ℝ × ℝ} (hz : z ∈ S) (hD : closedBall z (2 * r) ⊆ D) :
    (r * ρ z) ^ 4 ≤ 4 * (8 * |L| + 16) ^ 2 * ∫ w in S ∩ closedBall z r, ρ w ^ 2 := by
  obtain ⟨hb, hl⟩ := h.bound_of_small_local_energy hS hScl hρ h0 hr hrr hr1 hE
  have hDr : closedBall z r ⊆ D := (closedBall_subset_closedBall (by linarith)).trans hD
  rcases eq_or_lt_of_le (h0 z hz) with h00 | hpos
  · rw [← h00, mul_zero, zero_pow (by norm_num)]
    have : 0 ≤ ∫ w in S ∩ closedBall z r, ρ w ^ 2 := integral_nonneg fun w => sq_nonneg _
    positivity
  set A := 8 * |L| + 16 with hA
  have hA0 : 0 < A := by positivity
  have hrρ : r * ρ z ≤ 4 := by
    have := hb z hz hDr
    rw [le_div_iff₀ hr] at this
    linarith
  set s := r ^ 2 * ρ z / A with hs
  have hs0 : 0 < s := by positivity
  have hs4 : s ≤ r / 4 := by
    rw [hs, div_le_iff₀ hA0]
    nlinarith [mul_le_mul_of_nonneg_left hrρ hr.le, mul_nonneg hr.le (abs_nonneg L)]
  have hlow : ∀ w ∈ S ∩ closedBall z s, ρ z / 2 ≤ ρ w := fun w hw => by
    have h1 := (abs_le.1 (hl z hz hD w ⟨hw.1, closedBall_subset_closedBall hs4 hw.2⟩)).1
    have h2 : 4 * L / r ^ 2 * dist w z ≤ ρ z / 2 :=
      calc 4 * L / r ^ 2 * dist w z ≤ 4 * |L| / r ^ 2 * s :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith [le_abs_self L]) (by positivity))
              hw.2 dist_nonneg (by positivity)
        _ = 4 * |L| * ρ z / A := by rw [hs]; field_simp
        _ ≤ ρ z / 2 := by
            rw [div_le_div_iff₀ hA0 two_pos, hA]
            nlinarith [mul_nonneg (abs_nonneg L) hpos.le]
    linarith
  have hkey := sq_mul_sq_le_energy hS hScl hz (hρ.mono (inter_subset_inter_right _ hDr)) hs0
    (hs4.trans (by linarith)) (by positivity)
    (closedBall_subset_closedBall (hs4.trans (by linarith))) hlow
  calc (r * ρ z) ^ 4 = 4 * A ^ 2 * ((ρ z / 2) ^ 2 * s ^ 2) := by
        rw [hs]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkey (by positivity)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A subfamily of a family of structures is one. -/
theorem IsStructureFamily.comp (hJ : IsStructureFamily T₀ T₁ J) {κ : Type*} (f : κ → ι) :
    IsStructureFamily T₀ T₁ fun k => J (f k) where
  sq_apply k := hJ.sq_apply (f k)
  bounded φ hφ y r hr hsub :=
    ⟨fun k => (hJ.bounded φ hφ y r hr hsub).1 (f k), fun n hn =>
      ((hJ.bounded φ hφ y r hr hsub).2 n hn).imp fun _ hC k => hC (f k)⟩
  totallyReal_zero φ L hL K hK hKc :=
    (hJ.totallyReal_zero φ L hL K hK hKc).imp fun _ hc k => hc (f k)
  totallyReal_one φ L hL K hK hKc :=
    (hJ.totallyReal_one φ L hL K hK hKc).imp fun _ hc k => hc (f k)

/-- **The gradient at a puncture.**  Near a puncture of finite energy the gradient is small
compared with the inverse of the distance. -/
theorem IsStripSolution.exists_gradient_decay_puncture [FiniteDimensional ℝ E]
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J) {i : ι}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {z₀ : ℝ × ℝ} (hz : z₀ ∈ D) {v : ℝ × ℝ → X}
    (hv : IsStripSolution T₀ T₁ (J i) (D \ {z₀}) v) {K : Set X} (hK : IsCompact K)
    (hvK : ∀ w ∈ (D \ {z₀}) ∩ Icc (0 : ℝ) 1 ×ˢ univ, v w ∈ K) {r : ℝ} (hr : 0 < r)
    (hE : ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z₀ r,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w ≠ z₀ → dist w z₀ < δ →
      dist w z₀ * ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ η := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  have hsc : Convex ℝ S := (convex_Icc _ _).prod convex_univ
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_univ
  set ρ : ℝ × ℝ → ℝ := fun w => ‖fderivWithin ℝ (e ∘ v) S w‖
  obtain ⟨ρ₀, -, hder⟩ := exists_scaled_deriv_bound_center (v := fun _ : Unit => v)
    (D := fun _ => D \ {z₀}) hT (hJ.comp fun _ : Unit => i) (fun _ => hv) hK fun _ w hw => hvK w hw
  obtain ⟨C₂, hC₂⟩ := hder 2
  set m := max ρ₀ 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hlip : IsScaleLipschitz S (D \ {z₀}) (4 * (C₂ * m ^ 2)) 1 ρ := by
    refine isScaleLipschitz_of_norm_iteratedFDerivWithin_two_le hsc hSu hv.isOpen
      ((hv.contDiffOn_embedding hT.contMDiff).of_le (WithTop.coe_le_coe.2 le_top)) le_rfl
      fun w hw M hM hwD hgr => ?_
    have hM0 : 0 < M := one_pos.trans_le hM
    have hsub : closedBall w (ρ₀ / (m * M)) ⊆ closedBall w (1 / M) := by
      refine closedBall_subset_closedBall ?_
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      rw [div_le_one hm0]
      exact le_max_left _ _
    have := hC₂ () w hw (m * M) (one_le_mul_of_one_le_of_one_le hm1 hM) (hsub.trans hwD)
      fun p hp => (hgr p ⟨hp.1, hsub hp.2⟩).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM0.le hm1) two_pos.le)
    rw [mul_pow, ← mul_assoc] at this
    exact this
  set L := 4 * (C₂ * m ^ 2)
  have hq := gradientQuantum_pos L
  set q := min (gradientQuantum L) ((η / 4) ^ 4 / (4 * (8 * |L| + 16) ^ 2)) with hqdef
  have hq0 : 0 < q := lt_min hq (by positivity)
  obtain ⟨R₁, hR₁, hR₁r, hR₁E⟩ := exists_small_setLIntegral_closedBall hr hE
    (η := ENNReal.ofReal q) (ENNReal.ofReal_pos.2 hq0).ne'
  obtain ⟨R₂, hR₂, hR₂D⟩ := Metric.isOpen_iff.1 hD z₀ hz
  set R := min (min R₁ R₂) 1 with hRdef
  have hR : 0 < R := lt_min (lt_min hR₁ hR₂) one_pos
  set D' := (D \ {z₀}) ∩ ball z₀ R
  have hlip' : IsScaleLipschitz S D' L 1 ρ := fun w hw r hr hr1 hwD =>
    hlip w hw r hr hr1 (hwD.trans inter_subset_left)
  have hcont : ContinuousOn ρ (S ∩ D') :=
    (continuousOn_norm_fderivWithin_inter hSu hv.isOpen
      ((hv.contDiffOn_embedding hT.contMDiff).of_le (WithTop.coe_le_coe.2 le_top))).mono
      (inter_subset_inter_right _ inter_subset_left)
  have hsmall : ∀ w ∈ S, ∀ s : ℝ, closedBall w s ⊆ D' →
      ∫ p in S ∩ closedBall w s, ρ p ^ 2 < q := by
    intro w _ s hs
    rw [setIntegral_sq_norm_fderivWithin_strip (e ∘ v)
      (hcont.mono (inter_subset_inter_right _ hs))]
    have h1 : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall w s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v) p‖ ^ 2) < ENNReal.ofReal q := by
      refine lt_of_le_of_lt (lintegral_mono_set (inter_subset_inter_right _ ?_)) hR₁E
      exact hs.trans (inter_subset_right.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)))))
    have h2 := (ENNReal.toReal_lt_toReal h1.ne_top ENNReal.ofReal_ne_top).2 h1
    rwa [ENNReal.toReal_ofReal hq0.le] at h2
  refine ⟨R / 2, by positivity, fun w hw hne hdist => ?_⟩
  have hd : 0 < dist w z₀ := dist_pos.2 hne
  have hd1 : dist w z₀ / 4 ≤ 1 := by linarith [min_le_right (min R₁ R₂) 1]
  have hsub : closedBall w (2 * (dist w z₀ / 4)) ⊆ D' := by
    intro p hp
    rw [mem_closedBall] at hp
    have h1 : dist p z₀ < R := by linarith [dist_triangle p w z₀]
    refine ⟨⟨hR₂D (h1.trans_le ((min_le_left _ _).trans (min_le_right _ _))), ?_⟩, h1⟩
    rintro (rfl : p = z₀)
    rw [dist_comm] at hp
    linarith
  have hkey := hlip'.pow_four_mul_pow_four_le_energy hasInnerDiscs_strip hSc hcont
    (fun p _ => norm_nonneg _) (by positivity) hd1 hd1
    (fun p hp hpD => (hsmall p hp _ hpD).trans_le (min_le_left _ _)) hw hsub
  have hlt := hsmall w hw (dist w z₀ / 4)
    ((closedBall_subset_closedBall (by linarith)).trans hsub)
  have h4 : (dist w z₀ / 4 * ρ w) ^ 4 ≤ (η / 4) ^ 4 := by
    refine hkey.trans ?_
    calc 4 * (8 * |L| + 16) ^ 2 * ∫ p in S ∩ closedBall w (dist w z₀ / 4), ρ p ^ 2
        ≤ 4 * (8 * |L| + 16) ^ 2 * ((η / 4) ^ 4 / (4 * (8 * |L| + 16) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_right _ _)) (by positivity)
      _ = (η / 4) ^ 4 := by field_simp
  have h5 := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  show dist w z₀ * ρ w ≤ η
  linarith

end FloerAnalysis
