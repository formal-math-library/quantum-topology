/-
Bounds on all derivatives of strip solutions with small energy on small discs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Estimates
import Canon.Lemmas.FloerAnalysis.CPT.GradientBound

/-!
# Derivative bounds from small local energy

Solutions with values in a compact set, whose energies on small discs are uniformly small, have
bounds on the derivatives of every order at a given distance from the ends of their domains,
independently of the solution and of the structure.

## Main results

* `FloerAnalysis.exists_deriv_bound_of_small_energy`: the bounds.
* `FloerAnalysis.exists_deriv_bounds_on_strip`: the bounds for solutions on the whole strip.
-/

open Set Metric MeasureTheory
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : ι → Set (ℝ × ℝ)} {v : ι → ℝ × ℝ → X}

omit [FiniteDimensional ℝ E] in
/-- The image in the ambient space of a solution is smooth on its part of the strip. -/
theorem IsStripSolution.contDiffOn_embedding
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ J D v)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) :
    ContDiffOn ℝ ∞ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ ∩ D) := by
  rw [inter_comm]
  exact contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn h.contMDiffOn)

/-- **Bounds on all derivatives from small local energy.** -/
theorem exists_deriv_bound_of_small_energy (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) (D i) (v i))
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ i, ∀ z ∈ D i ∩ Icc (0 : ℝ) 1 ×ˢ univ, v i z ∈ K)
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, closedBall z s ⊆ D i → ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v i) w‖ ^ 2) ≤ ENNReal.ofReal η)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z r ⊆ D i →
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  obtain ⟨ρ, hρ, h⟩ := exists_scaled_deriv_bound_center hT hJ hv hK hvK
  obtain ⟨C₂, hC₂⟩ := h 2
  set m := max ρ 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hsc : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := (convex_Icc _ _).prod convex_univ
  have hsu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ
  have hlip : ∀ i, IsScaleLipschitz (Icc (0 : ℝ) 1 ×ˢ univ) (D i) (4 * (C₂ * m ^ 2)) 1
      fun w => ‖fderivWithin ℝ (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ := by
    intro i
    refine isScaleLipschitz_of_norm_iteratedFDerivWithin_two_le hsc hsu (hv i).isOpen
      (((hv i).contDiffOn_embedding hT.contMDiff).of_le (WithTop.coe_le_coe.2 le_top)) le_rfl
      fun z hz M hM hD hgr => ?_
    have hM0 : 0 < M := one_pos.trans_le hM
    have hsub : closedBall z (ρ / (m * M)) ⊆ closedBall z (1 / M) := by
      refine closedBall_subset_closedBall ?_
      rw [div_mul_eq_div_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      rw [div_le_one hm0]
      exact le_max_left _ _
    have := hC₂ i z hz (m * M) (one_le_mul_of_one_le_of_one_le hm1 hM) (hsub.trans hD)
      fun p hp => (hgr p ⟨hp.1, hsub hp.2⟩).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM0.le hm1) two_pos.le)
    rw [mul_pow, ← mul_assoc] at this
    exact this
  obtain ⟨G, _, _, -, hG⟩ := exists_gradient_bound (fun i => (hv i).isOpen)
    (fun i => ((hv i).contDiffOn_embedding hT.contMDiff).of_le
      (WithTop.coe_le_coe.2 le_top)) one_pos hlip hsmall (half_pos hr)
  obtain ⟨Ck, hCk⟩ := h k
  set M := max (max G 1) (2 * ρ / r) with hM
  have hM1 : 1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM0 : 0 < M := one_pos.trans_le hM1
  have hρM : ρ / M ≤ r / 2 := by
    have h1 : 2 * ρ / r ≤ M := le_max_right _ _
    rw [div_le_iff₀ hr] at h1
    rw [div_le_div_iff₀ hM0 two_pos]
    linarith
  refine ⟨Ck * M ^ k, fun i z hz hD => hCk i z hz M hM1
    ((closedBall_subset_closedBall (by linarith)).trans hD) fun p hp => ?_⟩
  refine ((hG i p hp.1 ((closedBall_subset_closedBall' ?_).trans hD)).1).trans ?_
  · linarith [mem_closedBall.1 hp.2]
  · linarith [(le_max_left G 1).trans (le_max_left (max G 1) (2 * ρ / r))]

/-- For solutions on the whole strip in a compact manifold the bounds hold everywhere. -/
theorem exists_deriv_bounds_on_strip [CompactSpace X] (hT : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : IsStructureFamily T₀ T₁ J) (hv : ∀ i, IsStripSolution T₀ T₁ (J i) univ (v i))
    (hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, closedBall z s ⊆ univ → ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v i) w‖ ^ 2) ≤ ENNReal.ofReal η) :
    ∃ C : ℕ → ℝ, ∀ i, ∀ k, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖iteratedFDerivWithin ℝ k (e ∘ v i) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C k := by
  choose C hC using exists_deriv_bound_of_small_energy hT hJ hv isCompact_univ
    (fun i z _ => mem_univ _) hsmall one_pos
  exact ⟨C, fun i k z hz => hC k i z hz (subset_univ _)⟩

end FloerAnalysis
