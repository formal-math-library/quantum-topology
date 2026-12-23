/-
The almost complex structure of a symplectisation in thin tubes about closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartBounds

/-!
# The structure of the symplectisation in thin tubes

In thin tubes about closed orbits the almost complex structure of the symplectisation has bounded
derivatives, so it is a change of itself.

## Main results

* `EmbeddedContact.tubeStructure_add_mul`: the structure in coordinates is periodic.
* `EmbeddedContact.exists_isTubeChange_self`: the structure is a change of itself.
-/

open EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The structure in coordinates near a closed orbit is periodic. -/
theorem tubeStructure_add_mul {τ ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (hΨ : IsContactTube α τ ρ Ψ H) (X : M → ℝ × Space →L[ℝ] ℝ × Space) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    (k : ℤ) : tubeStructure X Ψ (p.1 + k * τ, p.2) = tubeStructure X Ψ p := by
  have h1 : tubeDeriv 1 Ψ (p.1 + k * τ, p.2) = tubeDeriv 1 Ψ p :=
    congrArg (ContinuousLinearMap.prodMap _) (hΨ.modelDeriv_add_mul (t := p.1) hp k)
  rw [tubeStructure, tubeStructure, h1, ← (hΨ.eq_iff p (p.1 + k * τ, p.2) hp hp).2 ⟨rfl, k, rfl⟩]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The bounds for a changed structure with larger constants. -/
theorem IsTubeChange.mono {ι : Type*} {Ψ : ι → ℝ × ℂ → M} {C η δ : ℝ}
    {X X' : M → ℝ × Space →L[ℝ] ℝ × Space} (h : IsTubeChange Ψ C η δ X X') {C' η' : ℝ} (hC : C ≤ C')
    (hη : η ≤ η') : IsTubeChange Ψ C' η' δ X X' where
  eq_of_notMem := h.eq_of_notMem
  eq_zero := h.eq_zero
  norm_fderiv_le i p hp := (h.norm_fderiv_le i p hp).trans hC
  norm_sub_le i p w hp := (h.norm_sub_le i p w hp).trans (by gcongr)

variable {ι : Type*} [Finite ι] {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **The structure of the symplectisation is a change of itself** in thin tubes. -/
theorem exists_isTubeChange_self (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hτ : ∀ i, 0 < τ i) (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀,
      IsTubeChange Ψ C (2 * C) δ (complexStructure α J) (complexStructure α J) := by
  have key (i : ι) : ∃ C r : ℝ, 0 < r ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r →
      ‖fderiv ℝ (tubeStructure (complexStructure α J) (Ψ i)) p‖ ≤ C := by
    obtain ⟨r, ⟨hr, hrρ⟩, hi⟩ := exists_forall_isInvertible_tubeDeriv hα (hΨ i) (hτ i)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) r)
      ).exists_bound_of_continuousOn (f := fderiv ℝ (tubeStructure (complexStructure α J) (Ψ i)))
      (s := Icc 0 (τ i) ×ˢ closedBall 0 r) fun p hp => by
        have hpr := mem_closedBall_zero_iff.1 hp.2
        exact ((contDiffAt_tubeStructure (isStableStructure_of_isContactForm hα
          hJ).contDiffOn_chartStructure (hΨ i).contMDiffOn (hpr.trans_lt hrρ) (hi p hpr)
          ).fderiv_right (m := ∞) le_rfl).continuousAt.continuousWithinAt
    refine ⟨C, r, hr, fun p hp => ?_⟩
    have h1 : p = (toIcoMod (hτ i) 0 p.1, p.2) + ((toIcoDiv (hτ i) 0 p.1 : ℝ) * τ i, 0) := by
      have h2 := toIcoMod_add_toIcoDiv_zsmul (hτ i) 0 p.1
      rw [zsmul_eq_mul] at h2
      exact Prod.ext h2.symm (add_zero _).symm
    have h2 : (fun q => tubeStructure (complexStructure α J) (Ψ i)
        (q + ((toIcoDiv (hτ i) 0 p.1 : ℝ) * τ i, 0))) =ᶠ[𝓝 (toIcoMod (hτ i) 0 p.1, p.2)]
          tubeStructure (complexStructure α J) (Ψ i) := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
        (hp.trans hrρ)] with q hq
      rw [← tubeStructure_add_mul (hΨ i) _ hq (toIcoDiv (hτ i) 0 p.1)]
      exact congrArg _ (Prod.ext rfl (add_zero _))
    rw [h1, ← fderiv_comp_add_right, h2.fderiv_eq]
    have h3 := toIcoMod_mem_Ico (hτ i) 0 p.1
    rw [zero_add] at h3
    exact hC _ ⟨Ico_subset_Icc_self h3, mem_closedBall_zero_iff.2 hp.le⟩
  choose C r hr hC using key
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hC₀
  obtain ⟨δ₀, hδ₀r, hδ₀ : 0 < δ₀⟩ := ((eventually_all.2 fun i =>
    (eventually_le_nhds (hr i)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  have hle (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ₀) :
      ‖fderiv ℝ (tubeStructure (complexStructure α J) (Ψ i)) p‖ ≤ C₀ :=
    (hC i p (hp.trans_le (hδ₀r i))).trans (hC₀ i)
  refine ⟨C₀, δ₀, hδ₀, fun δ hδ => ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun i p hp => hle i p (hp.trans_le hδ), fun i p w hp => ?_⟩⟩
  have h2 (A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (hA : ‖A‖ ≤ C₀) :
      ‖(A (0, w) (0, 1, 0)).2.2‖ ≤ C₀ * ‖w‖ :=
    (norm_snd_snd_le A w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg w))
  refine ((_root_.norm_sub_le _ _).trans (add_le_add (h2 _ (hle i p (hp.trans_le hδ)))
    (h2 _ (hle i (p.1, 0) (by simpa))))).trans_eq ?_
  ring

end EmbeddedContact
