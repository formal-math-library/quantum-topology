/-
Narrow contact tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Linearised

/-!
# Narrow contact tubes

The coordinates near a closed orbit can be restricted to smaller radii.  Their images are then near
the orbit, so they are disjoint for different orbits.

## Main results

* `EmbeddedContact.Flat.IsContactTube.mono`: smaller radii.
* `EmbeddedContact.Flat.IsContactTube.eventually_image_subset`: narrow tubes are near their axis.
* `EmbeddedContact.Flat.range_eq_of_apply_eq`: Reeb trajectories that meet have the same range.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

theorem IsContactTube.mono (h : IsContactTube α T ρ Ψ H) {r : ℝ} (hr : 0 < r) (hρ : r ≤ ρ) :
    IsContactTube α T r Ψ H where
  radius_pos := hr
  contMDiffOn := h.contMDiffOn.mono fun _ hp => hp.trans_le hρ
  eq_iff p q hp hq := h.eq_iff p q (hp.trans_le hρ) (hq.trans_le hρ)
  contDiff := h.contDiff
  periodic := h.periodic
  form_apply p v hp := h.form_apply p v (hp.trans_le hρ)
  apply_zero := h.apply_zero
  fderiv_zero := h.fderiv_zero

/-- Narrow tubes are near their axis. -/
theorem IsContactTube.eventually_image_subset (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    {U : Set M} (hU : IsOpen U) (hΨ : ∀ t, Ψ (t, 0) ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Ψ '' {p | ‖p.2‖ < r} ⊆ U := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 T, Ψ (t, z) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (ContinuousAt.comp (f := Prod.swap) (x := ((0 : ℂ), t))
        (h.contMDiffAt (h.norm_axis_lt t)).continuousAt continuous_swap.continuousAt).eventually
        (hU.mem_nhds (hΨ t))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε h.radius_pos)] with r hr
  rintro _ ⟨p, hp, rfl⟩
  have hp' : ‖p.2‖ < min ε ρ := lt_of_lt_of_le hp hr.2
  have h3 : Ψ p = Ψ (toIcoMod hT 0 p.1, p.2) :=
    (h.eq_iff p (toIcoMod hT 0 p.1, p.2) (hp'.trans_le (min_le_right _ _))
      (hp'.trans_le (min_le_right _ _))).2 ⟨rfl, -toIcoDiv hT 0 p.1, by
        simp [toIcoMod, sub_eq_add_neg]⟩
  have h4 := toIcoMod_mem_Ico hT 0 p.1
  rw [zero_add] at h4
  exact h3 ▸ h2 (by simpa using hp'.trans_le (min_le_left _ _)) _ (Ico_subset_Icc_self h4)

/-- Reeb trajectories through the same point have the same range. -/
theorem range_eq_of_apply_eq [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ γ' : ℝ → M}
    (hγ : IsReebTrajectory α γ) (hγ' : IsReebTrajectory α γ') {t t' : ℝ} (h : γ t = γ' t') :
    range γ = range γ' := by
  have h1 : γ ∘ (· + t) = γ' ∘ (· + t') :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (Reeb.contMDiff_field hα hφ)
      ((Reeb.isMIntegralCurve_field hα hγ).comp_add t)
      ((Reeb.isMIntegralCurve_field hα hγ').comp_add t') (by simpa using h)
  rw [← (add_right_surjective t).range_comp, h1, (add_right_surjective t').range_comp]

end EmbeddedContact.Flat
