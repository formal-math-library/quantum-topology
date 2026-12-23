/-
Continuous families of strips in gauges have fixed ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.CarriedFrame
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.Regauge

/-!
# Continuous families of strips in gauges

In gauges with the same ends that vary continuously, a continuous family of strips has fixed ends.

## Main results

* `FloerAnalysis.Orientation.isSteadyRepFamily_withFrame`
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FarFloer.Signs
open SeidelSmith.StripIndex (IsEndBasis IsStripGauge endLimit_gauge)

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {r : ℝ → StripRep d X} {σ : ℤˣ}
  {G : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The changed frames of a continuous family tend uniformly to their common limit. -/
theorem exists_gauge_late (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) (hu : StripRep.HasUniformEnd r z σ)
    (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ) (hGc : IsSupContinuous G (Icc 0 1))
    (hGb : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip, ‖G τ p‖ ≤ C)
    (hG : ∀ τ ∈ Icc (0 : ℝ) 1, EndLimit (fun p => (r τ).frameInChart z p * G τ p) H σ) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      ‖(r τ).frameInChart z p * G τ p - H p.1‖ ≤ ε := by
  obtain ⟨l, hlc, hlu, hle⟩ := exists_family_endLimit hr hc hu he
  have hu' (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) (s) (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (l (τ, s)) :=
    hlu (τ, s) ⟨hτ, hs⟩
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hlc
  obtain ⟨Λ, hΛ0, hΛ⟩ := hGc.exists_bound isCompact_Icc hGb
  have hlc' : IsSupContinuous (fun τ p => l (τ, p.1)) (Icc 0 1) := fun τ₀ hτ₀ ε hε => by
    obtain ⟨v, hv, hv'⟩ := isCompact_Icc.mem_uniformity_of_prod (f := fun τ s => l (τ, s)) hlc hτ₀
      (Metric.dist_mem_uniformity hε)
    filter_upwards [hv] with τ hτ p hp
    exact (dist_eq_norm (l (τ, p.1)) (l (τ₀, p.1))) ▸ (hv' τ hτ p.1 hp.1).le
  have hW : IsSupContinuous (fun τ p => l (τ, p.1) * G τ p) (Icc 0 1) := hlc'.mul hGc
    (fun τ hτ => ⟨L, fun p hp => hL (τ, p.1) ⟨hτ, hp.1⟩⟩) hGb
  obtain ⟨R₁, h₁⟩ := hW.exists_late isCompact_Icc (l := H) (σ := σ) (fun τ hτ => by
    obtain ⟨hl, R, hR⟩ := hle τ hτ
    refine ((EndLimit.of_fst hl.contDiffOn_limit σ).mul (((hl.inverse (hu' τ hτ)).mul
      (hG τ hτ)).congr (T₀ := R) (g := G τ) fun p hp hpR => ?_)).congr_limit fun s hs => ?_
    · rw [← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse ((hr τ hτ).2.1 p hp)
        (hR p hp hpR)), one_mul]
    · exact (Ring.mul_inverse_cancel_left _ _ (hu' τ hτ s hs)).symm) (half_pos hε)
  obtain ⟨R₂, h₂⟩ := exists_frame_late hu (fun τ hτ => (hle τ hτ).1)
    (show 0 < ε / (2 * (Λ + 1)) by positivity)
  refine ⟨max R₁ R₂, fun τ hτ p hp hpR => ?_⟩
  have e₁ := h₁ τ hτ p hp ((le_max_left _ _).trans hpR)
  have e₂ := h₂ τ hτ p hp ((le_max_right _ _).trans hpR)
  rw [show (r τ).frameInChart z p * G τ p - H p.1 =
    ((r τ).frameInChart z p - l (τ, p.1)) * G τ p + (l (τ, p.1) * G τ p - H p.1) by
      rw [sub_mul]
      abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul e₂ ((hΛ τ hτ p hp).trans (by linarith : Λ ≤ Λ + 1)) (norm_nonneg _)
      (by positivity))) e₁).trans_eq ?_)
  field_simp
  ring

/-- **A continuous family in gauges** with the same ends that vary continuously has fixed ends. -/
theorem isSteadyRepFamily_withFrame (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ)
    (hc : StripRep.IsContinuousFamily r x y) {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {θm θp : Fin d → ℝ} (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp)
    (hGc : IsSupContinuous G (Icc 0 1))
    (hG : ∀ τ ∈ Icc (0 : ℝ) 1, IsStripGauge (r τ) x y Bm Bp θm θp (G τ))
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsPotential θm θp S) :
    IsSteadyRepFamily φ fun τ => withFrame (r τ) (G τ) S := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ C, ∀ p ∈ strip, ‖G τ p‖ ≤ C := by
    obtain ⟨R, l, hR, hlu, -, hl, -⟩ := exists_rep_end (hr τ hτ) (hr τ hτ).2.2.2.2.2.1
    obtain ⟨R', l', hR', hlu', -, hl', -⟩ := exists_rep_end (hr τ hτ) (hr τ hτ).2.2.2.2.2.2
    obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits (hG τ hτ).contDiffOn
      (endLimit_gauge (hr τ hτ) ⟨R', hR'⟩ hl' hlu' (hG τ hτ).right)
      (endLimit_gauge (hr τ hτ) ⟨R, hR⟩ hl hlu (hG τ hτ).left)).2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have hend {z : X} {σ : ℤˣ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ}
      (hu : StripRep.HasUniformEnd r z σ) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z σ)
      (hl : ∀ τ ∈ Icc (0 : ℝ) 1, EndLimit (fun p => (r τ).frameInChart z p * G τ p)
        (fun s => B * TR.endRotation θ s) σ) (hS : EndLimit S (fun _ => diagI θ) σ) :
      StripRep.HasUniformEnd (fun τ => withFrame (r τ) (G τ) S) z σ := fun ε hε => by
    obtain ⟨R₁, h₁⟩ := hu ε hε
    obtain ⟨R₂, h₂⟩ := exists_gauge_late hr hc hu he hGc hb hl (show 0 < ε / 3 by positivity)
    obtain ⟨R₃, h₃⟩ := hS.exists_norm_sub_le (show 0 < ε / 3 by positivity)
    have key {a b c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        (h : ‖a - c‖ ≤ ε / 3) (h' : ‖b - c‖ ≤ ε / 3) : ‖a - b‖ < ε :=
      ((norm_sub_le_norm_sub_add_norm_sub a c b).trans
        (add_le_add h (norm_sub_rev c b ▸ h'))).trans_lt (by linarith)
    refine ⟨max R₁ (max R₂ R₃), fun τ hτ s hs t t' ht ht' => ?_⟩
    obtain ⟨k₁, k₂, -⟩ := h₁ τ hτ s hs t t' ((le_max_left _ _).trans ht)
      ((le_max_left _ _).trans ht')
    have ht := max_le_iff.1 ((le_max_right _ _).trans ht)
    have ht' := max_le_iff.1 ((le_max_right _ _).trans ht')
    have hp (t : ℝ) : (s, t) ∈ strip := ⟨hs, mem_univ _⟩
    exact ⟨k₁, k₂, key (h₂ τ hτ _ (hp t) ht.1) (h₂ τ hτ _ (hp t') ht'.1),
      key (h₃ _ (hp t) ht.2) (h₃ _ (hp t') ht'.2)⟩
  refine ⟨fun τ hτ => (isNormalStrip_of_gauge (q := withFrame (r τ) (G τ) S) (hr τ hτ) (hG τ hτ)
      hx hy (fun p _ => ⟨rfl, rfl, rfl⟩) hS).isOver,
    ⟨?_, hS.contDiffOn.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2,
      hend hc.2.2.1 (fun τ hτ => (hr τ hτ).2.2.2.2.2.1) (fun τ hτ => (hG τ hτ).left)
        hS.endLimit_left,
      hend hc.2.2.2 (fun τ hτ => (hr τ hτ).2.2.2.2.2.2) (fun τ hτ => (hG τ hτ).right)
        hS.endLimit_right⟩, fun _ _ => rfl,
    fun τ hτ l h => (hG τ hτ).left.congr_limit (h.unique (hG 0 h0).left),
    fun τ hτ l h => (hG τ hτ).right.congr_limit (h.unique (hG 0 h0).right)⟩
  exact hc.1.comp (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1, G a.1 a.2.1 a.2.2))
    (continuous_fst.continuousOn.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      (((hGc.continuousOn fun τ hτ => (hG τ hτ).contDiffOn.continuousOn).comp
        (f := fun a : ℝ × (ℝ × ℝ) × (Fin d → ℂ) => (a.1, a.2.1)) (by fun_prop)
        fun a ha => ⟨ha.1, ha.2.1⟩).clm_apply (by fun_prop))))
    fun a ha => ⟨ha.1, ha.2.1, mem_univ _⟩

end FloerAnalysis.Orientation
