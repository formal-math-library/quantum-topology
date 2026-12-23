/-
Coordinates for the mean value of a many-valued holomorphic function.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.QuasiconformalChange
import Canon.Lemmas.MeasurableRiemannMapping.AreaFormula
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Coordinates for the mean value

The almost complex structure at the mean value of a many-valued function gives a measurable complex
structure of the disc. In its quasiconformal coordinates it is standard there.

## Main results

* `EmbeddedContact.IsManyValued.exists_homeomorph`: these coordinates.
-/

open Complex MeasureTheory Metric Set Filter Topology
open MeasurableRiemann
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r : ℝ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- **Coordinates** in which the structure is standard at the mean value. -/
theorem IsManyValued.exists_homeomorph (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) :
    ∃ (χ : ℂ ≃ₜ ℂ) (K₁ r₁ : ℝ) (g₁ : ℂ → ℝ) (a₁ c₁ : ℂ → ℂ → ℂ →L[ℝ] ℂ)
      (y₁' : ℂ → Fin N → ℂ →L[ℝ] ℂ), χ 0 = 0 ∧ 0 < r₁ ∧ MapsTo χ (ball 0 r₁) (ball 0 r) ∧
      IsManyValued K₁ (ball 0 r₁) g₁ a₁ c₁ (fun x => y (χ x)) y₁' ∧
      ∀ᵐ x, x ∈ ball 0 r₁ → ∀ v, a₁ x ((N : ℂ)⁻¹ * ∑ i, y (χ x) i) v = I * v := by
  classical
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.isFibred.norm_le 0 0)
  set f : ℂ → ℂ := (ball 0 r).piecewise (fun w => (N : ℂ)⁻¹ * ∑ i, y w i) 0
  have hf : Measurable f := ContinuousOn.measurable_piecewise
    (continuousOn_const.mul (h.continuousOn id continuous_id)) continuousOn_const measurableSet_ball
  have hA : ∀ v, Measurable fun w => a w (f w) v := fun v => by
    have h1 : ∀ w, Continuous fun z => a w z v := fun w =>
      (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun z z' => by
        rw [dist_eq_norm, dist_eq_norm]
        exact h.isFibred.norm_sub_le w z z').continuous.clm_apply continuous_const
    exact (measurable_uncurry_of_continuous_of_measurable h1
      fun z => h.isFibred.measurable_left z v).comp (hf.prodMk measurable_id)
  obtain ⟨μ, hμ, hμk, hμA⟩ := exists_beltramiCoefficient hA (fun w => h.isFibred.apply_apply w _)
    (fun w => h.isFibred.pos w _) fun w => h.isFibred.norm_le w _
  have h₀ : 0 ≤ K / (K + 1) := by positivity
  have h₁ : K / (K + 1) < 1 := (div_lt_one (add_pos_of_nonneg_of_pos hK zero_lt_one)).2
      (lt_add_one K)
  obtain ⟨F, p, hF0, hF1, hF⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁ hμ.aestronglyMeasurable
    (.of_forall hμk)
  obtain ⟨q, hq, hq0, hpq⟩ : ∃ q : ℂ → ℂ, Measurable q ∧ (∀ w, q w ≠ 0) ∧ p =ᵐ[volume] q := by
    obtain ⟨p', hp', hpp'⟩ :=
      (locallyIntegrable_of_memLp_compacts hF.memLp_left).aestronglyMeasurable
    refine ⟨fun w => if p' w = 0 then 1 else p' w, Measurable.ite
      (hp'.measurable (measurableSet_singleton 0)) measurable_const hp'.measurable, fun w => ?_, ?_⟩
    · dsimp only
      split_ifs with h0
      exacts [one_ne_zero, h0]
    · filter_upwards [hpp', IsNormalisedQC.ae_ne_zero h₀ h₁ hμ.aestronglyMeasurable (.of_forall hμk)
        hF0 hF1 hF] with w hw hw0
      rw [if_neg (hw ▸ hw0), hw]
  have hF' : HasWeakWirtinger F q fun w => μ w * q w :=
    hF.congr hpq (hpq.mono fun w hw => by simp only [hw])
  have hχ0 : F.symm 0 = 0 := by rw [F.symm_apply_eq, hF0]
  obtain ⟨r₁, hr₁, hmaps⟩ := Metric.mem_nhds_iff.1 (F.symm.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (show F.symm 0 ∈ ball 0 r by rw [hχ0]; exact mem_ball_self hr)))
  obtain ⟨K₁, g₁, c₁, y₁', hy⟩ := h.exists_quasiconformal hr h₀ h₁ hμ hμk hq hq0 hF0 hF1 hF' hmaps
  refine ⟨F.symm, K₁, r₁, g₁, _, c₁, y₁', hχ0, hr₁, hmaps, hy, .of_forall fun x hx v => ?_⟩
  set w := F.symm x
  have hfw : f w = (N : ℂ)⁻¹ * ∑ i, y w i := piecewise_eq_of_mem _ _ _ (hmaps hx)
  set u := beltramiInverse (μ w) (q w) v
  have hu : beltramiMap (μ w) (q w) u = v := beltramiMap_beltramiInverse (hμk w) h₁ (hq0 w) v
  have h1 := hμA w u
  rw [hfw] at h1
  change beltramiMap (μ w) (q w) (a w _ u) = I * v
  rw [← hu, beltramiMap_apply, beltramiMap_apply]
  linear_combination q w * h1

end EmbeddedContact
