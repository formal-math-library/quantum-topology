/-
The integrals of closed two-forms over families of discs.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormCount

/-!
# Integrals over families of discs

The integrals of a closed two-form over the discs of a connected family agree, if the boundaries of
the discs are off its support. So its integral over the whole family is the area of the base times
the number of intersections with one disc.

## Main results

* `EmbeddedContact.IsCountingForm.setIntegral_boxForm_eq`: the integrals over the discs.
* `EmbeddedContact.IsCountingForm.setIntegral_prod_boxForm_eq`: the integral over the family.
-/

open Complex MeasureTheory Metric Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ}
  {τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsCountingForm Z c τ)
  {Φ : ℂ × ℂ → ℝ × M} {W : Set (ℂ × ℂ)} (hW : IsOpen W)
  (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) {A : Set ℂ}
  (hAW : A ×ˢ closedBall 0 1 ⊆ W) (hZ : ∀ w ∈ A, ∀ z, ‖z‖ = 1 → Φ (w, z) ∉ Z)
include h hW hΦ hAW hZ

/-- The integral over one disc. -/
theorem IsCountingForm.setIntegral_boxForm_eq_of_eqOn {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {w : ℂ} (hw : w ∈ A)
    (hDΦ : EqOn D (fun z => Φ (w, z)) (closedBall 0 1)) :
    ∫ z in ball 0 1, boxForm Φ τ (w, z) ![(0, 1), (0, I)] = c D := by
  rw [h.eq_integral D hD fun z hz => ?_]
  · refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have h1 : (w, z) ∈ W := hAW ⟨hw, ball_subset_closedBall hz⟩
    have h2 : HasFDerivAt (fun z => (w, z)) _ z := hasFDerivAt_prodMk_right (𝕜 := ℝ) w z
    have h3 := discDensity_comp (τ := τ) (Ψ := fun z => (w, z))
      ((hΦ.contMDiffAt (hW.mem_nhds h1)).of_le (by simp)) h2.differentiableAt
    rw [h2.fderiv] at h3
    refine h3.symm.trans (discDensity_congr ?_)
    filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using (hDΦ (ball_subset_closedBall hz')).symm
  · rw [hDΦ (mem_closedBall_zero_iff.2 hz.le)]
    exact hZ w hw z hz

/-- **The integrals over the discs** of a connected family agree. -/
theorem IsCountingForm.setIntegral_boxForm_eq (hA : IsPreconnected A) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {w₀ : ℂ} (hw₀ : w₀ ∈ A)
    (hDΦ : EqOn D (fun z => Φ (w₀, z)) (closedBall 0 1)) {w : ℂ} (hw : w ∈ A) :
    ∫ z in ball 0 1, boxForm Φ τ (w, z) ![(0, 1), (0, I)] = c D := by
  rw [← h.setIntegral_boxForm_eq_of_eqOn hW hΦ hAW hZ hD hw₀ hDΦ]
  have hc : ContinuousOn (fun p => boxForm Φ τ p ![(0, 1), (0, I)]) W :=
    ((h.contDiffOn Φ W hW hΦ).continuousOn).eval_const _
  refine hA.constant_of_mapsTo (f := fun w => ∫ z in ball 0 1, boxForm Φ τ (w, z) ![(0, 1), (0, I)])
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
    (fun a ha => ?_) (fun a ha => ?_) hw hw₀
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨r, hr, hrW⟩ : ∃ r > 0, closedBall a r ×ˢ closedBall 0 1 ⊆ W := by
      obtain ⟨U, V, hU, -, haU, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
        (isCompact_closedBall (0 : ℂ) 1) hW ((prod_mono_left (singleton_subset_iff.2 ha)).trans hAW)
      obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (haU rfl))
      exact ⟨r, hr, (prod_mono hrU hV).trans hUV⟩
    obtain ⟨C, hC⟩ := ((isCompact_closedBall a r).prod (isCompact_closedBall 0 1))
      |>.exists_bound_of_continuousOn (hc.mono hrW)
    refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · filter_upwards [closedBall_mem_nhds a hr] with w hw
      exact (hc.comp (by fun_prop) fun z hz =>
        hrW ⟨hw, ball_subset_closedBall hz⟩).aestronglyMeasurable measurableSet_ball
    · filter_upwards [closedBall_mem_nhds a hr] with w hw
      exact (ae_restrict_mem measurableSet_ball).mono fun z hz =>
        hC _ ⟨hw, ball_subset_closedBall hz⟩
    · refine (ae_restrict_mem measurableSet_ball).mono fun z hz => ?_
      exact ContinuousAt.comp (f := fun w => (w, z)) (hc.continuousAt
        (hW.mem_nhds (hAW ⟨ha, ball_subset_closedBall hz⟩))) (by fun_prop)
  · have h1 : IsOpen {z | (a, z) ∈ W} := hW.preimage (by fun_prop)
    obtain ⟨g, hg, hgW, hg1⟩ := exists_contDiff_eventuallyEq_id h1 fun z hz => hAW ⟨ha, hz⟩
    refine ⟨_, (h.setIntegral_boxForm_eq_of_eqOn hW hΦ hAW hZ (D := fun z => Φ (a, g z)) ?_ ha
      fun z hz => ?_).symm⟩
    · exact contMDiffOn_univ.1 (hΦ.comp (contDiff_const.prodMk hg).contMDiff.contMDiffOn
        fun z _ => hgW z)
    · exact congrArg (fun z => Φ (a, z)) (hg1 z (mem_closedBall_zero_iff.1 hz)).eq_of_nhds

/-- **The integral over a family** of discs is the area of the base times the number of
intersections with one disc. -/
theorem IsCountingForm.setIntegral_prod_boxForm_eq (hA : IsPreconnected A) (hAm : MeasurableSet A)
    {K : Set ℂ} (hK : IsCompact K) (hAK : A ⊆ K) (hKW : K ×ˢ closedBall 0 1 ⊆ W) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {w₀ : ℂ} (hw₀ : w₀ ∈ A)
    (hDΦ : EqOn D (fun z => Φ (w₀, z)) (closedBall 0 1)) :
    IntegrableOn (fun p => boxForm Φ τ p ![(0, 1), (0, I)]) (A ×ˢ ball 0 1) ∧
      ∫ p in A ×ˢ ball 0 1, boxForm Φ τ p ![(0, 1), (0, I)] =
        MeasureTheory.volume.real A * c D := by
  have h1 : IntegrableOn (fun p => boxForm Φ τ p ![(0, 1), (0, I)]) (A ×ˢ ball 0 1) :=
    ((((h.contDiffOn Φ W hW hΦ).continuousOn.mono hKW).eval_const _).integrableOn_compact
      (hK.prod (isCompact_closedBall 0 1))).mono_set (prod_mono hAK ball_subset_closedBall)
  refine ⟨h1, (setIntegral_prod _ h1).trans ?_⟩
  rw [setIntegral_congr_fun hAm fun w hw =>
    h.setIntegral_boxForm_eq hW hΦ hAW hZ hA hD hw₀ hDΦ hw, setIntegral_const, smul_eq_mul]

end EmbeddedContact
