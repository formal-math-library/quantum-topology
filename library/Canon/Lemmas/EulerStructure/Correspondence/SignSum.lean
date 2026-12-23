/-
The signed number of zeros of a map depends only on the map off a compact set.
-/
import Canon.Lemmas.Analysis.JacobianDegree

/-!
# The signed number of zeros of a map

A zero of a smooth map of a finite-dimensional space to itself at which the derivative is
invertible counts with the sign of the determinant of the derivative.  Two maps which agree off a
compact set, have no zeros there, and have only such zeros on the compact set have the same number
of zeros, counted with signs: the integral which computes the degree is continuous along the
segment between the two maps.

## Main results

* `Degree.finsum_sign_eq`: the signed numbers of zeros agree.
-/

open MeasureTheory Metric Set Filter Module
open scoped Topology ContDiff

noncomputable section

namespace Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The degree over a ball counts the zeros with signs. -/
theorem finsum_sign_eq_of_forall_integral [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {U K : Set E} {F : E → E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) {r : ℝ} (hr : 0 < r)
    (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    (hreg : ∀ x ∈ K ∩ F ⁻¹' {0}, (fderiv ℝ F x).det ≠ 0) {k : ℤ}
    (hk : ∀ h : E → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 r →
      ∫ x in U, (fderiv ℝ F x).det * h (F x) ∂μ = k * ∫ y, h y ∂μ) :
    ∑ᶠ x ∈ K ∩ F ⁻¹' {0}, (SignType.sign (fderiv ℝ F x).det : ℤ) = k := by
  obtain ⟨φ, hφ, hφs, hφ0, hφk⟩ := exists_bump_sum_sign μ hU hK hKU hF hbig
    (mem_ball_self (by positivity)) hreg
  have h := hk φ hφ (IsCompact.of_isClosed_subset (isCompact_closedBall 0 (r / 4))
    (isClosed_tsupport φ) hφs) (hφs.trans (closedBall_subset_ball (by linarith)))
  rw [← integral_indicator hU.measurableSet] at h
  exact_mod_cast mul_right_cancel₀ hφ0.ne' (hφk.symm.trans h)

/-- **The signed number of zeros.**  Two smooth maps which agree off a compact subset `K` of an
open set and have no zeros there have the same number of zeros in `K`, counted with the signs of
the determinants of the derivatives, if these do not vanish at the zeros. -/
theorem finsum_sign_eq {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {F G : E → E} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hFG : ∀ x ∈ U, x ∉ K → F x = G x) (h0 : ∀ x ∈ U, x ∉ K → F x ≠ 0)
    (hF0 : ∀ x ∈ K ∩ F ⁻¹' {0}, (fderiv ℝ F x).det ≠ 0)
    (hG0 : ∀ x ∈ K ∩ G ⁻¹' {0}, (fderiv ℝ G x).det ≠ 0) :
    ∑ᶠ x ∈ K ∩ F ⁻¹' {0}, (SignType.sign (fderiv ℝ F x).det : ℤ) =
      ∑ᶠ x ∈ K ∩ G ⁻¹' {0}, (SignType.sign (fderiv ℝ G x).det : ℤ) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (finBasis ℝ E).addHaar
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K₂, hK₂, hKK₂, hK₂K₁⟩ := exists_compact_between hK isOpen_interior hKK₁
  set V := interior K₁
  have hVU : V ⊆ U := interior_subset.trans hK₁U
  have hK₂K : K ⊆ K₂ := hKK₂.trans interior_subset
  -- a lower bound off `K₂`
  obtain ⟨r, hr, hbig⟩ : ∃ r > 0, ∀ x ∈ V, x ∉ K₂ → r ≤ ‖F x‖ := by
    have hC : IsCompact (K₁ \ interior K₂) := hK₁.diff isOpen_interior
    have hc : ContinuousOn (fun x => ‖F x‖) (K₁ \ interior K₂) :=
      (hF.continuousOn.mono (sdiff_subset.trans hK₁U)).norm
    rcases (K₁ \ interior K₂).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx hx' => ?_⟩
      exact absurd (he.le ⟨interior_subset hx, fun h => hx' (interior_subset h)⟩) (notMem_empty x)
    · obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne hc
      refine ⟨‖F x₀‖, norm_pos_iff.2 (h0 x₀ (hK₁U hx₀.1) fun h => hx₀.2 (hKK₂ h)),
        fun x hx hx' => hmin ⟨interior_subset hx, fun h => hx' (interior_subset h)⟩⟩
  -- the segment of maps
  let P : ℝ → E → E := fun t x => F x + t • (G x - F x)
  have hP : ∀ t, ContDiffOn ℝ ∞ (P t) V := fun t =>
    (hF.mono hVU).add (contDiffOn_const.smul ((hG.mono hVU).sub (hF.mono hVU)))
  have hPF : ∀ t, ∀ x ∈ V, x ∉ K₂ → P t x = F x := fun t x hx hx' => by
    simp [P, hFG x (hVU hx) fun h => hx' (hK₂K h)]
  have hPbig : ∀ t, ∀ x ∈ V, x ∉ K₂ → r ≤ ‖P t x‖ := fun t x hx hx' =>
    (hPF t x hx hx').symm ▸ hbig x hx hx'
  choose k hk using fun t => exists_int_setIntegral_det_fderiv_mul_comp μ isOpen_interior hK₂
    hK₂K₁ (hP t) hr (hPbig t)
  let ψ : ContDiffBump (0 : E) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hψs : tsupport (ψ : E → ℝ) ⊆ ball 0 r := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by simp [ψ]; linarith)
  have hψpos : 0 < ∫ y, ψ y ∂μ := ψ.integral_pos
  -- the integral depends continuously on the parameter
  have hdF : ∀ x ∈ V, DifferentiableAt ℝ F x := fun x hx =>
    (hF.contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt (by simp)
  have hdG : ∀ x ∈ V, DifferentiableAt ℝ G x := fun x hx =>
    (hG.contDiffAt (hU.mem_nhds (hVU hx))).differentiableAt (by simp)
  have hdP : ∀ t, ∀ x ∈ V, fderiv ℝ (P t) x = fderiv ℝ F x + t • (fderiv ℝ G x - fderiv ℝ F x) :=
    fun t x hx => ((hdF x hx).hasFDerivAt.add
      (((hdG x hx).hasFDerivAt.sub (hdF x hx).hasFDerivAt).const_smul t)).fderiv
  let f : ℝ → E → ℝ := fun t => density V (P t) ψ
  have hf : Continuous (Function.uncurry f) := by
    have h := continuous_indicator_of_eq_zero (X := ℝ × E) (Y := ℝ) (U := univ ×ˢ V)
      (K := univ ×ˢ K₂)
      (f := fun q => (fderiv ℝ F q.2 + q.1 • (fderiv ℝ G q.2 - fderiv ℝ F q.2)).det *
        ψ (F q.2 + q.1 • (G q.2 - F q.2)))
      (isOpen_univ.prod isOpen_interior) (isClosed_univ.prod hK₂.isClosed)
      (prod_mono le_rfl hK₂K₁) ?_ ?_
    · refine h.congr fun q => ?_
      by_cases hq : q.2 ∈ V
      · rw [indicator_of_mem (show q ∈ univ ×ˢ V from ⟨trivial, hq⟩)]
        simp only [Function.uncurry, f, density, indicator_of_mem hq, hdP q.1 q.2 hq, P]
      · rw [indicator_of_notMem (fun h => hq h.2)]
        simp only [Function.uncurry, f, density, indicator_of_notMem hq]
    · have hsnd : MapsTo (Prod.snd : ℝ × E → E) (univ ×ˢ V) V := fun q hq => hq.2
      have hcF := ((hF.mono hVU).continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).comp
        continuousOn_snd hsnd
      have hcG := ((hG.mono hVU).continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).comp
        continuousOn_snd hsnd
      have hcF' := (hF.mono hVU).continuousOn.comp continuousOn_snd hsnd
      have hcG' := (hG.mono hVU).continuousOn.comp continuousOn_snd hsnd
      exact (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hcF.add (continuousOn_fst.smul (hcG.sub hcF)))).mul
        (ψ.continuous.comp_continuousOn (hcF'.add (continuousOn_fst.smul (hcG'.sub hcF'))))
    · rintro ⟨t, x⟩ ⟨-, hx⟩ hx'
      have h1 := hPbig t x hx fun h => hx' ⟨trivial, h⟩
      have h2 : ψ (P t x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        not_lt.2 h1 (mem_ball_zero_iff.1 (hψs h))
      show _ * ψ (P t x) = 0
      rw [h2, mul_zero]
  have hI : ∀ t, ∫ x in K₂, f t x ∂μ = k t * ∫ y, ψ y ∂μ := fun t => by
    rw [← hk t ψ ψ.contDiff ψ.hasCompactSupport hψs,
      ← integral_indicator isOpen_interior.measurableSet]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      density_eq_zero (hPbig t) hψs hx
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    refine ((continuous_parametric_integral_of_continuous (μ := μ) hf hK₂).div_const
      (∫ y, ψ y ∂μ)).congr fun t => ?_
    rw [hI, mul_div_cancel_right₀ _ hψpos.ne']
    rfl
  have hk01 : k 0 = k 1 := PreconnectedSpace.constant inferInstance hkc
  have hset : ∀ {Q : E → E}, (∀ x ∈ U, x ∉ K → Q x ≠ 0) →
      K₂ ∩ Q ⁻¹' {0} = K ∩ Q ⁻¹' {0} := fun hQ => Set.ext fun x =>
    ⟨fun h => ⟨by_contra fun h' => hQ x (hVU (hK₂K₁ h.1)) h' h.2, h.2⟩, fun h => ⟨hK₂K h.1, h.2⟩⟩
  have hP0 : P 0 = F := by funext x; simp [P]
  have hP1 : P 1 = G := by funext x; simp [P]
  have hG0' : ∀ x ∈ U, x ∉ K → G x ≠ 0 := fun x hx hx' => hFG x hx hx' ▸ h0 x hx hx'
  have hsF := finsum_sign_eq_of_forall_integral μ isOpen_interior hK₂ hK₂K₁ (hP 0) hr (hPbig 0)
    (by rw [hP0, hset h0]; exact hF0) (hk 0)
  have hsG := finsum_sign_eq_of_forall_integral μ isOpen_interior hK₂ hK₂K₁ (hP 1) hr (hPbig 1)
    (by rw [hP1, hset hG0']; exact hG0) (hk 1)
  rw [hP0, hset h0] at hsF
  rw [hP1, hset hG0'] at hsG
  rw [hsF, hsG, hk01]

end Degree
