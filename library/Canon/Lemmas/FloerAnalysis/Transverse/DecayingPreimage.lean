/-
Decaying smooth preimages under a linearised operator that is onto `L^p`.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Canon.Lemmas.FloerAnalysis.Transverse.LinearRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Decaying preimages

When `∂ξ/∂s + J ∂ξ/∂t + B ξ` maps the sections of class `W^{1,p}` onto `L^p`, so does the
operator with the exponential weight `e^{δ √(1 + t²)}`, for small `δ`, surjectivity being an open
condition.  The weighted solution is smooth inside, and regularity of linear systems turns it into
a section that decays exponentially with all derivatives, for every such right-hand side.

## Main results

* `FloerAnalysis.Transverse.surjective_of_close`: surjectivity is an open condition.
* `FloerAnalysis.Transverse.exists_decaying_of_weighted`: taking the weight off a solution.
* `FloerAnalysis.Transverse.exists_decaying_preimage`: the decaying preimage.
-/

open Set MeasureTheory HeegaardFloer
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Transverse

/-- An operator close to one that is onto is onto. -/
theorem surjective_of_close {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {L : E →L[ℝ] F}
    (hL : Function.Surjective L) :
    ∃ η > 0, ∀ L' : E →L[ℝ] F, ‖L' - L‖ ≤ η → Function.Surjective L' := by
  obtain ⟨S, hS⟩ := L.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  set N : ℝ≥0 := S.nnnorm
  have hN : (0 : ℝ) < N := hS
  refine ⟨(N : ℝ)⁻¹ / 2, by positivity, fun L' hL' y => ?_⟩
  set c : ℝ≥0 := N⁻¹ / 2
  have hc : (c : ℝ) = (N : ℝ)⁻¹ / 2 := by simp [c]
  have happ : ApproximatesLinearOn L' L univ c := fun x _ z _ => by
    rw [show L' x - L' z - L (x - z) = (L' - L) (x - z) by simp [map_sub]; abel]
    exact ((L' - L).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hL'.trans hc.ge) (norm_nonneg _))
  obtain ⟨x, -, hx⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse S (b := 0)
    (ε := ‖y‖ / ((N : ℝ)⁻¹ - c)) (div_nonneg (norm_nonneg y) (by rw [hc]; linarith [inv_pos.2 hN]))
    (subset_univ _) (show y ∈ _ by
      rw [map_zero, mem_closedBall_zero_iff, mul_div_cancel₀]
      rw [hc]
      linarith [inv_pos.2 hN])
  exact ⟨x, hx⟩

/-- The weight `√(1 + t²)`. -/
def timeWeight (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2)

theorem abs_le_timeWeight (t : ℝ) : |t| ≤ timeWeight t := by
  rw [timeWeight, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])

theorem timeWeight_le (t : ℝ) : timeWeight t ≤ 1 + |t| := by
  rw [timeWeight, Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg t, sq_abs t]

theorem contDiff_timeWeight : ContDiff ℝ ∞ timeWeight :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity

/-- The derivative of the weight. -/
def timeSlope (t : ℝ) : ℝ :=
  t / timeWeight t

theorem hasDerivAt_timeWeight (t : ℝ) : HasDerivAt timeWeight (timeSlope t) t := by
  have h : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).const_add 1
  convert h.sqrt (by positivity) using 1
  · rfl
  · unfold timeSlope timeWeight
    field_simp

theorem abs_timeSlope_le (t : ℝ) : |timeSlope t| ≤ 1 := by
  have h : 0 < timeWeight t := Real.sqrt_pos.2 (by positivity)
  rw [timeSlope, abs_div, abs_of_pos h, div_le_one h]
  exact abs_le_timeWeight t

theorem contDiff_timeSlope : ContDiff ℝ ∞ timeSlope :=
  contDiff_id.div contDiff_timeWeight fun t => (Real.sqrt_pos.2 (by positivity)).ne'

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For small `δ` the operator with the weight `e^{δ √(1 + t²)}` is onto. -/
theorem exists_surjective_weighted (hp : 2 < p) (hp' : p ≠ ⊤)
    {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJc : ContinuousOn J strip)
    (hBc : ContinuousOn B strip) {C : ℝ} (hC : ∀ x ∈ strip, ‖J x‖ ≤ C ∧ ‖B x‖ ≤ C)
    (hsurj : Function.Surjective (TR.linOperator J B : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) :
    ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      Function.Surjective (TR.linOperator J (fun x => B x - (δ * timeSlope x.2) • J x) :
        TR.StripSections d p →L[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨η, hη, hclose⟩ := surjective_of_close hsurj
  refine ⟨η / (|C| + 1), by positivity, fun δ hδ hδε => hclose _ ?_⟩
  have hslope : ∀ x ∈ strip, ‖(δ * timeSlope x.2) • J x‖ ≤ η := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    calc δ * |timeSlope x.2| * ‖J x‖ ≤ η / (|C| + 1) * 1 * (|C| + 1) := by
          gcongr
          · exact abs_timeSlope_le _
          · linarith [(hC x hx).1, le_abs_self C]
      _ = η := by field_simp
  have hc : ContinuousOn (fun x => B x - (δ * timeSlope x.2) • J x) strip :=
    hBc.sub ((continuous_const.mul
      (contDiff_timeSlope.continuous.comp continuous_snd)).continuousOn.smul hJc)
  refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun ξ => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := CR.jet ξ) ?_
  have h₁ := TR.linOperator_ae_eq hJc hc ⟨|C| + η, fun x hx =>
    ⟨(hC x hx).1.trans (by linarith [le_abs_self C]), (norm_sub_le _ _).trans
      (add_le_add ((hC x hx).2.trans (le_abs_self C)) (hslope x hx))⟩⟩ ξ
  filter_upwards [h₁, TR.linOperator_ae_eq hJc hBc ⟨C, hC⟩ ξ,
    Lp.coeFn_sub (TR.linOperator J (fun x => B x - (δ * timeSlope x.2) • J x) ξ)
      (TR.linOperator J B ξ), CR.ae_mem_strip] with x h₁ h₂ h₃ hx
  rw [sub_apply, h₃, Pi.sub_apply, h₁, h₂, sub_apply]
  rw [show ∀ a b c e : Fin d → ℂ, a + b + (c - e) - (a + b + c) = -e from
    fun a b c e => by abel, norm_neg]
  exact (((δ * timeSlope x.2) • J x).le_opNorm _).trans
    (mul_le_mul (hslope x hx) (norm_fst_le _) (norm_nonneg _) hη.le)

/-- An admitted right-hand side with a small weight is in `L^p`. -/
theorem memLp_weighted (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ < ε →
      MemLp (fun x => Real.exp (δ * timeWeight x.2) • f x) p (volume.restrict strip) := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀⟩ := hf.2.2 0
  refine ⟨δ₀, hδ₀, fun δ hδ hδ₁ => ?_⟩
  have hwc : Continuous fun x : ℝ × ℝ => Real.exp (δ * timeWeight x.2) :=
    Real.continuous_exp.comp
      (continuous_const.mul (contDiff_timeWeight.continuous.comp continuous_snd))
  refine MemLp.of_le (TR.memLp_exp_decay (zero_lt_one.trans_le Fact.out).ne' hp'
      (Real.exp δ * |C₀|) (sub_pos.2 hδ₁))
    (CR.aestronglyMeasurable_strip (hwc.continuousOn.smul hf.2.1.continuousOn)) ?_
  filter_upwards [CR.ae_mem_strip] with x hx
  have h0 := hC₀ x hx
  rw [norm_iteratedFDerivWithin_zero] at h0
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.exp δ * |C₀| *
      Real.exp (-(δ₀ - δ) * |x.2|))]
  calc Real.exp (δ * timeWeight x.2) * ‖f x‖
      ≤ Real.exp (δ * (1 + |x.2|)) * (|C₀| * Real.exp (-δ₀ * |x.2|)) :=
        mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (timeWeight_le _) hδ.le))
          (h0.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.exp_pos _).le))
          (norm_nonneg _) (Real.exp_pos _).le
    _ = |C₀| * Real.exp (δ * (1 + |x.2|) + -δ₀ * |x.2|) := by rw [Real.exp_add]; ring
    _ = |C₀| * Real.exp (δ + -(δ₀ - δ) * |x.2|) := by ring_nf
    _ = Real.exp δ * |C₀| * Real.exp (-(δ₀ - δ) * |x.2|) := by rw [Real.exp_add]; ring

/-- A section of class `W^{1,p}` that the operator carries to a map smooth on the strip is smooth
inside and solves the equation there. -/
theorem contDiffOn_rep_of_linOperator_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : ContDiffOn ℝ ∞ J strip)
    (hB : ContDiffOn ℝ ∞ B strip) (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v)
    (hbd : ∃ C, ∀ x ∈ strip, ‖J x‖ ≤ C ∧ ‖B x‖ ≤ C) {g : ℝ × ℝ → Fin d → ℂ}
    (hg : ContDiffOn ℝ ∞ g strip) (hgp : MemLp g p (volume.restrict strip))
    {η : TR.StripSections d p} (hη : TR.linOperator J B η = hgp.toLp g) :
    ContDiffOn ℝ ∞ (CR.rep η) openStrip ∧ ∀ z ∈ openStrip,
      fderiv ℝ (CR.rep η) z (1, 0) + J z (fderiv ℝ (CR.rep η) z (0, 1)) + B z (CR.rep η z) =
        g z := by
  set v := CR.rep η with hv
  have hres : (volume : Measure (ℝ × ℝ)).restrict openStrip = volume.restrict strip := by
    rw [← TR.restrict_interior_strip, strip, interior_prod_eq, interior_Icc, interior_univ,
      openStrip]
  have hwe : ∀ᵐ x ∂volume.restrict strip,
      (CR.jet η x).2.1 + J x (CR.jet η x).2.2 = g x - B x (v x) := by
    filter_upwards [TR.linOperator_ae_eq (p := p) hJ.continuousOn hB.continuousOn hbd η,
      hgp.coeFn_toLp, CR.rep_ae_eq η] with x h₁ h₂ h₃
    rw [hη] at h₁
    rw [hv, ← h₃, show g x = _ from h₂.symm.trans h₁]
    abel
  have hmem : ∀ (L : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ∀ K ⊆ openStrip, IsCompact K → MemLp (fun x => L (CR.jet η x)) p (volume.restrict K) :=
    fun L K hK _ => (L.comp_memLp' (Lp.memLp (CR.jet η))).mono_measure
      (Measure.restrict_mono (hK.trans openStrip_subset_strip) le_rfl)
  obtain ⟨hsm, heq⟩ := contDiffOn_of_weak_quasilinear hp hp' isOpen_openStrip
    (isOpen_openStrip.prod isOpen_univ) (A := fun x => J x.1)
    (B := fun x => g x.1 - B x.1 x.2)
    ((hJ.mono openStrip_subset_strip).comp contDiffOn_fst fun x hx => hx.1)
    (((hg.mono openStrip_subset_strip).comp contDiffOn_fst fun x hx => hx.1).sub
      (((hB.mono openStrip_subset_strip).comp contDiffOn_fst fun x hx => hx.1).clm_apply
        contDiffOn_snd))
    (fun x hx => hsq _ (openStrip_subset_strip hx.1))
    ((CR.continuousOn_rep η).mono openStrip_subset_strip) (fun z hz => ⟨hz, mem_univ _⟩)
    (gs := fun x => (CR.jet η x).2.1) (gt := fun x => (CR.jet η x).2.2)
    (hmem ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))))
    (hmem ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))))
    ((η.2.1.1.congr (CR.rep_ae_eq η) .rfl).mono openStrip_subset_strip)
    ((η.2.1.2.congr (CR.rep_ae_eq η) .rfl).mono openStrip_subset_strip)
    (by rw [hres]; exact hwe)
  exact ⟨hsm, fun z hz => by rw [heq z hz]; exact sub_add_cancel _ _⟩

/-- **Weighted solutions.**  When the operator is onto `L^p`, for small `δ` every admitted
right-hand side weighted by `e^{δ √(1 + t²)}` is the image, under the operator weighted in the
same way, of a section that is smooth inside. -/
theorem exists_weighted_solution (hp : 2 < p) (hp' : p ≠ ⊤)
    {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v)
    (hsurj : Function.Surjective (TR.linOperator J B : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))))
    {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    ∃ δ > 0, ∃ ξ : TR.StripSections d p, ContDiffOn ℝ ∞ (CR.rep ξ) openStrip ∧
      ∀ z ∈ openStrip, fderiv ℝ (CR.rep ξ) z (1, 0) + J z (fderiv ℝ (CR.rep ξ) z (0, 1)) +
        B z (CR.rep ξ z) - (δ * timeSlope z.2) • J z (CR.rep ξ z) =
          Real.exp (δ * timeWeight z.2) • f z := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := hJ.exists_norm_le
  obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
  obtain ⟨ε₁, hε₁, hs⟩ := exists_surjective_weighted hp hp' (hJ.1 ()).continuousOn
    (hB.1 ()).continuousOn (C := max CJ CB) (fun x hx =>
      ⟨(hCJ () x hx).trans (le_max_left _ _), (hCB () x hx).trans (le_max_right _ _)⟩) hsurj
  obtain ⟨ε₂, hε₂, hm⟩ := memLp_weighted hp' hf
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ > 0, δ ≤ ε₁ ∧ δ < ε₂ :=
    ⟨min ε₁ (ε₂ / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hε₂)⟩
  set B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => B x - (δ * timeSlope x.2) • J x
    with hB'
  have hJc : ContinuousOn J strip := (hJ.1 ()).continuousOn
  have hB'c : ContinuousOn B' strip := (hB.1 ()).continuousOn.sub
    ((continuousOn_const.mul
      (contDiff_timeSlope.continuous.comp continuous_snd).continuousOn).smul hJc)
  have hbd : ∀ x ∈ strip, ‖B' x‖ ≤ CB + δ * CJ := fun x hx => by
    refine (norm_sub_le _ _).trans (add_le_add (hCB () x hx) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (abs_timeSlope_le _) (hCJ () x hx) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul CJ)) hδ.le
  set f' : ℝ × ℝ → Fin d → ℂ := fun x => Real.exp (δ * timeWeight x.2) • f x
  have hf' : MemLp f' p (volume.restrict strip) := hm δ hδ hδ₂
  have hsurj' := hs δ hδ hδ₁
  obtain ⟨η', hη'⟩ := hsurj' (hf'.toLp f')
  obtain ⟨hvsm, hveq⟩ := contDiffOn_rep_of_linOperator_eq hp hp' ((hJ.1 ()).of_le le_rfl)
    (((hB.1 ()).of_le le_rfl).sub ((contDiff_const.mul
      (contDiff_timeSlope.comp contDiff_snd)).contDiffOn.smul ((hJ.1 ()).of_le le_rfl)))
    hsq ⟨max CJ (CB + δ * CJ), fun x hx => ⟨(hCJ () x hx).trans (le_max_left _ _),
      (hbd x hx).trans (le_max_right _ _)⟩⟩
    ((Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_timeWeight.comp contDiff_snd))).contDiffOn.smul hf.2.1) hf' hη'
  refine ⟨δ, hδ, η', hvsm, fun z hz => ?_⟩
  rw [add_sub_assoc]
  exact hveq z hz

open TorusChart in
/-- A solution of the weighted equation with the weight taken off is an exponentially decaying
section that solves the equation. -/
theorem exists_decaying_of_weighted (hp : 2 < p) (hp' : p ≠ ⊤)
    {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (J x v)‖))
    {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) {δ : ℝ} (hδ : 0 < δ)
    {η' : TR.StripSections d p} (hvsm : ContDiffOn ℝ ∞ (CR.rep η') openStrip)
    (hveq : ∀ z ∈ openStrip, fderiv ℝ (CR.rep η') z (1, 0) +
      J z (fderiv ℝ (CR.rep η') z (0, 1)) + B z (CR.rep η' z) -
        (δ * timeSlope z.2) • J z (CR.rep η' z) = Real.exp (δ * timeWeight z.2) • f z) :
    ∃ u ∈ stripSections d,
      (∀ x, u x = Real.exp (-δ * timeWeight x.2) • CR.rep η' x) ∧
      ∀ z ∈ openStrip, fderiv ℝ u z (1, 0) + J z (fderiv ℝ u z (0, 1)) + B z (u z) = f z := by
  set v := CR.rep η' with hv
  -- the unweighted solution
  set e : ℝ × ℝ → ℝ := fun x => Real.exp (-δ * timeWeight x.2) with he
  have hce : ContDiff ℝ ∞ e :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_timeWeight.comp contDiff_snd))
  set u : ℝ × ℝ → Fin d → ℂ := fun x => e x • v x with hu
  obtain ⟨Cv, hCv0, hCv⟩ := TR.exists_norm_rep_le (F₀ := fun _ : ℝ => CR.realSubspace d)
    (F₁ := fun _ : ℝ => CR.realSubspace d) hp hp'
  have hdec : ∀ x ∈ strip, ‖u x‖ ≤ Cv * ‖η'‖ * Real.exp (-δ * |x.2|) := fun x hx => by
    rw [hu, norm_smul, Real.norm_eq_abs, he, Real.abs_exp, mul_comm]
    refine mul_le_mul (hCv η' x hx) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    nlinarith [abs_le_timeWeight x.2]
  have hueq : ∀ z ∈ openStrip,
      fderiv ℝ u z (1, 0) + J z (fderiv ℝ u z (0, 1)) + B z (u z) = f z := by
    intro z hz
    have hdv : HasFDerivAt v (fderiv ℝ v z) z :=
      ((hvsm.differentiableOn (by simp)).differentiableAt
        (isOpen_openStrip.mem_nhds hz)).hasFDerivAt
    have hde : HasFDerivAt e
        (e z • ((-δ * timeSlope z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
      have h := (((hasDerivAt_timeWeight z.2).comp_hasFDerivAt z
        (hasFDerivAt_snd (𝕜 := ℝ) (p := z))).const_mul (-δ)).exp
      refine h.congr_fderiv ?_
      ext <;> simp [he, smul_smul]
    have hdu := (hde.smul hdv).fderiv
    rw [show fderiv ℝ u z = _ from hdu]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', map_add, map_smul,
      smul_eq_mul, mul_zero, mul_one, zero_smul, hu]
    rw [← inv_smul_smul₀ (Real.exp_pos (δ * timeWeight z.2)).ne' (f z), ← hveq z hz,
      ← Real.exp_neg, ← neg_mul]
    simp only [he, smul_add, smul_sub, smul_smul]
    module
  have hedge : ∀ t : ℝ, coordIm d (u (0, t)) = 0 ∧ coordIm d (u (1, t)) = 0 := fun t => by
    constructor <;> simp only [hu, map_smul]
    · rw [show coordIm d (v (0, t)) = 0 from funext fun i => CR.rep_mem_left η' t i, smul_zero]
    · rw [show coordIm d (v (1, t)) = 0 from funext fun i => CR.rep_mem_right η' t i, smul_zero]
  have hb := hasUniformDerivBounds_of_linear_equation (coordIm d) hJ hB
    (hasUniformDerivBounds_of_mem_stripTargets hf) hsq hinj
    (fun x hx => (hdec x hx).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x.2]))))
    (hce.continuous.continuousOn.smul (CR.continuousOn_rep η'))
    (hce.contDiffOn.smul hvsm) hueq hedge
  refine ⟨u, ⟨mem_stripTargets_of_decay (fun x hx => ?_) hb hδ hdec, fun t => ⟨?_, ?_⟩⟩,
    fun _ => rfl, hueq⟩
  · simp [hu, hv, CR.rep_of_notMem η' hx]
  · exact fun i => congrFun (hedge t).1 i
  · exact fun i => congrFun (hedge t).2 i

open TorusChart in
/-- **Decaying preimages.**  When a linear Cauchy-Riemann operator with bounded derivatives of
all orders, totally real on the edges, maps the sections of class `W^{1,p}` onto `L^p`, every
admitted right-hand side has a preimage among the decaying sections. -/
theorem exists_decaying_preimage (hp : 2 < p) (hp' : p ≠ ⊤)
    {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hJ : HasUniformDerivBounds ⊤ (fun _ : Unit => J) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, J x (J x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (J x v)‖))
    (hsurj : Function.Surjective (TR.linOperator J B : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))))
    {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    ∃ ξ ∈ stripSections d, ∀ z ∈ openStrip,
      fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + B z (ξ z) = f z := by
  obtain ⟨δ, hδ, η', hvsm, hveq⟩ := exists_weighted_solution hp hp' hJ hB hsq hsurj hf
  obtain ⟨u, hu, -, hueq⟩ := exists_decaying_of_weighted hp hp' hJ hB hsq hinj hf hδ hvsm hveq
  exact ⟨u, hu, hueq⟩

end FloerAnalysis.Transverse
