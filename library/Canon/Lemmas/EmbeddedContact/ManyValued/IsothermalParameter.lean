/-
Isothermal parameters of measurable complex structures that are smooth on an open set.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.BeltramiCoefficient
import Canon.Lemmas.Kleinian.Teichmueller.Solution
import Canon.Lemmas.MeasurableRiemannMapping.ContinuousFamily
import Canon.Lemmas.MeasurableRiemannMapping.Locality
import Canon.Lemmas.MeasurableRiemannMapping.MeasurableSolution
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MeasurableRiemannMapping.Locality.Basic

/-!
# Isothermal parameters

A bounded measurable complex structure of the plane has a global parameter, a homeomorphism of the
plane. Where the structure is smooth, so is the parameter.

## Main results

* `EmbeddedContact.exists_parameter`: this statement.
-/

open Complex MeasureTheory Metric Set Filter Topology
open MeasurableRiemann StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {K : ℝ} {A : ℂ → ℂ →L[ℝ] ℂ} {V : Set ℂ}

/-- The coefficient of a complex structure is smooth where the structure is. -/
private theorem contDiffOn_coefficient (hs : ContDiffOn ℝ ∞ A V)
    (h2 : ∀ w v, v ≠ 0 → 0 < (conj v * A w v).im) {μ : ℂ → ℂ}
    (hμ : ∀ w v, A w v + μ w * conj (A w v) = I * (v + μ w * conj v)) : ContDiffOn ℝ ∞ μ V := by
  have h0 : ∀ w, conj (A w 1) - I ≠ 0 := fun w h0 => by
    have h3 := h2 w 1 one_ne_zero
    have h4 := congrArg Complex.im h0
    simp at h3 h4
    linarith
  have h1 : ContDiffOn ℝ ∞ (fun w => A w 1) V := hs.clm_apply contDiffOn_const
  refine (((contDiffOn_const (c := I)).sub h1).mul (((conjCLE.contDiff.comp_contDiffOn h1).sub
    contDiffOn_const).inv fun w _ => h0 w)).congr fun w _ => ?_
  rw [Pi.inv_apply, ← div_eq_mul_inv]
  refine (eq_div_iff (h0 w)).2 ?_
  have h3 := hμ w 1
  rw [map_one (starRingEnd ℂ), mul_one] at h3
  linear_combination h3

/-- The derivative of the inverse is inverse to the derivative. -/
private theorem fderiv_symm_apply (e : ℂ ≃ₜ ℂ) (he : Differentiable ℝ e)
    (hi : Differentiable ℝ e.symm) (w v : ℂ) : fderiv ℝ e.symm (e w) (fderiv ℝ e w v) = v := by
  have h := (hi (e w)).hasFDerivAt.comp w (he w).hasFDerivAt
  rw [e.symm_comp_self] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v

/-- **Isothermal parameters**: a bounded measurable complex structure of the plane has a global
holomorphic parameter, which is smooth where the structure is. -/
theorem exists_parameter (hA : ∀ v, Measurable fun w => A w v) (h1 : ∀ w v, A w (A w v) = -v)
    (h2 : ∀ w v, v ≠ 0 → 0 < (conj v * A w v).im) (hK : ∀ w, ‖A w‖ ≤ K) (hV : IsOpen V)
    (hs : ContDiffOn ℝ ∞ A V) {ρ : ℝ} (hρ : 0 < ρ) : ∃ χ : ℂ ≃ₜ ℂ, χ 0 = 0 ∧
      MapsTo χ (ball 0 1) (ball 0 ρ) ∧ ContDiffOn ℝ ∞ χ (χ ⁻¹' V) ∧
      ∀ ζ ∈ χ ⁻¹' V, fderiv ℝ χ ζ 1 ≠ 0 ∧ fderiv ℝ χ ζ I = A (χ ζ) (fderiv ℝ χ ζ 1) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨μ, hμ, hμk, hμA⟩ := exists_beltramiCoefficient hA h1 h2 hK
  set k := K / (K + 1)
  have h₀ : 0 ≤ k := by positivity
  have h₁ : k < 1 := (div_lt_one (add_pos_of_nonneg_of_pos hK0 zero_lt_one)).2 (lt_add_one K)
  obtain ⟨F, p, hF0, hF1, hF⟩ := Kleinian.Teichmueller.exists_solution h₀ h₁ hμ.aestronglyMeasurable
    (.of_forall hμk)
  have hμV := contDiffOn_coefficient hs h2 hμA
  suffices h : ∀ w ∈ V, ContDiffAt ℝ ∞ F.symm (F w) ∧ fderiv ℝ F.symm (F w) 1 ≠ 0 ∧
      fderiv ℝ F.symm (F w) I = A w (fderiv ℝ F.symm (F w) 1) by
    have hF0' : F.symm 0 = 0 := by rw [F.symm_apply_eq, hF0]
    obtain ⟨r, hr, hrρ⟩ := Metric.continuousAt_iff.1 (F.symm.continuous.continuousAt (x := 0)) ρ hρ
    rw [hF0'] at hrρ
    set m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) (ofReal_ne_zero.2 hr.ne')
    have h3 : ∀ ζ, F.symm (m ζ) ∈ V → ContDiffAt ℝ ∞ F.symm (m ζ) ∧
        fderiv ℝ F.symm (m ζ) 1 ≠ 0 ∧ fderiv ℝ F.symm (m ζ) I =
          A (F.symm (m ζ)) (fderiv ℝ F.symm (m ζ) 1) := fun ζ hζ => by simpa using h _ hζ
    refine ⟨m.trans F.symm, by simp [m, hF0'], fun ζ hζ => hrρ ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
    · simpa [m, abs_of_pos hr] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hζ) hr
    · exact ((h3 ζ hζ).1.comp ζ (contDiff_const.mul contDiff_id).contDiffAt).contDiffWithinAt
    · have hd : HasFDerivAt (m.trans F.symm) _ ζ := ((h3 ζ hζ).1.differentiableAt
        (by simp)).hasFDerivAt.comp ζ (ContinuousLinearMap.mul ℝ ℂ (r : ℂ)).hasFDerivAt
      have hr' : ∀ v, ContinuousLinearMap.mul ℝ ℂ (r : ℂ) v = r • v := fun v => by simp
      simp only [hd.fderiv, ContinuousLinearMap.comp_apply, hr', map_smul]
      exact ⟨smul_ne_zero hr.ne' (h3 ζ hζ).2.1, by rw [(h3 ζ hζ).2.2]; rfl⟩
  intro w hw
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hw)
  let θ : ContDiffBump w := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hν : ContDiff ℝ ∞ fun z => (θ z : ℂ) * μ z :=
    contMDiff_iff_contDiff.1 <| contMDiff_of_tsupport fun z hz => ContDiffAt.contMDiffAt <|
      (ofRealCLM.contDiff.comp θ.contDiff).contDiffAt.mul <| hμV.contDiffAt <| hV.mem_nhds <|
        hrV <| θ.tsupport_eq ▸ closure_mono (fun z hz => by simpa using left_ne_zero_of_mul hz) hz
  have hνb : ∀ z, ‖(θ z : ℂ) * μ z‖ ≤ k := fun z => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg θ.nonneg]
    nlinarith [θ.le_one (x := z), hμk z, norm_nonneg (μ z), θ.nonneg (x := z)]
  obtain ⟨e, he, hes, hei, heb⟩ := exists_normalised_smooth (R := ‖w‖ + r) hν hνb h₁ fun z hz => by
    rw [θ.zero_of_le_dist, ofReal_zero, zero_mul]
    rw [dist_eq_norm]
    exact (le_sub_iff_add_le'.2 hz.le).trans (norm_sub_norm_le z w)
  have hew := hasWeakWirtinger_of_contDiff (hes.of_le (by simp))
  rw [funext heb] at hew
  have hU : IsOpen (F '' ball w (r / 2)) := F.isOpenMap _ isOpen_ball
  have hFU : F w ∈ F '' ball w (r / 2) := mem_image_of_mem F (mem_ball_self (half_pos hr))
  have hd : DifferentiableOn ℂ (fun z => e (F.symm z)) (F '' ball w (r / 2)) :=
    differentiableOn_symm_trans h₀ h₁ hμ.aestronglyMeasurable (.of_forall hμk)
      hν.continuous.aestronglyMeasurable (.of_forall hνb) hF0 hF1 hF he.map_zero he.map_one hew
      isOpen_ball (.of_forall fun z hz => by
        rw [θ.one_of_mem_closedBall (ball_subset_closedBall hz), ofReal_one, one_mul])
  have hq := deriv_ne_zero_of_injOn hU hd (e.injective.comp F.symm.injective).injOn hFU
  set q := deriv (fun z => e (F.symm z)) (F w)
  have h3 : HasFDerivAt (fun z => e (F.symm z)) (q • (1 : ℂ →L[ℝ] ℂ)) (F w) :=
    (hd.differentiableAt (hU.mem_nhds hFU)).hasDerivAt.complexToReal_fderiv
  have h4 : F.symm = fun z => e.symm (e (F.symm z)) := by simp
  have h5 : HasFDerivAt F.symm ((fderiv ℝ e.symm (e w)).comp (q • (1 : ℂ →L[ℝ] ℂ))) (F w) := by
    rw [h4]
    refine HasFDerivAt.comp (F w) ?_ h3
    simpa using (hei.differentiable (by simp) (e w)).hasFDerivAt
  have h6 : ∀ v, fderiv ℝ e w (fderiv ℝ e.symm (e w) v) = v := fun v => by
    simpa using fderiv_symm_apply e.symm (hei.differentiable (by simp))
      (hes.differentiable (by simp)) (e w) v
  have h7 : ∀ v, fderiv ℝ e w (A w v) = I * fderiv ℝ e w v := fun v => by
    rw [fderiv_apply_eq, fderiv_apply_eq, heb, θ.one_of_mem_closedBall (mem_closedBall_self
      θ.rIn_pos.le), ofReal_one, one_mul]
    linear_combination wirtinger e w * hμA w v
  rw [h5.fderiv]
  refine ⟨?_, fun h0 => hq ?_, ?_⟩
  · rw [h4]
    exact hei.contDiffAt.comp (F w)
      (((hd.contDiffOn hU).contDiffAt (hU.mem_nhds hFU)).restrict_scalars ℝ)
  · simpa using (h6 _).symm.trans (congrArg (fderiv ℝ e w) h0)
  · rw [← fderiv_symm_apply e (hes.differentiable (by simp)) (hei.differentiable (by simp)) w
      (A w _), h7]
    simp [h6, mul_comm]

end EmbeddedContact
