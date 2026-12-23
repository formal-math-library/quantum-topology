/-
The model of a thin band.
-/
import Canon.Lemmas.BareCurves.Neck.BandParts
import Canon.Lemmas.BareCurves.Neck.TurnModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The model of a thin band

Over a thin band there is a rotation of the normal planes that turns the real direction to the last
axis at both ends and at the boundary.

## Main results

* `BareCurves.exists_isBandModel`: the model.
-/

open Complex Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The points of the band. -/
private def band : Set ℂ := {s | s ≠ 0 ∧ -1 / 2 < s.im}

/-- The first coordinate of the normal planes. -/
private def bandCoord (s : ℂ) : (Fin 3 → ℂ) →L[ℂ] ℂ := s • .proj 1 - s⁻¹ • .proj 0

/-- The form of the real direction. -/
private def bandFactor (s : ℂ) : ℂ := s + s⁻¹

/-- A bump function at the zero of `bandFactor`. -/
private def bump : ContDiffBump I := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

/-- The function `θ` of the band. -/
private def bandAngle (s : ℂ) : ℂ := I * bump s

/-- The vector with the coordinates `1` and `0`. -/
private def bandRadius (s : ℂ) : Fin 3 → ℂ :=
  ((1 - bump s) / bandFactor s) • ![-1, 1, 0] + (bump s / s) • ![0, 1, 0]

private theorem isOpen_band : IsOpen band :=
  isOpen_ne.inter (isOpen_lt continuous_const continuous_im)

/-- Outside of a disc the bump function is zero. -/
private theorem bump_eq_zero {s : ℂ} (hs : 1 / 2 ≤ ‖s - I‖) : ∀ᶠ a in 𝓝 s, (bump a : ℝ) = 0 := by
  have h1 : ContinuousAt (fun a : ℂ => ‖a - I‖) s := by fun_prop
  filter_upwards [h1.eventually_const_lt (show 3 / 8 < ‖s - I‖ by linarith)] with a ha
  exact bump.zero_of_le_dist (dist_eq_norm a I ▸ ha.le)

/-- The factor has one zero on the band, and the bump function is one near this point. -/
private theorem eq_of_bandFactor_eq_zero {s : ℂ} (hs : s ∈ band) (h : bandFactor s = 0) :
    ∀ᶠ a in 𝓝 s, (bump a : ℝ) = 1 := by
  have h1 : s ^ 2 + 1 = 0 := by
    have h2 : s ^ 2 + 1 = s * bandFactor s := by
      rw [bandFactor, mul_add, mul_inv_cancel₀ hs.1, sq]
    rw [h2, h, mul_zero]
  have h2 : s = I := by
    have h3 : (s - I) * (s + I) = 0 := by linear_combination h1 - I_sq
    refine sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right fun h4 => ?_)
    have h5 := hs.2
    rw [eq_neg_of_add_eq_zero_left h4, neg_im, I_im] at h5
    norm_num at h5
  subst h2
  exact bump.eventuallyEq_one

private theorem contDiff_bandAngle : ContDiff ℝ ∞ bandAngle :=
  contDiff_const.mul (ofRealCLM.contDiff.comp bump.contDiff)

/-- The rotation of the band in coordinates. -/
private theorem isTurnData :
    IsTurnData band bandTangent bandCoord bandFactor bandAngle bandRadius where
  isOpen := isOpen_band
  differentiableOn s hs := by
    have h1 := hs.1
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_id.smul_const _).sub ((differentiableAt_inv h1).smul_const _)
  differentiableOn_factor s hs :=
    (differentiableAt_id.add (differentiableAt_inv hs.1)).differentiableWithinAt
  contDiffOn_angle := contDiff_bandAngle.contDiffOn
  contDiffOn_radius := by
    have h1 : ContDiff ℝ ∞ fun a => ((bump a : ℝ) : ℂ) := ofRealCLM.contDiff.comp bump.contDiff
    have h2 : ContDiffOn ℝ ∞ (fun s => (1 - bump s) / bandFactor s) band :=
      IsTurnData.contDiffOn_div isOpen_band (fun s hs => (differentiableAt_id.add
        (differentiableAt_inv hs.1)).differentiableWithinAt) (contDiff_const.sub h1).contDiffOn
          fun s hs h0 => by
            filter_upwards [eq_of_bandFactor_eq_zero hs h0] with a ha
            simp [ha]
    have h3 : ContDiffOn ℝ ∞ (fun s => ((bump s : ℝ) : ℂ) / s) band :=
      h1.contDiffOn.mul (contDiffOn_id.inv fun s hs => hs.1)
    exact (h2.smul contDiffOn_const).add (h3.smul contDiffOn_const)
  coord_eq_zero_iff s hs v := by
    have h0 := hs.1
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : s * v 1 = s⁻¹ * v 0 := sub_eq_zero.1 h1
      have h4 : v 1 = v 0 * (s ^ 2)⁻¹ := by
        rw [← inv_mul_cancel_left₀ h0 (v 1), h3]
        ring
      refine ⟨v 0, funext fun k => ?_⟩
      fin_cases k <;> simp [bandTangent, h2, h4]
    · rintro ⟨c, rfl⟩
      simp [bandTangent, bandCoord]
      field_simp
      simp
  coord_radius s hs := by
    have h1 : bandCoord s (bandRadius s) =
        (1 - bump s) / bandFactor s * bandFactor s + bump s / s * s := by
      simp [bandCoord, bandRadius, bandFactor]
      ring
    refine ⟨?_, by simp [bandRadius]⟩
    rw [h1, div_mul_cancel₀ _ hs.1]
    by_cases h2 : bandFactor s = 0
    · simp [h2, (eq_of_bandFactor_eq_zero hs h2).self_of_nhds]
    · rw [div_mul_cancel₀ _ h2, sub_add_cancel]
  coord_last s _ := by simp [bandCoord]
  angle_sq s hs h := by
    simp [bandAngle, (eq_of_bandFactor_eq_zero hs h).self_of_nhds]
  eventually_eq s hs h := by
    have h1 := eq_of_bandFactor_eq_zero hs h
    filter_upwards [h1] with a ha
    rw [bandAngle, bandAngle, ha, h1.self_of_nhds]

/-- Outside of a disc the rotation has the standard values. -/
private theorem isBandModel : IsBandModel (turnField bandCoord bandFactor bandAngle bandRadius)
    (termField bandCoord bandFactor bandAngle) fun s => bandFactor s • bandRadius s -
      (I + bandAngle s) • ![0, 0, 1] := by
  refine ⟨isTurnData.isTurnModel (contDiffOn_id.add (contDiffOn_id.inv fun s hs => hs.1))
    (contDiffOn_const.add contDiff_bandAngle.contDiffOn) fun s hs => ⟨Or.inr ?_, mul_comm _ _, ?_⟩,
    fun s hs hs' h => ?_⟩
  · have h1 : I + bandAngle s = I * (1 + bump s : ℝ) := by
      rw [bandAngle]
      push_cast
      ring
    rw [h1]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (by linarith [bump.nonneg (x := s)]))
  · rw [mul_comm, isTurnData.mul_div hs]
    linear_combination I_sq
  · have h1 := bump_eq_zero h
    have h2 : bandAngle =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [h1] with a ha
      simp [bandAngle, ha]
    have h3 : bandFactor s ≠ 0 := fun h3 => zero_ne_one
      (h1.self_of_nhds.symm.trans (eq_of_bandFactor_eq_zero ⟨hs, hs'⟩ h3).self_of_nhds)
    have h4 : bandFactor s • bandRadius s = ![-1, 1, 0] := by
      rw [bandRadius, h1.self_of_nhds, ofReal_zero, sub_zero, zero_div, zero_smul, add_zero,
        smul_smul, mul_one_div_cancel h3, one_smul]
    have h5 : bandCoord s ![-1, 1, 0] = bandFactor s := by
      simp [bandCoord, bandFactor]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [turnField_apply, h2.self_of_nhds, h5]
      simp [h3]
    · rw [turnField_apply, h2.self_of_nhds, isTurnData.coord_last s ⟨hs, hs'⟩]
      simp [h4]
    · ext v k
      rw [termField_apply, h2.fderiv_eq]
      simp
    · change bandFactor s • bandRadius s - (I + bandAngle s) • ![0, 0, 1] = _
      rw [h4, h2.self_of_nhds]
      simp

/-- **Splitting over a band.** -/
private theorem splitsBand : SplitsBand (termField bandCoord bandFactor bandAngle) := by
  intro ρ hρ
  refine ⟨184 / ρ + ρ + 8, ρ ^ 2 / 16, by positivity, ?_⟩
  intro r hr t ht w A φ hw hw' hreal
  let m (s : ℂ) : ℂ := (bandAngle s - I) / bandFactor s + I / (s + I)
  have hm (s : ℂ) (hs : 1 / 2 ≤ ‖s - I‖) : m s = (s ^ 2 + 1)⁻¹ := by
    have h1 : m s = -I / (s + s⁻¹) + I / (s + I) := by
      simp [m, bandAngle, bandFactor, (bump_eq_zero hs).self_of_nhds]
    have h2 : s - I ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hs)
    have h3 : s ^ 2 + 1 = (s - I) * (s + I) := by linear_combination I_sq
    rw [h1, h3]
    by_cases h4 : s = 0
    · simp [h4]
    by_cases h5 : s + I = 0
    · rw [h5, eq_neg_of_add_eq_zero_left h5]
      simp
    have h6 : s + s⁻¹ = (s - I) * (s + I) / s := by
      rw [← h3]
      field_simp
    rw [h6]
    field_simp
    linear_combination -I_sq
  have hq : (√r : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hr.1).ne'
  have hA {a : ℂ} (ha : a ∈ A) : a ≠ 0 := fun h => by
    have h1 := ha.2.1
    rw [h, norm_zero, mul_zero] at h1
    exact h1.not_gt hr.1
  have hs {a : ℂ} (ha : a ∈ A) : a / √r ∈ band := by
    refine ⟨div_ne_zero (hA ha) hq, ?_⟩
    rw [div_ofReal_im]
    exact (by norm_num : (-1 / 2 : ℝ) < 0).trans_le (div_nonneg ha.1 (Real.sqrt_nonneg r))
  have hb (s : ℂ) (hs : s ∈ band) (h : bandFactor s = 0) : bandAngle s = I := by
    simp [bandAngle, (eq_of_bandFactor_eq_zero hs h).self_of_nhds]
  have hI {s : ℂ} (hs : s ∈ band) : s + I ≠ 0 := fun h => by
    have h1 := hs.2
    rw [eq_neg_of_add_eq_zero_left h, neg_im, I_im] at h1
    norm_num at h1
  have hφF : φ = fun a => √r * bandCoord (a / √r) (w a) := by
    funext a
    have h1 : (√r : ℂ) * √r = r := by
      rw [← ofReal_mul, Real.mul_self_sqrt hr.1.le]
    change a * w a 1 - r / a * w a 0 = √r * (a / √r * w a 1 - (a / √r)⁻¹ * w a 0)
    rw [← h1]
    field_simp
  have hφ : ContinuousOn φ A := (continuousOn_id.mul (continuousOn_pi.1 hw 1)).sub
    ((continuousOn_const.div continuousOn_id fun a ha => hA ha).mul (continuousOn_pi.1 hw 0))
  have hmc : ContinuousOn (fun a => m (a / √r)) A :=
    ((isTurnData.contDiffOn_sub_div hb).continuousOn.add (continuousOn_const.div
      (continuousOn_id.add continuousOn_const) fun s hs => hI hs)).comp
        (continuous_id.div_const _).continuousOn fun a ha => hs ha
  have hsol {a : ℂ} (ha : a ∈ A) (ha' : 0 < a.im) := isTurnData.differentiableAt hb (hs ha)
    (m := fun s => I / (s + I)) ((differentiableAt_const I).div (differentiableAt_id.add_const I)
      (hI (hs ha))) (hw' a ha ha').1 (hw' a ha ha').2
  obtain ⟨x, f, g, f', g', h1, h2, h3⟩ := exists_bandParts (φ := φ) (z := fun a => w a 2) (A := A)
    hρ hr ht hm rfl hφ (fun a ha ha' => hφF ▸ (hsol ha ha').1.const_mul (√r : ℂ))
      ((continuousOn_pi.1 hw 2).add ((continuousOn_const.mul hmc).mul hφ)) (fun a ha ha' => by
        have h1 : (fun a => w a 2 + t / √r * m (a / √r) * φ a) =
            fun a => w a 2 + t * (m (a / √r) * bandCoord (a / √r) (w a)) := by
          funext a
          rw [hφF]
          field_simp
        exact h1 ▸ (hsol ha ha').2) hreal
  refine ⟨x, f, g, f', g', h1, h2, fun M hM hM' => ?_⟩
  obtain ⟨h0, h4, h5, h6, h7, h8⟩ := h3 M hM hM'
  have hC : 184 / ρ ≤ 184 / ρ + ρ + 8 := by linarith
  have hC' : 0 < 184 / ρ := by positivity
  refine ⟨fun a ha ha' => ?_, fun a ha b hab hb => ?_, ?_, ?_, fun a ha => ?_⟩
  · have h9 : 184 / ρ * √r * M ≤ (184 / ρ + ρ + 8) * √r * M := by gcongr
    exact ⟨(h4 a ha ha').1.trans h9, (h4 a ha ha').2.trans h9⟩
  · have h9 : 184 / ρ * √r * M ≤ (184 / ρ + ρ + 8) * √r * M := by gcongr
    exact ⟨(h5 a ha b hab hb).1.trans h9, (h5 a ha b hab hb).2.trans h9⟩
  · rw [h6, sub_self, abs_zero]
    have := ht.1
    positivity
  · refine h7.trans ?_
    gcongr
    linarith
  · refine (h8 a ha).trans ?_
    have := hr.1
    gcongr
    linarith

/-- **The model of a thin band.** -/
theorem exists_isBandModel : ∃ N W e, IsBandModel N W e ∧ SplitsBand W :=
  ⟨_, _, _, isBandModel, splitsBand⟩

end BareCurves
