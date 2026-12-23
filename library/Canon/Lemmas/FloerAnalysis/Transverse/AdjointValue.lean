/-
The adjoint of a linearised equation on the strip, as a formula.
-/
import Canon.Lemmas.FloerAnalysis.Transverse.AdjointTest
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The adjoint of a linearised equation

The adjoint of the operator `∂/∂s + A ∂/∂t + B` on the strip maps a field `w` of linear forms to
`-∂w/∂s - ∂(w A)/∂t + w B`.

## Main definition

* `FloerAnalysis.Transverse.adjointValue`: this expression.

## Main results

* `FloerAnalysis.Transverse.isAdjointTest_adjointValue`: the smooth fields with compact support
  that are zero on the real vectors at the edges, with these values, are tests for the adjoint
  equation.
* `FloerAnalysis.Transverse.IsAdjointTest.eqOn`: there are no other values.
-/

open HeegaardFloer MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Transverse

variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {w : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}

/-- The value of the adjoint of `∂/∂s + A ∂/∂t + B` at the field `w` of linear forms. -/
def adjointValue (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (w : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ) (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] ℝ :=
  -fderiv ℝ w q (1, 0) - (fderiv ℝ w q (0, 1)).comp (A q) -
    (w q).comp (fderivWithin ℝ A strip q (0, 1)) + (w q).comp (B q)

/-- Integration by parts against a field with compact support in the open strip. -/
private theorem integral_apply_fderiv {K : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hK : ContDiffOn ℝ 1 K openStrip) {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ openStrip) (v : ℝ × ℝ) :
    Integrable (fun q => K q (fderiv ℝ η q v)) ∧ Integrable (fun q => fderiv ℝ K q v (η q)) ∧
      ∫ q, K q (fderiv ℝ η q v) = -∫ q, fderiv ℝ K q v (η q) := by
  have hd : ContinuousOn (fun q => fderiv ℝ K q v) openStrip :=
    (hK.continuousOn_fderiv_of_isOpen isOpen_openStrip le_rfl).clm_apply continuousOn_const
  have key : ∀ {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} {ζ : ℝ × ℝ → Fin d → ℂ},
      ContinuousOn L openStrip → Continuous ζ → tsupport ζ ⊆ tsupport η →
        Integrable (fun q => L q (ζ q)) := fun {L ζ} hL hζ hs => by
    have hsub : Function.support (fun q => L q (ζ q)) ⊆ tsupport η := fun q hq =>
      hs (subset_tsupport _ fun h0 => hq (by simp [h0]))
    rw [← integrableOn_iff_integrable_of_support_subset hsub]
    exact ((hL.mono hηs).clm_apply hζ.continuousOn).integrableOn_compact hηc
  have h1 := key hK.continuousOn ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)
    (tsupport_fderiv_apply_subset ℝ v)
  have h2 := key hd hη.continuous Subset.rfl
  exact ⟨h1, h2, integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)) h2 h1
    (key hK.continuousOn hη.continuous Subset.rfl)
    (fun q hq => (hK.contDiffAt (isOpen_openStrip.mem_nhds (hηs hq))).differentiableAt one_ne_zero)
    fun q _ => hη.differentiable (by simp) q⟩

/-- **The adjoint of a linearised equation** is given by the formula. -/
theorem isAdjointTest_adjointValue (hA : ContDiffOn ℝ 1 A strip) (hB : ContinuousOn B strip)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hw0 : ∀ t : ℝ, ∀ v ∈ realVectors d, w (0, t) v = 0 ∧ w (1, t) v = 0) :
    IsAdjointTest (fun η q => fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q)) w
      (adjointValue A B w) where
  contDiff := hw
  hasCompactSupport := hwc
  apply_eq_zero := hw0
  continuousOn := by
    have h1 : ∀ v, ContinuousOn (fun q => fderiv ℝ w q v) strip := fun v =>
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    have h2 := (hA.continuousOn_fderivWithin TR.uniqueDiffOn_strip le_rfl).clm_apply
      (continuousOn_const (c := (0, 1)))
    exact (((h1 _).neg.sub ((h1 _).clm_comp hA.continuousOn)).sub
      (hw.continuous.continuousOn.clm_comp h2)).add (hw.continuous.continuousOn.clm_comp hB)
  support_subset q hq := by
    by_contra hn
    have h0 : fderiv ℝ w q = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hn (tsupport_fderiv_subset ℝ h)
    exact hq (by simp [adjointValue, h0, image_eq_zero_of_notMem_tsupport hn])
  integral_eq η hη hηc hηs := by
    have hAo : ContDiffOn ℝ 1 A openStrip := hA.mono openStrip_subset_strip
    obtain ⟨i1, i2, e1⟩ := integral_apply_fderiv (K := w) (hw.of_le (by simp)).contDiffOn hη hηc hηs
      (1, 0)
    obtain ⟨i3, i4, e2⟩ := integral_apply_fderiv (K := fun q => (w q).comp (A q))
      ((hw.of_le (by simp)).contDiffOn.clm_comp hAo) hη hηc hηs (0, 1)
    have hout : ∀ q ∉ strip, η q = 0 ∧ fderiv ℝ η q = 0 := fun q hq => by
      have hn : q ∉ tsupport η := fun h => hq (openStrip_subset_strip (hηs h))
      exact ⟨image_eq_zero_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport fun h =>
        hn (tsupport_fderiv_subset ℝ h)⟩
    have hBi : Integrable fun q => w q (B q (η q)) := by
      have hsub : Function.support (fun q => w q (B q (η q))) ⊆ tsupport η := fun q hq =>
        subset_tsupport _ fun h0 => hq (by simp [h0])
      rw [← integrableOn_iff_integrable_of_support_subset hsub]
      exact (hw.continuous.continuousOn.clm_apply ((hB.mono (hηs.trans
        openStrip_subset_strip)).clm_apply hη.continuous.continuousOn)).integrableOn_compact hηc
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by simp [hout q hq],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by simp [hout q hq]]
    have i5 : Integrable fun q => w q (fderiv ℝ η q (1, 0)) +
        (w q).comp (A q) (fderiv ℝ η q (0, 1)) := i1.add i3
    have i6 : Integrable fun q => -(fderiv ℝ w q (1, 0) (η q) +
        fderiv ℝ (fun q => (w q).comp (A q)) q (0, 1) (η q)) := (i2.add i4).neg
    calc ∫ q, w q (fderiv ℝ η q (1, 0) + A q (fderiv ℝ η q (0, 1)) + B q (η q))
        = ∫ q, (w q (fderiv ℝ η q (1, 0)) + (w q).comp (A q) (fderiv ℝ η q (0, 1)) +
            w q (B q (η q))) := by simp only [map_add, ContinuousLinearMap.comp_apply]
      _ = ∫ q, (-(fderiv ℝ w q (1, 0) (η q) + fderiv ℝ (fun q => (w q).comp (A q)) q (0, 1) (η q)) +
            w q (B q (η q))) := by
          rw [integral_add i5 hBi, integral_add i1 i3, e1, e2, integral_add i6 hBi, integral_neg,
            integral_add i2 i4, neg_add]
      _ = _ := integral_congr_ae (.of_forall fun q => ?_)
    by_cases hq : q ∈ openStrip
    · have hn := isOpen_openStrip.mem_nhds hq
      have hAd := (hAo.contDiffAt hn).differentiableAt one_ne_zero
      have hws : fderivWithin ℝ A strip q = fderiv ℝ A q :=
        fderivWithin_of_mem_nhds (Filter.mem_of_superset hn openStrip_subset_strip)
      simp only [fderiv_clm_comp (hw.differentiable (by simp) q) hAd, adjointValue, hws, add_apply,
        sub_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.flip_apply]
      ring
    · have hn : η q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hηs h)
      simp [hn]

private theorem restrict_openStrip :
    (volume : Measure (ℝ × ℝ)).restrict openStrip = volume.restrict strip := by
  rw [strip, ← LP.restrict_interior_strip, interior_prod_eq, interior_Icc, interior_univ, openStrip]

namespace IsAdjointTest

variable {D D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {g g' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}

/-- The operator matters inside the strip alone. -/
theorem congr (h : IsAdjointTest D w g) (hD : ∀ η, ∀ q ∈ openStrip, D' η q = D η q) :
    IsAdjointTest D' w g :=
  { h with
    integral_eq := fun η hη hηc hηs => by
      refine Eq.trans ?_ (h.integral_eq η hη hηc hηs)
      rw [← restrict_openStrip]
      exact setIntegral_congr_fun isOpen_openStrip.measurableSet fun q hq => by
        simp only [hD η q hq] }

/-- The values of the adjoint are unique. -/
theorem eqOn (h : IsAdjointTest D w g) (h' : IsAdjointTest D w g') : EqOn g g' strip := by
  have hg := h.continuousOn.sub h'.continuousOn
  have h0 : ∀ᵐ q ∂volume.restrict strip, q ∈ openStrip → (g - g') q = 0 := by
    refine isOpen_openStrip.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hg.mono openStrip_subset_strip).locallyIntegrableOn isOpen_openStrip.measurableSet)
      fun φ hφ hφc hφs => ?_
    have hi : ∀ {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}, ContinuousOn L strip →
        Integrable (fun q => φ q • L q) (volume.restrict strip) := fun {L} hL => by
      have hsub : Function.support (fun q => φ q • L q) ⊆ tsupport φ := fun q hq =>
        subset_tsupport _ fun h0 => hq (by simp [h0])
      exact ((integrableOn_iff_integrable_of_support_subset hsub).1
        ((hφ.continuous.continuousOn.smul (hL.mono (hφs.trans
          openStrip_subset_strip))).integrableOn_compact hφc)).restrict
    have he : ∀ {L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}, IsAdjointTest D w L → ∀ v,
        (∫ q in strip, φ q • L q) v = ∫ q in strip, w q (D (fun q => φ q • v) q) := fun hL v => by
      rw [ContinuousLinearMap.integral_apply (hi hL.continuousOn), hL.integral_eq (fun q => φ q • v)
        (hφ.smul contDiff_const) hφc.smul_right ((tsupport_smul_subset_left φ _).trans hφs)]
      simp
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hi h.continuousOn) (hi h'.continuousOn), sub_eq_zero]
    exact ContinuousLinearMap.ext fun v => (he h v).trans (he h' v).symm
  refine CR.eqOn_strip ((h0.and ?_).mono fun q hq => sub_eq_zero.1 (hq.1 hq.2)) h.continuousOn
    h'.continuousOn
  rw [← restrict_openStrip]
  exact ae_restrict_mem isOpen_openStrip.measurableSet

end IsAdjointTest

end FloerAnalysis.Transverse
