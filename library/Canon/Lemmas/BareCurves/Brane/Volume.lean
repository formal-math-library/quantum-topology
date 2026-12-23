/-
The zero section and the shifted conormal of a knot have Maslov class zero.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Path.Slope
import Canon.Lemmas.BareCurves.VolumePhase
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The volume form of the threefold

## Main result

* `BareCurves.exists_isRealVolumeForm_phaseBrane`: the threefold has Maslov class zero.
-/

open KnotContact Manifold Set SkeinCount
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space}

/-- Coordinates that are linear over the complex numbers for the structure `∂_x ↦ -r² ∂_y`. -/
private def phaseFrame (r : ℝ) : Phase →L[ℝ] Fin 3 → ℂ :=
  r • .pi (fun k => Complex.ofRealCLM.comp ((EuclideanSpace.proj k).comp (.fst ℝ Space Space))) -
    r⁻¹ • .pi fun k => (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp
      ((EuclideanSpace.proj k).comp (.snd ℝ Space Space))

private theorem phaseFrame_apply (r : ℝ) (v : Phase) (k : Fin 3) :
    phaseFrame r v k = ⟨r * v.1 k, -(r⁻¹ * v.2 k)⟩ := by
  apply Complex.ext <;> simp [phaseFrame]

private theorem phaseFrame_slopeStructure {r : ℝ} (hr : r ≠ 0) (v : Phase) :
    phaseFrame r (slopeStructure (r * r) v) = Complex.I • phaseFrame r v := by
  refine funext fun k => ?_
  rw [Pi.smul_apply, phaseFrame_apply, phaseFrame_apply, slopeStructure_apply]
  apply Complex.ext <;> simp <;> field_simp

/-- The volume form on the zero section and on the shifted conormal. -/
private theorem exists_complexDet_ne_zero (h : IsConormalFrame K b g N N')
    (m : thickening phaseRegion) {r : ℝ} (hr : r ≠ 0) :
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 3), (complexDet fun k =>
      phaseFrame r (threefoldDeriv (phaseBrane K b g N N') m (v k))).re ≠ 0 := by
  rcases (contMDiffAt_phaseBrane h m).2 with ⟨-, T, hT, hD⟩ | ⟨x, -, T, hT, hD⟩
  · choose v hv using fun k : Fin 3 => hT.2 (EuclideanSpace.single k (1 : ℝ))
    refine ⟨v, ?_⟩
    simp only [hD, hv, complexDet_apply, phaseFrame_apply]
    simp [hr]
  · choose v hv using fun k : Fin 3 => hT.2 (![(1, 0), (0, 1), (0, Complex.I)] k)
    obtain ⟨Z, hZ⟩ := fderiv_conormalPoint_zero h x
    refine ⟨v, ?_⟩
    have h1 := (h.det_neg x.1).ne
    rw [Module.Basis.det_apply, Matrix.det_fin_three] at h1
    simp only [hD, hv, hZ, complexDet_apply, phaseFrame_apply]
    simp [Module.Basis.toMatrix_apply] at h1 ⊢
    have h2 : r * (r⁻¹ * g x.1) ^ 2 ≠ 0 :=
      mul_ne_zero hr (pow_ne_zero 2 (mul_ne_zero (inv_ne_zero hr) (h.shift_pos x.1).2.ne'))
    exact fun h3 => mul_ne_zero h2 h1 (by linear_combination -h3)

/-- **The threefold has Maslov class zero.** -/
theorem exists_isRealVolumeForm_phaseBrane (h : IsConormalFrame K b g N N') {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ q, 0 < f q) :
    ∃ Ω, IsRealVolumeForm (fun q => slopeStructure (f q)) (phaseBrane K b g N N') Ω := by
  have hr (q : Phase) : √(f q) ≠ 0 := (Real.sqrt_pos.2 (hf0 q)).ne'
  obtain ⟨hL, -, hc⟩ := isLagrangianEmbedding_phaseBrane h
  refine exists_isRealVolumeForm_of_re_ne_zero (A := fun q => phaseFrame √(f q)) (fun a q ha => ?_)
    (fun q v => (congrArg (fun s => phaseFrame √(f q) (slopeStructure s v))
      (Real.mul_self_sqrt (hf0 q).le).symm).trans (phaseFrame_slopeStructure (hr q) v))
    (fun q w => ?_)
    ⟨isImmersion_of_injective_mfderiv (by simp) hL.1.contMDiff hL.1.injective_mfderiv,
      hL.1.isEmbedding⟩ hc fun m => exists_complexDet_ne_zero h m (hr _)
  · have h1 : ContMDiffAt 𝓘(ℝ, Phase) 𝓘(ℝ, Phase) ∞ a q :=
      (contMDiff_snd_tangentBundle_modelSpace Phase 𝓘(ℝ, Phase)).contMDiffAt.comp q ha
    have h2 : ContDiff ℝ ∞ fun q => √(f q) := hf.sqrt fun q => (hf0 q).ne'
    exact (((h2.smul contDiff_const).sub ((h2.inv hr).smul contDiff_const)).contDiffAt.clm_apply
      h1.contDiffAt).contMDiffAt
  · refine ⟨(WithLp.toLp 2 fun k => (√(f q))⁻¹ * (w k).re,
      WithLp.toLp 2 fun k => -(√(f q) * (w k).im)), funext fun k => ?_⟩
    rw [phaseFrame_apply]
    apply Complex.ext <;> simp [hr q]

end BareCurves
