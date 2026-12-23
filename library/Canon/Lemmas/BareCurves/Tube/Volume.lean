/-
The standard tube has Maslov class zero.
-/
import Canon.Lemmas.BareCurves.Tube.Structures
import Canon.Lemmas.BareCurves.Tube.Tori
import Canon.Lemmas.BareCurves.VolumePhase

/-!
# The volume form of the standard tube

## Main result

* `BareCurves.exists_isRealVolumeForm_tube`: the two solid tori have Maslov class zero.
-/

open Manifold SkeinCount TopologicalSpace
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Smooth fields of tangent vectors in an open part of a vector space are smooth functions. -/
theorem contMDiffAt_of_tangentBundle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {a : U → E} {z : U} (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, a x⟩ : TangentBundle 𝓘(ℝ, E) U)) z) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a z := by
  have h1 := ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
    ((contMDiff_subtype_val (U := U) (I := 𝓘(ℝ, E)) (n := ∞)).contMDiff_tangentMap
      (m := ∞) le_rfl)).contMDiffAt.comp z h
  exact h1.congr_of_eventuallyEq (.of_forall fun z => (DFunLike.congr_fun
    (mfderiv_opens_subtype_val (I := 𝓘(ℝ, E)) U z) (a z)).symm)

/-- A coordinate of the plane that is linear over the complex numbers for `stretch l`. -/
private def shrink (l : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (l : ℂ) + Complex.imCLM.smulRight Complex.I

private theorem shrink_apply (l : ℝ) (w : ℂ) : shrink l w = ⟨l * w.re, w.im⟩ := by
  apply Complex.ext <;> simp [shrink, mul_comm]

private theorem shrink_stretch {l : ℝ} (hl : l ≠ 0) (w : ℂ) :
    shrink l (stretch l w) = Complex.I * shrink l w := by
  rw [shrink_apply, shrink_apply, stretch_apply]
  apply Complex.ext <;> simp [hl]

/-- Coordinates that are linear over the complex numbers for the product structure. -/
private def frame (l : ℝ) (z : ℂ) : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
  .pi ![(shrink l).comp (z⁻¹ • .proj 0), .proj 1, .proj 2]

private theorem frame_apply (l : ℝ) (z : ℂ) (v : Fin 3 → ℂ) :
    frame l z v = ![shrink l (z⁻¹ * v 0), v 1, v 2] := by
  refine funext fun j => ?_
  fin_cases j <;> rfl

private theorem frame_productStructure {l : ℝ} (hl : l ≠ 0) (z : tube) (v : Fin 3 → ℂ) :
    frame l (z.1 0) (productStructure l 1 z v) = Complex.I • frame l (z.1 0) v := by
  have h := productStructure_apply l 1 z v
  refine (congrArg (frame l (z.1 0)) h).trans ?_
  rw [frame_apply, frame_apply]
  refine funext fun j => ?_
  fin_cases j
  · simp [inv_mul_cancel_left₀ (tube_apply_zero_ne_zero z), shrink_stretch hl]
  · apply Complex.ext <;> simp [stretch_apply]
  · apply Complex.ext <;> simp [stretch_apply]

/-- **The tube has Maslov class zero.** -/
theorem exists_isRealVolumeForm_tube {l : ℝ} (hl : 0 < l) :
    ∃ Ω, IsRealVolumeForm (productStructure l 1) tubeBrane Ω := by
  refine exists_isRealVolumeForm_of_im_eq_zero (A := fun z : tube => frame l (z.1 0))
    (g := fun _ => Complex.I) (fun a z ha => ?_) (frame_productStructure hl.ne') (fun z w => ?_)
    contMDiff_const (fun _ => Complex.I_ne_zero) fun m v => ?_
  · refine ContMDiffAt.comp (g := fun q : (Fin 3 → ℂ) × (Fin 3 → ℂ) => frame l (q.1 0) q.2)
      (f := fun z : tube => ((z : Fin 3 → ℂ), a z)) z (ContDiffAt.contMDiffAt
        (contDiffAt_pi.2 fun j => ?_)) ((contMDiff_subtype_val z).prodMk_space
          (contMDiffAt_of_tangentBundle ha))
    have h2 (j) : ContDiff ℝ ∞ fun q : (Fin 3 → ℂ) × (Fin 3 → ℂ) => q.2 j := by fun_prop
    fin_cases j
    · exact (shrink l).contDiff.contDiffAt.comp _ (ContDiffAt.mul
        (((contDiff_apply ℝ ℂ (0 : Fin 3)).comp contDiff_fst).contDiffAt.inv
          (tube_apply_zero_ne_zero z)) (h2 0).contDiffAt)
    · exact (h2 1).contDiffAt
    · exact (h2 2).contDiffAt
  · refine ⟨![z.1 0 * ⟨l⁻¹ * (w 0).re, (w 0).im⟩, w 1, w 2], ?_⟩
    rw [frame_apply]
    refine funext fun j => ?_
    fin_cases j
    · simp [inv_mul_cancel_left₀ (tube_apply_zero_ne_zero z), shrink_apply, hl.ne']
    · rfl
    · rfl
  · obtain ⟨h1, h2⟩ := mfderiv_tubeBrane m
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ := threefoldDeriv tubeBrane m
    have h3 (k) : shrink l (((tubeBrane m).1 0)⁻¹ * D (v k) 0) =
        (((tubeBrane m).1 0)⁻¹ * D (v k) 0).im * Complex.I := by
      have h4 : (conj ((tubeBrane m).1 0) * D (v k) 0).re = 0 := h1 (v k)
      have h5 : (((tubeBrane m).1 0)⁻¹ * D (v k) 0).re = 0 := by
        rw [Complex.inv_def, mul_right_comm, Complex.re_mul_ofReal, h4, zero_mul]
      rw [shrink_apply, h5]
      apply Complex.ext <;> simp
    show (Complex.I * complexDet fun k => frame l ((tubeBrane m).1 0) (D (v k))).im = 0
    simp only [complexDet_apply, frame_apply, h3]
    rcases h2 with h2 | h2
    · have h4 (k) : (D (v k) 1).im = 0 ∧ (D (v k) 2).im = 0 := h2 (v k)
      simp [h4]
    · have h4 (k) : (D (v k) 1).re = 0 ∧ (D (v k) 2).re = 0 := h2 (v k)
      simp [h4]

end BareCurves
