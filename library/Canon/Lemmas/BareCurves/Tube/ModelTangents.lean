/-
The tangent spaces of the three Lagrangians in the model around the standard tube.
-/
import Canon.Lemmas.BareCurves.ModelCurves
import Canon.Lemmas.BareCurves.Tube.Model
import Canon.Lemmas.BareCurves.Tube.Tori

/-!
# The tangent spaces of the three Lagrangians of the model

## Main results

* `BareCurves.modelBrane_apply`: the equations of the three Lagrangians.
* `BareCurves.mfderiv_modelBrane`: the equations of their tangent spaces.
-/

open Complex Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The equations of the three Lagrangians. -/
theorem modelBrane_apply (m : thickening modelRegion) :
    (‖shadow m.1‖ < 3 / 4 → ‖(modelBrane m).1 0‖ = 1 ∧ ((modelBrane m).1 1).im = 0 ∧
      ((modelBrane m).1 2).im = 0) ∧
    (‖shadow m.1‖ ∈ Ico (3 / 4) 3 → ‖(modelBrane m).1 0‖ = 2 ∧ ((modelBrane m).1 1).re = 0 ∧
      ((modelBrane m).1 2).re = 0) ∧
    (3 ≤ ‖shadow m.1‖ → ((modelBrane m).1 0).im = 0 ∧ 0 < ((modelBrane m).1 0).re ∧
      IsOnMeridian 2 1 ![(modelBrane m).1 1, (modelBrane m).1 2]) := by
  have h0 : ‖shadow m.1‖ ≠ 0 := fun h => by
    have h1 : shadow m.1 ∈ modelRegion := interior_subset m.2
    norm_num [modelRegion, h] at h1
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [modelBrane, h, h0]
  · simp [modelBrane, h.1.not_gt, h.2, h0]
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, (modelBrane m).1 = ![(Real.exp (m.1 2) : ℂ),
        (2 - I * s) * (shadow m.1 / ‖shadow m.1‖).re - I * (shadow m.1 / ‖shadow m.1‖).im,
        (2 - I * s) * (shadow m.1 / ‖shadow m.1‖).im + I * (shadow m.1 / ‖shadow m.1‖).re] :=
      ⟨_, (if_neg (by linarith)).trans (if_neg h.not_gt)⟩
    have h1 : (shadow m.1 / ‖shadow m.1‖).re ^ 2 + (shadow m.1 / ‖shadow m.1‖).im ^ 2 = 1 := by
      rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq, norm_div, norm_real, norm_norm, div_self h0,
        one_pow]
    rw [hs]
    generalize shadow m.1 / ‖shadow m.1‖ = e at h1
    refine ⟨ofReal_im _, Real.exp_pos _, ?_, ?_⟩
    · simp
      linear_combination 4 * h1
    · simp
      linear_combination 2 * h1

/-- **The tangent spaces of the three Lagrangians**, by their equations. -/
theorem mfderiv_modelBrane {m : thickening modelRegion} {v : R3} {w : Fin 3 → ℂ}
    (hw : w = mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m v) :
    let z := (modelBrane m).1
    (‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0 ∧ (conj (z 0) * w 0).re = 0 ∧ (w 1).im = 0 ∧
        (w 2).im = 0) ∨
      (‖z 0‖ = 2 ∧ (z 1).re = 0 ∧ (z 2).re = 0 ∧ (conj (z 0) * w 0).re = 0 ∧ (w 1).re = 0 ∧
        (w 2).re = 0) ∨
      ((z 0).im = 0 ∧ 0 < (z 0).re ∧ IsOnMeridian 2 1 ![z 1, z 2] ∧ (w 0).im = 0 ∧
        (z 1).re * (w 1).re + (z 2).re * (w 2).re = 0 ∧
        (z 1).re * (w 2).im - (z 2).re * (w 1).im + (w 1).re * (z 2).im - (w 2).re * (z 1).im =
          0) := by
  intro z
  have hz : z = (modelBrane m).1 := rfl
  have h {A : (Fin 3 → ℂ) → ℝ} {A' : (Fin 3 → ℂ) →L[ℝ] ℝ} (hA : HasFDerivAt A A' z) {r : ℝ}
      (h : (fun m => A (modelBrane m)) =ᶠ[𝓝 m] fun _ => r) : A' w = 0 := by
    by_cases hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) modelBrane m
    · have h1 := (hasMFDerivAt_comp_val hA.differentiableAt hm).mfderiv
      rw [h.mfderiv_eq, mfderiv_const, ← hz, hA.fderiv] at h1
      exact (congrArg A' hw).trans (DFunLike.congr_fun h1 v).symm
    · have h1 : w = 0 :=
        hw.trans (DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hm) v)
      rw [h1, map_zero]
  have hp (k) : HasFDerivAt (fun z : Fin 3 → ℂ => z k) (.proj k : (Fin 3 → ℂ) →L[ℝ] ℂ) z :=
    hasFDerivAt_apply k z
  have hr (k) := reCLM.hasFDerivAt.comp z (hp k)
  have hi (k) := imCLM.hasFDerivAt.comp z (hp k)
  have hc : Continuous fun m : thickening modelRegion => ‖shadow m.1‖ :=
    ((equivRealProdCLM.symm.continuous.comp (.prodMk (by fun_prop) (by fun_prop)) :
      Continuous shadow).comp continuous_subtype_val).norm
  have h0 {r : ℝ} (h1 : ∀ᶠ m in 𝓝 m, ‖(modelBrane m).1 0‖ = r) : (conj (z 0) * w 0).re = 0 := by
    have h3 := h ((hasStrictFDerivAt_norm_sq (z 0)).hasFDerivAt.comp z (hp 0))
      (h1.mono fun m h => congrArg (· ^ 2) h)
    simp at h3
    rw [mul_re, conj_re, conj_im]
    linarith
  rcases (interior_subset m.2 : shadow m.1 ∈ modelRegion) with (h1 | h1) | h1
  · have h2 : ∀ᶠ m' : thickening modelRegion in 𝓝 m, ‖shadow m'.1‖ < 3 / 4 :=
      hc.continuousAt.eventually_lt continuousAt_const (h1.2.trans (by norm_num))
    have h3 := h2.mono fun m' hm => (modelBrane_apply m').1 hm
    obtain ⟨h4, h5, h6⟩ := h3.self_of_nhds
    exact .inl ⟨h4, h5, h6, h0 (h3.mono fun m h => h.1), h (hi 1) (h3.mono fun m h => h.2.1),
      h (hi 2) (h3.mono fun m h => h.2.2)⟩
  · have h2 : ∀ᶠ m' : thickening modelRegion in 𝓝 m, ‖shadow m'.1‖ ∈ Ioo (3 / 4) 3 :=
      hc.continuousAt.eventually (Ioo_mem_nhds (by linarith [h1.1]) (by linarith [h1.2]))
    have h3 := h2.mono fun m' hm => (modelBrane_apply m').2.1 ⟨hm.1.le, hm.2⟩
    obtain ⟨h4, h5, h6⟩ := h3.self_of_nhds
    exact .inr (.inl ⟨h4, h5, h6, h0 (h3.mono fun m h => h.1), h (hr 1) (h3.mono fun m h => h.2.1),
      h (hr 2) (h3.mono fun m h => h.2.2)⟩)
  · have h2 : ∀ᶠ m' : thickening modelRegion in 𝓝 m, 3 < ‖shadow m'.1‖ :=
      continuousAt_const.eventually_lt hc.continuousAt (by linarith [h1.1])
    have h3 := h2.mono fun m' hm => (modelBrane_apply m').2.2 hm.le
    obtain ⟨h4, h5, h6⟩ := h3.self_of_nhds
    have h7 := h (((hr 1).pow 2).add ((hr 2).pow 2)) (h3.mono fun m h => h.2.2.1)
    have h8 := h (((hr 1).mul (hi 2)).sub ((hr 2).mul (hi 1))) (h3.mono fun m h => h.2.2.2)
    simp at h7 h8
    exact .inr (.inr ⟨h4, h5, h6, h (hi 0) (h3.mono fun m h => h.1), by linarith, by linarith⟩)

end BareCurves

end
