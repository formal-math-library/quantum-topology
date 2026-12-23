/-
A disc after increasing changes of both coordinates.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea

/-!
# Discs on rectangles

Changing each coordinate of the plane by an increasing smooth function leaves a disc a disc.

## Main results

* `FloerAnalysis.BP.IsDisc.comp_rectangle`: the disc in the new coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Complex

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A disc after increasing changes of both coordinates. -/
theorem IsDisc.comp_rectangle {φ : ℂ → S} {O O' : Set ℂ} (hφ : IsDisc φ O) (hO' : IsOpen O')
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) (hmap : MapsTo (fun z : ℂ => (⟨f z.re, g z.im⟩ : ℂ)) O' O) :
    IsDisc (fun z : ℂ => φ ⟨f z.re, g z.im⟩) O' := by
  set F : ℂ → ℂ := fun z => ⟨f z.re, g z.im⟩
  have hs : ContDiff ℝ ∞ F :=
    equivRealProdCLM.symm.contDiff.comp
      ((hf.comp reCLM.contDiff).prodMk (hg.comp imCLM.contDiff))
  refine ⟨hO', hφ.contMDiffOn.comp hs.contMDiff.contMDiffOn hmap, fun a ha b hb e => ?_,
    fun z hz => ?_⟩
  · have h1 := hφ.injOn (hmap ha) (hmap hb) e
    exact Complex.ext ((strictMono_of_deriv_pos hf').injective (congrArg re h1))
      ((strictMono_of_deriv_pos hg').injective (congrArg im h1))
  · refine det_mfderiv_comp_pos (f := F) (g := φ) (hs.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (hmap hz)) ?_ (hφ.det_pos _ (hmap hz))
    let L : ℂ →L[ℝ] ℂ := (deriv f z.re • reCLM).smulRight (1 : ℂ) +
      (deriv g z.im • imCLM).smulRight I
    have hd : HasFDerivAt F L z := by
      have h1 : HasFDerivAt (fun w : ℂ => f w.re) (deriv f z.re • reCLM) z :=
        ((hf.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z reCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ => g w.im) (deriv g z.im • imCLM) z :=
        ((hg.differentiable (by simp)) z.im).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt
      refine ((h1.smul_const (1 : ℂ)).add (h2.smul_const I)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)
      apply Complex.ext <;> simp [F]
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hd.fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z = _)).symm
    show 0 < L.det
    rw [det_eq_im_conj_mul]
    simp [L, mul_pos (hf' z.re) (hg' z.im)]

end FloerAnalysis.BP

end
