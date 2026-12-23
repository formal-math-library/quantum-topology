/-
Maps of the strip without Dirichlet integral.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BreakingStrip
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Maps without Dirichlet integral

A continuously differentiable map of the closed strip `[0, 1] × ℝ` whose Dirichlet integral is
zero is constant.

## Main result

* `FloerAnalysis.eqOn_const_of_dirichletIntegral_eq_zero`.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace FloerAnalysis

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuously differentiable map of the strip without Dirichlet integral is constant. -/
theorem eqOn_const_of_dirichletIntegral_eq_zero {f : ℝ × ℝ → W}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1 ×ˢ univ)) (h : dirichletIntegral f univ = 0) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), f z = f w := by
  set U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hU
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hfU : ContDiffOn ℝ 1 f U := hf.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hcont : ContinuousOn (fderiv ℝ f) U := hfU.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hzero : ∀ z ∈ U, fderiv ℝ f z = 0 := by
    have hmeas : AEMeasurable (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2))
        (volume.restrict U) :=
      ContinuousOn.aemeasurable (ENNReal.continuous_ofReal.comp_continuousOn (hcont.norm.pow 2))
        hUo.measurableSet
    have hae : (fun z => ‖fderiv ℝ f z‖) =ᵐ[volume.restrict U] fun _ => (0 : ℝ) := by
      filter_upwards [(lintegral_eq_zero_iff' hmeas).1 h] with z hz
      have := ENNReal.ofReal_eq_zero.1 hz
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    intro z hz
    exact norm_eq_zero.1 (Measure.eqOn_open_of_ae_eq hae hUo hcont.norm continuousOn_const hz)
  have hconv : Convex ℝ U := (convex_Ioo 0 1).prod convex_univ
  have hmid : ((1 / 2 : ℝ), (0 : ℝ)) ∈ U := ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  have hconst : EqOn f (fun _ => f ((1 / 2 : ℝ), 0)) U := fun z hz =>
    hconv.is_const_of_fderivWithin_eq_zero (hfU.differentiableOn one_ne_zero)
      (fun x hx => by rw [fderivWithin_of_isOpen hUo hx]; exact hzero x hx) hz hmid
  have hS : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ closure U := by
    rw [hU, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  have hall := hconst.of_subset_closure hf.continuousOn continuousOn_const
    (prod_mono Ioo_subset_Icc_self subset_rfl) hS
  intro z hz w hw
  exact (hall hz).trans (hall hw).symm

end FloerAnalysis
