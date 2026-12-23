/-
Two regular germs in independent directions are the two axes in suitable coordinates.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Two transverse germs in the plane

Two `C¹` curves through the origin of the plane with independent velocities are the images of the
two axes under a local homeomorphism of the plane, by the inverse function theorem.

## Main results

* `Canon.MarkedSurface.exists_openPartialHomeomorph_cross`: the coordinates.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Canon.MarkedSurface

/-- Two independent germs at the origin are the images of the axes under coordinates with any
prescribed small domain. -/
theorem exists_openPartialHomeomorph_cross {α β : ℝ → ℂ} {v w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hα : ContDiffOn ℝ 1 α (Ioo (-ρ) ρ)) (hβ : ContDiffOn ℝ 1 β (Ioo (-ρ) ρ))
    (hv : HasDerivAt α v 0) (hw : HasDerivAt β w 0) (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hvw : LinearIndependent ℝ ![v, w]) :
    ∃ Ψ : OpenPartialHomeomorph ℂ ℂ, 0 ∈ Ψ.source ∧ Ψ 0 = 0 ∧ Ψ.source ⊆ ball 0 ρ ∧
      ∀ s : ℝ, Ψ s = α s ∧ Ψ (s * Complex.I) = β s := by
  set F : ℂ → ℂ := fun z => α z.re + β z.im with hFdef
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hcd : ContDiffAt ℝ 1 F 0 := by
    refine ContDiffAt.add (ContDiffAt.comp (0 : ℂ) ?_ Complex.reCLM.contDiff.contDiffAt)
      (ContDiffAt.comp (0 : ℂ) ?_ Complex.imCLM.contDiff.contDiffAt)
    · exact hα.contDiffAt (isOpen_Ioo.mem_nhds h0)
    · exact hβ.contDiffAt (isOpen_Ioo.mem_nhds h0)
  let L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight v + Complex.imCLM.smulRight w
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hvw z.re z.im hz
    exact Complex.ext h1 h2
  let Le : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hLinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1
        hLinj⟩).toContinuousLinearEquiv
  have hLe : (Le : ℂ →L[ℝ] ℂ) = L := by ext z; rfl
  have hfd : HasFDerivAt F (Le : ℂ →L[ℝ] ℂ) 0 := by
    rw [hLe]
    have h1 := (hv.hasFDerivAt.comp (0 : ℂ) (g := α) (Complex.reCLM.hasFDerivAt (x := (0 : ℂ))))
    have h2 := (hw.hasFDerivAt.comp (0 : ℂ) (g := β) (Complex.imCLM.hasFDerivAt (x := (0 : ℂ))))
    refine (h1.add h2).congr_fderiv ?_
    ext z
    simp [L]
  let Ψ₀ := hcd.toOpenPartialHomeomorph F hfd (by norm_num)
  refine ⟨Ψ₀.restrOpen (ball 0 ρ) isOpen_ball, ?_, ?_, inter_subset_right, fun s => ⟨?_, ?_⟩⟩
  · exact ⟨hcd.mem_toOpenPartialHomeomorph_source hfd (by norm_num), mem_ball_self hρ⟩
  · show F 0 = 0
    simp [hFdef, hα0, hβ0]
  · show F s = α s
    simp [hFdef, hβ0]
  · show F (s * Complex.I) = β s
    simp [hFdef, hα0]

end Canon.MarkedSurface
