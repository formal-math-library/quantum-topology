/-
First lemmas: angle functions of a cross.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Angle functions of a cross: first lemmas

## Main results

* `FloerAnalysis.IsStraightening.det_mfderiv_pos`: straightening charts preserve orientation.
-/

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The coordinates of a straightening chart are smooth functions of the surface. -/
theorem IsStraightening.contMDiffOn {n : ℕ∞} {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : IsStraightening n p Ψ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n Ψ Ψ.source :=
  (h.contDiffOn_symm.contMDiffOn.comp
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).mono h.source_subset)
    fun _ hx => mem_image_of_mem _ hx).congr fun x hx => by
      simp [(chartAt ℂ p).left_inv (h.source_subset hx)]

/-- The inverse of a straightening chart is smooth. -/
theorem IsStraightening.contMDiffOn_symm {n : ℕ∞} {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : IsStraightening n p Ψ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n Ψ.symm Ψ.target := by
  have hs : ∀ w ∈ Ψ.target, Ψ.symm w ∈ (chartAt ℂ p).source := fun w hw =>
    h.source_subset (Ψ.map_target hw)
  exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).comp
    (h.target_eq.symm ▸ h.contDiffOn.contMDiffOn)
    fun w hw => (chartAt ℂ p).map_source (hs w hw)).congr fun w hw => by
      simp [(chartAt ℂ p).left_inv (hs w hw)]

/-- A straightening chart preserves orientation. -/
theorem IsStraightening.det_mfderiv_pos {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : IsStraightening ⊤ p Ψ) {x : S} (hx : x ∈ Ψ.source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det := by
  have hz := Ψ.map_source hx
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (Ψ x) :=
    (h.contMDiffOn_symm.contMDiffAt (Ψ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm (Ψ x)) := by
    rw [Ψ.left_inv hx]
    exact (h.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : Ψ.symm (Ψ x) ∈ (chartAt ℂ p).source := h.source_subset (Ψ.map_target hz)
  have h1 := det_mfderiv_comp (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℂ)) (chart_mem_atlas ℂ p) hc) hd
  rw [mfderiv_eq_fderiv] at h1
  have h2 : 0 < (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) (Ψ x)).det :=
    h.det_pos _ (h.target_eq ▸ hz)
  have h3 := pos_of_mul_pos_right (h1 ▸ h2) (det_mfderiv_chartAt_pos hc).le
  have h4 := det_mfderiv_pos_of_leftInverse hd' hd
    (eventually_of_mem (Ψ.open_target.mem_nhds hz) fun w hw => Ψ.right_inv hw) h3
  rwa [Ψ.left_inv hx] at h4

namespace Stab

omit [RiemannSurface S] in
/-- A differentiable function to a vector space has its derivative as that of its expression in
the chart at the point. -/
theorem hasFDerivAt_comp_chartAt_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : S → F} {p : S} (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) G p) :
    HasFDerivAt (G ∘ (chartAt ℂ p).symm) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) G p : ℂ →L[ℝ] F)
      (chartAt ℂ p p) := by
  have h' := h.hasMFDerivAt.2
  simp [writtenInExtChartAt] at h'
  exact hasFDerivWithinAt_univ.1 h'

end Stab

end FloerAnalysis
