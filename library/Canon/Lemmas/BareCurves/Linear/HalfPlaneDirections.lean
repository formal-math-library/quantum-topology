/-
Functions on surfaces with values in the upper half plane, at the boundary.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Directions of the boundary in the upper half plane

A function on a surface with values in the upper half plane that is holomorphic at a boundary point,
where it is real, carries the direction of the boundary to a positive direction.

## Main result

* `BareCurves.exists_mvfderiv_eq_of_im_nonneg`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- At a local minimum on the boundary the derivative in an inward direction is not negative. -/
private theorem mvfderiv_nonneg {κ : S → ℝ} {p : S} (hκ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) κ p)
    (h : IsLocalMin κ p) {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    0 ≤ mvfderiv (𝓡∂ 2) κ p v := by
  have h1 : HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) p κ) (mvfderiv (𝓡∂ 2) κ p)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p p) := hκ.hasMFDerivAt.2
  have h2 : IsLocalMinOn (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) p κ) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) p p) := by
    have h2 := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto
    rw [extChartAt_to_inv] at h2
    filter_upwards [nhdsWithin_le_nhds (h2.eventually h)] with y hy
    change κ ((extChartAt (𝓡∂ 2) p).symm (extChartAt (𝓡∂ 2) p p)) ≤ _
    rwa [extChartAt_to_inv]
  refine h2.hasFDerivWithinAt_nonneg h1 (mem_posTangentConeAt_of_segment_subset
    ((𝓡∂ 2).convex_range.segment_subset (mem_range_self _) ?_))
  have h3 : extChartAt (𝓡∂ 2) p p ∈ range (𝓡∂ 2) := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at h3 ⊢
  exact add_nonneg h3 hv

/-- Functions with values in the upper half plane carry the direction of the boundary to positive
numbers. -/
theorem exists_mvfderiv_eq_of_im_nonneg {κ : S → ℂ} {p : S}
    (hκ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) κ p) (h0 : (κ p).im = 0) (h : ∀ᶠ q in 𝓝 p, 0 ≤ (κ q).im)
    (hh : ∀ a, mvfderiv (𝓡∂ 2) κ p (turn a) = Complex.I * mvfderiv (𝓡∂ 2) κ p a) {r : ℝ}
    (hr : 0 ≤ r) : ∃ c : ℝ, 0 ≤ c ∧ mvfderiv (𝓡∂ 2) κ p (EuclideanSpace.single 1 r) = c := by
  have h1 : IsLocalMin (fun q => (κ q).im) p := by
    filter_upwards [h] with q hq
    rwa [h0]
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => (κ q).im) p
      (Complex.imCLM.comp (mvfderiv (𝓡∂ 2) κ p)) :=
    Complex.imCLM.hasMFDerivAt.comp p hκ.hasMFDerivAt
  have h3 {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : 0 ≤ (mvfderiv (𝓡∂ 2) κ p v).im := by
    have h3 := mvfderiv_nonneg h2.mdifferentiableAt h1 hv
    rwa [show mvfderiv (𝓡∂ 2) (fun q => (κ q).im) p = _ from h2.mfderiv] at h3
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 r with hv
  have h4 := h3 (v := v) (by simp [hv])
  have h5 := h3 (v := -v) (by simp [hv])
  have h6 := h3 (v := turn v) (by simp [hv, turn, hr])
  rw [hh] at h6
  rw [show mvfderiv (𝓡∂ 2) κ p (-v) = _ from map_neg (mvfderiv (𝓡∂ 2) κ p) v] at h5
  refine ⟨(mvfderiv (𝓡∂ 2) κ p v).re, by simpa using h6, Complex.ext rfl ?_⟩
  simp only [Complex.neg_im] at h5
  exact (le_antisymm (neg_nonneg.1 h5) h4).trans (Complex.ofReal_im _).symm

end BareCurves
