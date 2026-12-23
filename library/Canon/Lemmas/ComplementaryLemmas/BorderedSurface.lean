import Canon.Lemmas.SkeinCount.Bands.Loops
import Canon.Lemmas.SkeinCount.DiscBoundary
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Functions and circles on Riemann surfaces with boundary

## Main results

* `ComplementaryLemmas.continuousOn_of_boundary_eq_empty`: on a surface without boundary, a function which
  is holomorphic in the charts is continuous.
* `ComplementaryLemmas.contMDiff_circlePoint`, `ComplementaryLemmas.boundarySpeed_circlePoint`: the unit circle is a
  smooth curve on the boundary of the closed disc, with the disc on its left.
-/

noncomputable section

open Set Filter Topology Metric EuclideanHalfSpace BorderedRiemannSurface Canon.Models
open scoped Manifold ContDiff

namespace ComplementaryLemmas

/-- On a surface without boundary, a function which is holomorphic in the charts on an open set is
continuous there. -/
theorem continuousOn_of_boundary_eq_empty {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] (hX : (𝓡∂ 2).boundary X = ∅)
    {F : X → ℂ} {U : Set X} (hU : IsOpen U)
    (hF : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, DifferentiableOn ℂ
      (F ∘ e.symm ∘ ofComplex) {z | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' U}) :
    ContinuousOn F U := by
  refine fun p hp => ContinuousAt.continuousWithinAt ?_
  set e := chartAt (EuclideanHalfSpace 2) p
  have hs : p ∈ e.source := mem_chart_source _ _
  have hi : p ∈ (𝓡∂ 2).interior X := by
    rw [← ModelWithCorners.compl_boundary, hX]
    exact notMem_empty p
  have hmem : 0 < (toComplex (e p)).im ∧ ofComplex (toComplex (e p)) ∈ e.target ∩ e.symm ⁻¹' U := by
    rw [ofComplex_toComplex]
    exact ⟨toComplex_chart_im_pos (chart_mem_atlas _ _) hs hi, e.map_source hs,
      by rwa [mem_preimage, e.left_inv hs]⟩
  have hc := ((hF e (chart_mem_atlas _ _)).differentiableAt (((isOpen_lt continuous_const
    Complex.continuous_im).inter ((e.isOpen_inter_preimage_symm hU).preimage
      continuous_ofComplex)).mem_nhds hmem)).continuousAt
  refine (hc.comp (f := fun q => toComplex (e q))
    (CayleyDisc.continuous_toComplex.continuousAt.comp (e.continuousAt hs))).congr ?_
  filter_upwards [e.open_source.mem_nhds hs] with q hq
  simp only [Function.comp_apply, ofComplex_toComplex, e.left_inv hq]

/-- A point of the unit circle as a point of the closed disc. -/
def circlePoint (z : Circle) : CayleyDisc.Surface :=
  ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩

/-- The boundary circle of the disc, run by the angle. -/
theorem circlePoint_comp_exp : (fun t : ℝ => circlePoint (Circle.exp t)) =
    SkeinsOnBranes.Disc.circleCurve ∘ fun t => (2 * Real.pi)⁻¹ * t := by
  funext t
  refine CayleyDisc.val_injective ?_
  rw [Function.comp_apply, SkeinsOnBranes.Disc.val_circleCurve,
    mul_inv_cancel_left₀ (by positivity)]
  rfl

/-- The boundary circle of the disc is smooth. -/
theorem contMDiff_circlePoint :
    ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t : ℝ => circlePoint (Circle.exp t) := by
  rw [circlePoint_comp_exp]
  exact SkeinsOnBranes.Disc.contMDiff_circleCurve.comp (contDiff_const.mul contDiff_id).contMDiff

/-- The boundary circle of the disc has the disc on its left. -/
theorem boundarySpeed_circlePoint (t : ℝ) :
    0 < boundarySpeed (fun t : ℝ => circlePoint (Circle.exp t)) univ t := by
  rw [circlePoint_comp_exp]
  refine SkeinsOnBranes.boundarySpeed_comp_reparam_pos SkeinsOnBranes.Disc.contMDiff_circleCurve ?_
    (SkeinsOnBranes.Disc.boundarySpeed_circleCurve _)
  rw [((hasDerivAt_id' t).const_mul (2 * Real.pi)⁻¹).deriv]
  positivity

/-- The boundary of the disc is the unit circle. -/
theorem range_circlePoint : range circlePoint = (𝓡∂ 2).boundary CayleyDisc.Surface := by
  ext z
  rw [CayleyDisc.mem_boundary_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact Circle.norm_coe w
  · exact fun h => ⟨⟨CayleyDisc.val z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

end ComplementaryLemmas
