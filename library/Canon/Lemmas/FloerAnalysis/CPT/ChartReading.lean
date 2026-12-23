/-
A rescaled solution read in a chart.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient

/-!
# Rescaled solutions in a chart

For a solution `v` on the part of the strip in `D`, a chart `φ` and a rescaling, the map
`φ ∘ v ∘ scaleMap σ l c` is smooth, solves the rescaled equation with the coefficients of the
chart, and has gradient bounded by that of `e ∘ v` times the scale.

## Main results

* `FloerAnalysis.exists_dist_embedding_lt`: points with image near that of a point are near it.
* `FloerAnalysis.IsStripSolution.scaled_contDiffOn`, `.scaled_equation`, `.scaled_gradient_le`.
-/

open Set Metric
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ E] [ChartedSpace E X] [NormedSpace ℝ W] in
/-- A point whose image under the embedding is near that of a point of a chart lies in the chart,
near the point. -/
theorem exists_dist_embedding_lt {φ : OpenPartialHomeomorph X E} {e : X → W}
    (he : Topology.IsInducing e) {x : X} (hx : x ∈ φ.source) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ y, dist (e y) (e x) < ε → y ∈ φ.source ∧ φ y ∈ ball (φ x) r := by
  have hU : φ.source ∩ φ ⁻¹' ball (φ x) r ∈ 𝓝 x :=
    Filter.inter_mem (φ.open_source.mem_nhds hx)
      ((φ.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr))
  rw [he.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.1 hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨ε, hε, fun y hy => hVU (show e y ∈ V from hεV hy)⟩

variable [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X}
  {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {φ : OpenPartialHomeomorph X E} {σ l : ℝ} {c ζ : ℝ × ℝ}

/-- A solution read in a chart after a rescaling is smooth. -/
theorem IsStripSolution.scaled_contDiffOn (h : IsStripSolution T₀ T₁ J D v)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {R : Set (ℝ × ℝ)}
    (hD : MapsTo (scaleMap σ l c) R (D ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hφR : MapsTo (v ∘ scaleMap σ l c) R φ.source) :
    ContDiffOn ℝ ∞ ((φ ∘ v) ∘ scaleMap σ l c) R :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp
    (h.contMDiffOn.comp contDiff_scaleMap.contMDiff.contMDiffOn hD) hφR)

/-- At a point of `D` in the open strip a solution is differentiable. -/
theorem IsStripSolution.mdifferentiableAt (h : IsStripSolution T₀ T₁ J D v) {z : ℝ × ℝ}
    (hz : z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z :=
  (h.contMDiffOn.contMDiffAt (Filter.inter_mem (h.isOpen.mem_nhds hz.1)
    (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2)
      (prod_mono Ioo_subset_Icc_self subset_rfl)))).mdifferentiableAt (by simp)

/-- A solution read in a chart after a rescaling solves the rescaled equation. -/
theorem IsStripSolution.scaled_equation (h : IsStripSolution T₀ T₁ J D v)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (hz : scaleMap σ l c ζ ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) (hs : v (scaleMap σ l c ζ) ∈ φ.source) :
    fderiv ℝ ((φ ∘ v) ∘ scaleMap σ l c) ζ (1, 0) +
      (σ • chartCoeff φ J (scaleMap σ l c ζ, φ (v (scaleMap σ l c ζ))))
        (fderiv ℝ ((φ ∘ v) ∘ scaleMap σ l c) ζ (0, 1)) = 0 := by
  have hd : DifferentiableAt ℝ (φ ∘ v) (scaleMap σ l c ζ) :=
    mdifferentiableAt_iff_differentiableAt.1
      (((mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt hs).comp
        (scaleMap σ l c ζ) (h.mdifferentiableAt hz))
  exact fderiv_scaleMap_equation hd
    (fderiv_comp_equation hφ (h.mdifferentiableAt hz) hs (h.equation _ hz))

/-- Where the embedding is bounded below in the chart, the gradient of a rescaled solution read in
the chart is bounded by the gradient of its image in the ambient space times the scale. -/
theorem IsStripSolution.scaled_gradient_le (h : IsStripSolution T₀ T₁ J D v)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {cE G : ℝ} (hcE : 0 ≤ cE) (hσ : |σ| = 1) (hl : 0 < l)
    (hz : scaleMap σ l c ζ ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ) (hs : v (scaleMap σ l c ζ) ∈ φ.source)
    (hlow : ∀ w : E, ‖w‖ ≤ cE * ‖fderiv ℝ (e ∘ φ.symm) (φ (v (scaleMap σ l c ζ))) w‖)
    (hG : ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) (scaleMap σ l c ζ)‖ ≤ G / l) :
    ‖fderiv ℝ ((φ ∘ v) ∘ scaleMap σ l c) ζ‖ ≤ cE * G := by
  set w := scaleMap σ l c ζ
  have hS : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 w :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz.2)
      (prod_mono Ioo_subset_Icc_self subset_rfl)
  rw [fderivWithin_of_mem_nhds hS] at hG
  have hG0 : 0 ≤ G / l := (norm_nonneg _).trans hG
  have hvd := h.mdifferentiableAt hz
  have hd : DifferentiableAt ℝ (φ ∘ v) w := mdifferentiableAt_iff_differentiableAt.1
    (((mdifferentiable_of_mem_maximalAtlas hφ).mdifferentiableAt hs).comp w hvd)
  have hgd : DifferentiableAt ℝ (e ∘ φ.symm) ((φ ∘ v) w) :=
    ((contDiffOn_comp_symm hφ he).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hs))).differentiableAt (by simp)
  have heq : e ∘ v =ᶠ[𝓝 w] (e ∘ φ.symm) ∘ (φ ∘ v) := by
    filter_upwards [hvd.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs)] with ξ hξ
    exact (congrArg e (φ.left_inv hξ)).symm
  have hG0' : 0 ≤ G := by
    have := mul_nonneg hG0 hl.le
    rwa [div_mul_cancel₀ _ hl.ne'] at this
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hcE hG0') fun a => ?_
  have hder : fderiv ℝ ((φ ∘ v) ∘ scaleMap σ l c) ζ a = fderiv ℝ (φ ∘ v) w (scaleLin σ l a) := by
    rw [(hd.hasFDerivAt.comp ζ hasFDerivAt_scaleMap).fderiv]
    rfl
  rw [hder, mul_assoc cE]
  refine (hlow _).trans (mul_le_mul_of_nonneg_left ?_ hcE)
  rw [show φ (v w) = (φ ∘ v) w from rfl, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp w hgd hd, ← heq.fderiv_eq]
  calc ‖fderiv ℝ (e ∘ v) w (scaleLin σ l a)‖ ≤ G / l * (l * ‖a‖) :=
        ((fderiv ℝ (e ∘ v) w).le_opNorm _).trans (mul_le_mul hG
          (((scaleLin σ l).le_opNorm a).trans
            (mul_le_mul_of_nonneg_right (norm_scaleLin_le hσ hl.le) (norm_nonneg a)))
          (norm_nonneg _) hG0)
    _ = G * ‖a‖ := by field_simp

end FloerAnalysis
