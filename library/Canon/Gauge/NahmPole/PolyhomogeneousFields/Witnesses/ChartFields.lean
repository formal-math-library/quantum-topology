/-
Fields on the closed four-ball with given components in one chart.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields.Witnesses.BallFields
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Fields with given components in a chart

For a chart of the closed ball and a function `g` of its coordinates, smooth for `y > 0` and with
compact support in the chart, the one-form `g dz^ν` extends by zero to the open ball.  So there
are fields with exactly these components in that chart, however singular `g` is at `y = 0`.

## Main definitions and results

* `KapustinWitten.BallModel.chartFields`: the fields `g dz^ν`, `g' dz^ν'`.
* `KapustinWitten.BallModel.connectionIn_chartFields`, `higgsIn_chartFields`: their components.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BallModel

/-- The point of the ball with given ambient coordinates; the centre outside the ball. -/
def ballPoint (v : EuclideanSpace ℝ (Fin 4)) : Ball :=
  if h : ‖v‖ ≤ 1 then Manifold.ClosedBall.mk v h else Manifold.ClosedBall.mk 0 (by simp)

/-- It inverts the inclusion. -/
theorem ballPoint_val (x : Ball) : ballPoint x.val = x := by
  rw [ballPoint, dif_pos x.norm_val_le]
  exact Manifold.ClosedBall.ext rfl

/-- It is smooth on the open ball. -/
theorem contMDiffAt_ballPoint {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ ballPoint v := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) :=
    ⟨(1 + ‖v‖) / 2, (3 + ‖v‖) / 4, by positivity, by linarith⟩
  have hb : ∀ w, ‖b w • w‖ ≤ 1 := fun w => by
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    by_cases hw : ‖w‖ ≤ 1
    · exact mul_le_one₀ b.le_one (norm_nonneg w) hw
    · rw [b.zero_of_le_dist (by rw [dist_zero_right]; show (3 + ‖v‖) / 4 ≤ ‖w‖; linarith),
        zero_mul]
      exact zero_le_one
  refine (Manifold.ClosedBall.contMDiff_mk (b.contDiff.smul contDiff_id).contMDiff hb v
    ).congr_of_eventuallyEq ?_
  filter_upwards [b.eventuallyEq_one_of_mem_ball (x := v)
      (by simpa [b] using (show ‖v‖ < (1 + ‖v‖) / 2 by linarith)),
    Metric.isOpen_ball.mem_nhds (show v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 by
      simpa using hv)] with w hw hw1
  rw [ballPoint, dif_pos (mem_ball_zero_iff.1 hw1).le]
  refine Manifold.ClosedBall.ext ?_
  simp [hw]

/-- The coordinates in the chart of the point with given ambient coordinates. -/
def chartCoord (φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4))
    (v : EuclideanSpace ℝ (Fin 4)) : Coord :=
  coords φ (ballPoint v)

open scoped Classical in
/-- The one-form `g dz^ν` of the chart on the open ball, zero outside the chart. -/
def chartForm (φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)) (ν : Fin 4) (g : Coord → ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  if ballPoint v ∈ φ.source then
    g (chartCoord φ v) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν).comp
        (fderiv ℝ (chartCoord φ) v)
  else 0

variable {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)}

/-- The coordinates are smooth in the ambient ones. -/
theorem contDiffAt_chartCoord (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ < 1) (hs : ballPoint v ∈ φ.source) :
    ContDiffAt ℝ ∞ (chartCoord φ) v :=
  contMDiffAt_iff_contDiffAt.1
    (((contMDiffOn_coords hφ).contMDiffAt (φ.open_source.mem_nhds hs)).comp v
      (contMDiffAt_ballPoint hv))

/-- `g dz^ν` is smooth on the open ball. -/
theorem contDiffOn_chartForm (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (ν : Fin 4)
    {g : Coord → ℝ} (hg : ContDiffOn ℝ ∞ g {z | 0 < z 3}) (hgc : HasCompactSupport g)
    (hgs : tsupport g ∩ {z | 0 ≤ z 3} ⊆ domain φ) :
    ContDiffOn ℝ ∞ (chartForm φ ν g) (Metric.ball 0 1) := by
  intro v hv
  have hv' : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
  refine ContDiffAt.contDiffWithinAt ?_
  have hcont := (contMDiffAt_ballPoint hv').continuousAt
  set K := param φ '' (tsupport g ∩ {z : Coord | 0 ≤ z 3}) with hKdef
  by_cases hs : ballPoint v ∈ φ.source
  · have hd : coords φ (ballPoint v) ∈ domain φ := coords_mem_domain hs
    have hy : 0 < chartCoord φ v 3 := by
      refine (param_mem_interior_iff hφ hd).1 ?_
      rw [param_coords hs, Manifold.ClosedBall.interior_eq, ballPoint, dif_pos hv'.le]
      exact hv'
    have hc := contDiffAt_chartCoord hφ hv' hs
    refine (((hg.contDiffAt ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hy)).comp v
      hc).smul ((contDiffAt_const (c := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν :
        Coord →L[ℝ] ℝ))).clm_comp (hc.fderiv_right le_rfl))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.preimage_mem_nhds (φ.open_source.mem_nhds hs)] with w hw
    rw [chartForm, if_pos (show ballPoint w ∈ φ.source from hw)]
    rfl
  · have hK : IsClosed K :=
      ((hgc.inter_right (isClosed_le continuous_const (continuous_apply 3))).image_of_continuousOn
        ((contMDiffOn_param hφ).continuousOn.mono hgs)).isClosed
    have hnot : ballPoint v ∉ K := by
      rintro ⟨z, hz, h⟩
      exact hs (h ▸ param_mem_source (hgs hz))
    refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hnot)] with w hw
    rw [chartForm]
    split_ifs with hw'
    · by_cases h0 : g (chartCoord φ w) = 0
      · rw [h0, zero_smul]
      · exact absurd ⟨chartCoord φ w, ⟨subset_tsupport g h0,
          nonneg_of_mem_domain (coords_mem_domain hw')⟩, param_coords hw'⟩ hw
    · rfl

/-- In the chart the components of `g dz^ν` are `g` in the direction `ν` and zero in the others. -/
theorem chartForm_frame (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (ν : Fin 4)
    (g : Coord → ℝ) {z : Coord} (hz : z ∈ domain φ) (hy : 0 < z 3) (μ : Fin 4) :
    chartForm φ ν g (param φ z).val (valDeriv (param φ z) (frame φ z μ)) =
      (Pi.single ν (g z) : Fin 4 → ℝ) μ := by
  set P : Coord → EuclideanSpace ℝ (Fin 4) := fun w => (param φ w).val with hP
  have hnhds : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩) inter_subset_left
  have hPd : fderiv ℝ P z (Pi.single μ 1) = valDeriv (param φ z) (frame φ z μ) := by
    have h1 := mfderiv_comp_mfderivWithin z
      ((Manifold.ClosedBall.contMDiff_val (param φ z)).mdifferentiableAt (by simp))
      ((contMDiffOn_param hφ z hz).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt)
    rw [mfderivWithin_eq_fderivWithin] at h1
    rw [← fderivWithin_of_mem_nhds (f := P) hnhds,
      show P = Manifold.ClosedBall.val ∘ param φ from rfl, h1]
    rfl
  have hs : ballPoint (param φ z).val ∈ φ.source := by
    rw [ballPoint_val]; exact param_mem_source hz
  have hlt : ‖(param φ z).val‖ < 1 := by
    have hi := (param_mem_interior_iff hφ hz).2 hy
    rw [Manifold.ClosedBall.interior_eq] at hi
    exact hi
  have hcz : ∀ w ∈ domain φ, chartCoord φ (P w) = w := fun w hw => by
    rw [chartCoord, hP, ballPoint_val, coords_param hw]
  have hPdiff : DifferentiableAt ℝ P z :=
    ((contMDiffOn_iff_contDiffOn.1 (Manifold.ClosedBall.contMDiff_val.comp_contMDiffOn
      (contMDiffOn_param hφ))).contDiffAt hnhds).differentiableAt (by simp)
  have hchain := fderiv_comp z ((contDiffAt_chartCoord hφ hlt hs).differentiableAt (by simp)) hPdiff
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (show chartCoord φ ∘ P =ᶠ[𝓝 z] id from
    eventually_of_mem hnhds fun w hw => hcz w hw), fderiv_id] at hchain
  rw [chartForm, if_pos hs, ← hPd]
  show g (chartCoord φ (P z)) • (fderiv ℝ (chartCoord φ) (P z) (fderiv ℝ P z (Pi.single μ 1))) ν = _
  rw [← ContinuousLinearMap.comp_apply, ← hchain, hcz z hz, ContinuousLinearMap.id_apply]
  rcases eq_or_ne μ ν with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm]

variable (φ) in
/-- The fields with connection `g dz^ν` and one-form `g' dz^ν'` of the chart. -/
def chartFields (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (ν ν' : Fin 4)
    {g g' : Coord → ℝ} (hg : ContDiffOn ℝ ∞ g {z | 0 < z 3}) (hgc : HasCompactSupport g)
    (hgs : tsupport g ∩ {z | 0 ≤ z 3} ⊆ domain φ) (hg' : ContDiffOn ℝ ∞ g' {z | 0 < z 3})
    (hgc' : HasCompactSupport g') (hgs' : tsupport g' ∩ {z | 0 ≤ z 3} ⊆ domain φ) :
    Fields (bundle (⊤ : Submonoid ℝ)) :=
  formFields (chartForm φ ν g) (chartForm φ ν' g') (contDiffOn_chartForm hφ ν hg hgc hgs)
    (contDiffOn_chartForm hφ ν' hg' hgc' hgs')

variable {hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball} {ν ν' : Fin 4} {g g' : Coord → ℝ}
  {hg : ContDiffOn ℝ ∞ g {z | 0 < z 3}} {hgc : HasCompactSupport g}
  {hgs : tsupport g ∩ {z | 0 ≤ z 3} ⊆ domain φ} {hg' : ContDiffOn ℝ ∞ g' {z | 0 < z 3}}
  {hgc' : HasCompactSupport g'} {hgs' : tsupport g' ∩ {z | 0 ≤ z 3} ⊆ domain φ} {i : PUnit}
  {z : Coord}

/-- The components of the connection. -/
theorem connectionIn_chartFields (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (chartFields φ hφ ν ν' hg hgc hgs hg' hgc' hgs').connectionIn φ i z = Pi.single ν (g z) :=
  (connectionIn_formFields hφ hz hy).trans (funext fun μ => chartForm_frame hφ ν g hz hy μ)

/-- The components of the one-form. -/
theorem higgsIn_chartFields (hz : z ∈ domain φ) (hy : 0 < z 3) :
    (chartFields φ hφ ν ν' hg hgc hgs hg' hgc' hgs').higgsIn φ i z = Pi.single ν' (g' z) :=
  (higgsIn_formFields hφ hz hy).trans (funext fun μ => chartForm_frame hφ ν' g' hz hy μ)

end KapustinWitten.BallModel

end
