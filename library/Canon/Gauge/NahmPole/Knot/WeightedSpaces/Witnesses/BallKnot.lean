/-
A circle in the boundary of the closed four-ball.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Gauge.NahmPole.EdgeSobolev.Witnesses.Ball
import Canon.Lemmas.StatementNotions.NahmPole.KnotCircles

/-!
# A knot in the boundary of the closed four-ball

The inversion about the pole carries the unit circle of the boundary plane of the half space to a
great circle in the boundary sphere of the closed four-ball; it is straightened by the inversion
followed by the charts straightening the circle.

## Main results

* `KapustinWitten.BallModel.isBoundaryLink_ballCircle`: the circle is a knot.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BallModel

open KnotCircles HalfSpace

/-- The inversion chart of the ball about the pole. -/
def inversionChart : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4) :=
  Manifold.ClosedBall.chart (LinearIsometryEquiv.refl ℝ _)

theorem inversionChart_mem_maximalAtlas :
    inversionChart ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball :=
  Manifold.ClosedBall.chart_mem_maximalAtlas _

theorem inversionChart_target : inversionChart.target = univ :=
  Manifold.ClosedBall.chart_target _

/-- The great circle that is the image of the unit circle of the boundary plane. -/
def ballCircle : Set Ball := inversionChart.symm '' circle 1

theorem mem_ballCircle_iff {x : Ball} (hx : x ∈ inversionChart.source) :
    x ∈ ballCircle ↔ inversionChart x ∈ circle 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [inversionChart.right_inv (by rw [inversionChart_target]; trivial)]
  · exact fun h => ⟨_, h, inversionChart.left_inv hx⟩

/-- The straightening of an arc of the circle. -/
def arcChart (σ : Bool) (s : ℝ) : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4) :=
  inversionChart.trans (circleChart 1 σ s)

theorem source_arcChart (σ : Bool) (s : ℝ) : (arcChart σ s).source =
    inversionChart.source ∩ inversionChart ⁻¹' (circleChart 1 σ s).source :=
  inversionChart.trans_source _

theorem arcChart_mem_maximalAtlas (σ : Bool) (s : ℝ) :
    arcChart σ s ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball := by
  have h := circleChart_mem_maximalAtlas (r := 1) σ s one_pos
  have hi := inversionChart_mem_maximalAtlas
  refine (arcChart σ s).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas h).comp
      ((contMDiffOn_of_mem_maximalAtlas hi).mono fun x hx => (source_arcChart σ s ▸ hx).1)
      fun x hx => (source_arcChart σ s ▸ hx).2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hi).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas h).mono fun y hy => hy.1)
      fun y hy => hy.2

theorem coords_arcChart (σ : Bool) (s : ℝ) (x : Ball) :
    coords (arcChart σ s) x = coords (circleChart 1 σ s) (inversionChart x) := rfl

theorem isStraightAlong_arcChart (σ : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    IsStraightAlong (arcChart σ s) ballCircle := by
  intro x hx
  rw [source_arcChart] at hx
  rw [mem_ballCircle_iff hx.1, coords_arcChart]
  exact isStraightAlong_circleChart σ s one_pos hs _ hx.2

theorem exists_arcChart {x : Ball} (hx : x ∈ ballCircle) :
    ∃ (σ : Bool) (s : ℝ), (s = 1 ∨ s = -1) ∧ x ∈ (arcChart σ s).source := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨σ, s, hs, hsrc⟩ := exists_circleChart one_pos hq
  have ht : q ∈ inversionChart.target := by rw [inversionChart_target]; trivial
  refine ⟨σ, s, hs, ?_⟩
  rw [source_arcChart]
  exact ⟨inversionChart.map_target ht, by rw [mem_preimage, inversionChart.right_inv ht]; exact hsrc⟩

theorem continuous_inversionChart_symm : Continuous inversionChart.symm := by
  rw [← continuousOn_univ, ← inversionChart_target]
  exact inversionChart.continuousOn_symm

/-- **The circle is a knot in the boundary of the ball.** -/
theorem isBoundaryLink_ballCircle : IsBoundaryLink ![ballCircle] := by
  refine ⟨fun i j h => absurd (Subsingleton.elim i j) h, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  obtain ⟨hc, hn⟩ := isCompact_circle one_pos
  refine ⟨(hc.image continuous_inversionChart_symm).isClosed,
    hn.image _ continuous_inversionChart_symm.continuousOn, fun x hx => ?_, fun x hx => ?_⟩
  all_goals obtain ⟨σ, s, hs, hsrc⟩ := exists_arcChart hx
  · rw [← ModelWithCorners.compl_interior, mem_compl_iff, ← param_coords hsrc,
      param_mem_interior_iff (arcChart_mem_maximalAtlas σ s) (coords_mem_domain hsrc),
      ((isStraightAlong_arcChart σ s hs x hsrc).1 hx).2.2]
    exact lt_irrefl 0
  · exact ⟨_, arcChart_mem_maximalAtlas σ s, hsrc, isStraightAlong_arcChart σ s hs⟩

end KapustinWitten.BallModel

end
