import Canon.Lemmas.Bordism.AnnulusGluing

/-!
# The charts of the boundary circles of the annulus as charts of a black boundary

The chart of a boundary circle of the annulus by the standard circle of the plane is a chart of
the black boundary, in the sense of `OpenClosedCobordism.IsBoundaryChart`, of every cobordism
on the annulus whose black boundary is that circle, for the right direction of the circle, and
it is none for the other direction.

* `WindowAnnulus.isBoundaryChart_circleChart`: the chart, for the right direction.
* `WindowAnnulus.not_isBoundaryChart_circleChart`: no chart for the other direction.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff

noncomputable section

namespace WindowAnnulus

/-- The chart of the circle `{u = e}` of the annulus by the standard circle is a chart of the
black boundary, along `ε` times the counterclockwise unit tangent, of a cobordism on the annulus
with the standard orientation whose black boundary is that circle, when `ε` has the sign
of the radial chart: `ε < 0` on the circle `{u = 1}`, where the outward vector points up, and
`ε > 0` on the circle `{u = 0}`, where it points down. -/
theorem isBoundaryChart_circleChart {S : Type}
    (F : JanichStructure (m := 2) Ann 2) (col : ConnectedComponents (F.face 1) → S)
    {e : unitInterval} (hF : F.face 0 = circ e)
    (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hτ : ∀ q, τ q = ε • stdTangent 0 ![0] q) (hε : 0 < ((chartSign e : ℝˣ) : ℝ) * ε) :
    OpenClosedCobordism.IsBoundaryChart (S := S)
      { carrier := Ann, faces := F, orientation := orientation, colouring := col }
      (stdOneManifold 0 ![0]) τ (circleChart e) (range (circleChart e)) := by
  obtain ⟨hΨ, hsm⟩ := circleChart_clauses e
  refine ⟨?_, isClopen_preimage_range_circleChart e hF, rfl, hΨ, fun p => ⟨hsm p, ?_⟩⟩
  · rw [range_circleChart]
    exact hF.ge
  · intro _ b hb hout
    have hb11 := radial_of_exists_coord_eq_zero (P := fun r => r < 0) hout
    rw [hτ, stdTangent_circle p.2] at hb
    refine (circleChart_orientation_iff_of_second e stdOneManifold_eq_stdCircle
      (fun _ hq => extend_circleChart e _ hq) p.2 ε b hb).2 ?_
    rw [← mul_assoc]
    exact mul_neg_of_pos_of_neg hε hb11

/-- With the other sign of `ε` the chart of the circle `{u = e}`, `e = 0` or `e = 1`, is not a
chart of the black boundary: the basis of an outward vector and the image of the tangent
vector is negative. -/
theorem not_isBoundaryChart_circleChart {S : Type}
    (F : JanichStructure (m := 2) Ann 2) (col : ConnectedComponents (F.face 1) → S)
    {e : unitInterval} (he : e = 0 ∨ e = 1)
    (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hτ : ∀ q, τ q = ε • stdTangent 0 ![0] q) (hε : ((chartSign e : ℝˣ) : ℝ) * ε < 0)
    (A : Set Ann) :
    ¬ OpenClosedCobordism.IsBoundaryChart (S := S)
      { carrier := Ann, faces := F, orientation := orientation, colouring := col }
      (stdOneManifold 0 ![0]) τ (circleChart e) A := by
  rintro ⟨-, -, -, -, h⟩
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  obtain ⟨b, hb0, hb1⟩ := exists_basis_circleChart_of_second e stdOneManifold_eq_stdCircle
    (F := Function.extend Subtype.val (circleChart e) fun _ => circleChart e stdCirclePoint)
    (fun _ hq => extend_circleChart e _ hq) stdCirclePoint.2 hε0 (c := -1) (by norm_num)
  have hout : EuclideanQuadrant.IsOutward
      (extChartAt (modelWithCornersEuclideanQuadrant 2) (circleChart e stdCirclePoint)
        (circleChart e stdCirclePoint)) (b 0) :=
    ⟨1, extChartAt_self_one _ he, by rw [hb0]; simp⟩
  have ho := (h stdCirclePoint).2 (cornerIndex_circleMap he _) b
    (by rw [hτ, stdTangent_circle stdCirclePoint.2]; exact hb1) hout
  have hpos := (circleChart_orientation_iff_of_second e stdOneManifold_eq_stdCircle
    (fun _ hq => extend_circleChart e _ hq) stdCirclePoint.2 ε b hb1).1 ho
  rw [hb0] at hpos
  simp at hpos
  linarith

end WindowAnnulus
