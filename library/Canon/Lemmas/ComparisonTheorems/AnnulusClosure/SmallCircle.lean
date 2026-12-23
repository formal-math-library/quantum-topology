/-
A small circle in the annulus.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.BoxCircle

/-!
# A small circle in the annulus

The unknot over the centre of the unit square is moved into the annulus. In a coordinate cube it is
the trivial circle beside the empty diagram.

## Main results

* `ComparisonTheorems.AnnulusClosure.smallCircle`: the circle, a framed link over the annulus.
* `ComparisonTheorems.AnnulusClosure.exists_chart_smallCircle`: the coordinate cube.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Homfly.Annulus (region)

/-- The unit square, halved and moved to the right side of the annulus. -/
def inset (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[5 / 4, -(1 / 4), 0] + (1 / 2 : ℝ) • p

/-- The differential of this map. -/
theorem fderiv_inset (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ inset p = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _ :=
  (((hasFDerivAt_id p).const_smul (1 / 2 : ℝ)).const_add _).fderiv

/-- The map embeds the thickened square into the thickened annulus and preserves the orientation. -/
theorem isEmbeddingFamily_inset : IsEmbeddingFamily (fun _ => PlanarAlgebra.standardBox 0) region
    fun _ : Fin 1 => inset := by
  refine ⟨fun _ => (contDiff_const.add (contDiff_id.const_smul _)).contDiffOn, fun _ p _ => ?_,
    fun i j p _ q _ h => ⟨Subsingleton.elim _ _, by simpa [inset] using h⟩, fun _ p hp => ?_⟩
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, fderiv_inset]
  · replace hp : shadow p ∈ interior (PlanarAlgebra.standardBox 0) := hp
    rw [PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm, interior_Icc, interior_Icc] at hp
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hp
    simp only [shadow, Nat.cast_zero, zero_add] at h0 h0' h1 h1'
    have hn : ‖shadow (inset p)‖ ^ 2 = (5 / 4 + p 0 / 2) ^ 2 + (p 1 / 2 - 1 / 4) ^ 2 := by
      rw [Annulus.norm_shadow, Real.sq_sqrt (by positivity)]
      simp [inset]
      ring
    rw [Annulus.mem_thickening_region]
    constructor <;> nlinarith [norm_nonneg (shadow (inset p))]

/-- The unknot of the square, moved into the annulus. -/
def smallCircle : ClosedLink region :=
  isEmbeddingFamily_inset.push fun _ => ⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩

/-- In a coordinate cube over the annulus the small circle is the trivial circle, and elsewhere it
has no points. -/
theorem exists_chart_smallCircle : ∃ φ, IsChartIn (thickening region) φ ∧
    ShowsPicture φ ∅ (ClosedLink.empty region).1 ∧ ShowsPicture φ trivialCircle smallCircle.1 ∧
      AgreeOff φ (ClosedLink.empty region).1 smallCircle.1 := by
  obtain ⟨φ, hφ, hS, hA⟩ := isEmbeddingFamily_inset.exists_chart 0 BoxUnknot.isChartIn_centreChart
  obtain ⟨-, h2, h3⟩ := BoxUnknot.unknotCurves_isCircle
  have h0 : (ClosedLink.empty region).1.points = ∅ := by
    simp [FramedCurves.points, ClosedLink.empty]
  have h1 : (pushUnion (fun _ : Fin 1 => inset) fun _ => BoxUnknot.noCurves).points = ∅ := by
    rw [isEmbeddingFamily_inset.points_pushUnion fun _ => BoxUnknot.noCurves_mem]
    simp only [BoxUnknot.noCurves_points, image_empty, iUnion_empty]
  refine ⟨φ, hφ, by simp [ShowsPicture, h0],
    hS (fun _ => ⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩) _ h2, ?_⟩
  have := hA (fun _ => ⟨BoxUnknot.noCurves, BoxUnknot.noCurves_mem⟩)
    (fun _ => ⟨BoxUnknot.unknotCurves, BoxUnknot.unknot_mem⟩)
    (fun j hj => absurd (Subsingleton.elim j 0) hj) h3
  rw [AgreeOff, h0, ← h1]
  exact this

/-- The small circle has points. -/
theorem points_smallCircle_ne_empty : smallCircle.1.points ≠ ∅ := fun h =>
  Nat.one_ne_zero ((AxisStrands.points_eq_empty_iff _).1 h).2

end ComparisonTheorems.AnnulusClosure
