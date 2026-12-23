/-
Framings that turn along the vertical line of the half-plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.HalfPlaneMaps
import Canon.Lemmas.DefectTQFT.FRS.OrientedPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turning framings in the half-plane

The half-plane with the orientation of its coordinates, the line from the origin into it, and the
framings that turn along this line from downwards to upwards over either side.

## Main results

* `DefectTQFT.FRS.HalfPlane.isPositivePair_halfPlane_iff`: positive pairs are those of positive
  area.
* `DefectTQFT.FRS.HalfPlane.mfderivWithin_inwardLine`: the velocity of the line.
-/

open CategoryTheory MonoidalCategory MonObj Set Module
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS.HalfPlane

/-- The orientation of the half-plane by its two coordinates in their order. -/
def planeOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2) (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation)

/-- A pair of vectors of the half-plane is positive exactly when its area is positive. -/
theorem isPositivePair_halfPlane_iff (p : EuclideanHalfSpace 2) (u v : TangentSpace (𝓡∂ 2) p) :
    IsPositivePair planeOrientation p u v ↔ 0 < area (tangentCoord u) (tangentCoord v) := by
  refine (exists_basis_iff_det (chartBasis p) rfl u v).trans ?_
  rw [chartBasis_det]
  rfl

/-- The line from the point `x` of the boundary into the half-plane, in the slice. -/
def inwardLine (x s : ℝ) : EuclideanHalfSpace 2 × ℝ := (upperChart (x, s - 1), 0)

/-- The framing that turns along the line from downwards to upwards, over the side of `-σ` times
the second axis. -/
def turn (σ s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((-σ * Real.sin (Real.pi * s)) • EuclideanSpace.single 1 1, -Real.cos (Real.pi * s))

theorem turn_zero (σ : ℝ) : (turn σ 0).1 = 0 ∧ (turn σ 0).2 = -1 := by
  simp [turn]

/-- The velocity of the line is the first axis. -/
theorem mfderivWithin_inwardLine (x : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (inwardLine x) (Icc 0 1) s (1 : ℝ) =
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (x, t - 1)) s _ :=
    ((hasDerivAt_const s x).prodMk ((hasDerivAt_id s).sub_const 1)).hasFDerivAt.hasMFDerivAt
  have h1 := (hasMFDerivAt_upperChart (x, s - 1)
    (show (0 : ℝ) < s - 1 + 1 by linarith [hs.1])).comp s hl
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (inwardLine x) s _ :=
    h1.prodMk (hasMFDerivAt_const (0 : ℝ) s (I' := 𝓘(ℝ, ℝ)))
  rw [mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc (zero_lt_one' ℝ)) s (Ioc_subset_Icc_self hs)).uniqueMDiffWithinAt
    h2.mdifferentiableAt]
  erw [h2.mfderiv]
  refine Prod.ext ?_ rfl
  change ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      ((1 : ℝ) • ((0 : ℝ), (1 : ℝ))) = _
  simp

/-- On the unit square the chart sends the axes to the second and the first axis. -/
theorem mfderivWithin_upperChart_square {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (v : ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upperChart RibbonGraphB.unitSquare q v =
      (v.2 • EuclideanSpace.single 0 1 + v.1 • EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin 2)) := by
  have h := hasMFDerivAt_upperChart q (show (0 : ℝ) < q.2 + 1 by linarith [hq.2.1])
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) RibbonGraphB.unitSquare q :=
    (((uniqueDiffOn_Icc zero_lt_one).prod
      (uniqueDiffOn_Icc zero_lt_one)) q hq).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_mfderiv hu h.mdifferentiableAt, h.mfderiv]
  rfl

/-- The sign of the area of the turning framing and the velocity is `σ`. -/
theorem area_turn (σ s : ℝ) :
    area (turn σ s).1 (EuclideanSpace.single 0 1) = σ * Real.sin (Real.pi * s) := by
  simp [area, turn]

/-- Strictly inside the interval the sine of the angle is positive. -/
theorem sin_pi_mul_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * s) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
    (mul_lt_of_lt_one_right Real.pi_pos hs.2)

end DefectTQFT.FRS.HalfPlane

end
