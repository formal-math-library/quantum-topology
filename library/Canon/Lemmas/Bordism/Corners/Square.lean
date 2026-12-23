/-
Coordinates and orientation of the segment and the square as manifolds with corners.
-/
import Canon.Lemmas.Bordism.Corners.ColoredSquare
import Canon.Lemmas.Bordism.Corners.Interval
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# The segment and the square in the charts at their corners

Chart formulas for `[0,1]` on the half line, and the standard orientation of the square
`I × I` charted on the quadrant `ℝ²₊`, in which the frame of the two coordinate directions,
first coordinate first, is positive.
-/

noncomputable section

namespace CornerSquareModel

open Set Function Manifold ChartedSpace Topology unitInterval Bordism.Corners ColoredSquareModel
open scoped ContDiff

attribute [local instance] halfSpaceCharted iccCharted isManifold_Icc squareCharted
  squareIsManifold

/-- The model with corners of the quadrant `ℝ^m_+`. -/
abbrev quadModel (m : ℕ) := modelWithCornersEuclideanQuadrant m

/-- The point `t` of `[0,1]` is `0` iff its real value is `0`. -/
theorem unit_eq_zero_iff (t : I) : t = 0 ↔ (t : ℝ) = 0 := Subtype.ext_iff

/-- The point `t` of `[0,1]` is `1` iff its real value is `1`. -/
theorem unit_eq_one_iff (t : I) : t = 1 ↔ (t : ℝ) = 1 := Subtype.ext_iff

/-- The half-space chart of `[0,1]` at `z`, applied to any point `w`: `w` near `0`, `1 - w`
near `1`. -/
theorem chartAt_half_apply (z w : Icc (0 : ℝ) 1) (i : Fin 1) :
    ((chartAt (EuclideanHalfSpace 1) z) w).1 i = if (z : ℝ) < 1 then (w : ℝ) - 0 else 1 - w := by
  rw [Icc_chartedSpaceChartAt]; split_ifs <;> rfl

/-- A point in the source of the half-space chart of `[0,1]` at `z` lies below `1` (left chart)
or above `0` (right chart). -/
theorem mem_chartAt_half_source {z w : Icc (0 : ℝ) 1}
    (hw : w ∈ (chartAt (EuclideanHalfSpace 1) z).source) :
    if (z : ℝ) < 1 then (w : ℝ) < 1 else 0 < (w : ℝ) := by
  rw [Icc_chartedSpaceChartAt] at hw
  split_ifs at hw ⊢ <;> exact hw

/-- The quadrant chart of `[0,1]` at `z`, applied to any point `w`. -/
theorem chartAt_Icc_apply_of (z w : Icc (0 : ℝ) 1) (i : Fin 1) :
    (chartAt (EuclideanQuadrant 1) z w).1 i = if (z : ℝ) < 1 then (w : ℝ) - 0 else 1 - w :=
  chartAt_half_apply z w i

/-- A point in the source of the quadrant chart of `[0,1]` at `z` lies below `1` (left chart)
or above `0` (right chart). -/
theorem mem_chartAt_Icc_source {z w : Icc (0 : ℝ) 1}
    (hw : w ∈ (chartAt (EuclideanQuadrant 1) z).source) :
    if (z : ℝ) < 1 then (w : ℝ) < 1 else 0 < (w : ℝ) :=
  mem_chartAt_half_source hw.1

/-- The frame of the two coordinate directions of the square, first coordinate first, read in
the chart at each point: `(±1, 0)` and `(0, ±1)`, with the sign `-` on the side of a coordinate
where the chart reverses it. -/
def coordFrame (y : I × I) : Fin 2 → TangentSpace (quadModel 2) y :=
  fun j => squareFrame (Equiv.swap 0 1 j) y

/-- The two coordinate directions are linearly independent at every point. -/
theorem linearIndependent_coordFrame (y : I × I) : LinearIndependent ℝ (coordFrame y) :=
  (linearIndependent_squareFrame y).comp _ (Equiv.swap (0 : Fin 2) 1).injective

/-- The plane `ℝ²` has dimension two. -/
theorem finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  finrank_euclideanSpace_fin

/-- The frame of the two coordinate directions, as a basis of each tangent space. -/
def coordBasis (y : I × I) : Module.Basis (Fin 2) ℝ (TangentSpace (quadModel 2) y) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_coordFrame y)
    ((Fintype.card_fin 2).trans finrank_plane.symm)

/-- The vectors of the basis are the two coordinate directions. -/
theorem coordBasis_apply (y : I × I) (j : Fin 2) : coordBasis y j = coordFrame y j := by
  simp [coordBasis]

/-- The standard orientation of the square: the frame of the two coordinate directions, first
coordinate first, is positive at every point. -/
def squareOrientation : Manifold.Orientation (quadModel 2) (I × I) where
  toFun y := ((coordBasis y).reindex (finCongr finrank_plane.symm)).orientation
  locally_const := Manifold.Orientation.eventually_map_frame_orientation finrank_plane coordBasis
    fun j => by
      simp only [coordBasis_apply]
      exact continuous_squareFrame (Equiv.swap 0 1 j)

/-- At the corner `(0, 0)`, whose chart is the identity, the positive frame of the standard
orientation is the standard basis `(1, 0)`, `(0, 1)` of `ℝ²`. -/
theorem coordBasis_zero : coordBasis ((0 : I), (0 : I)) 0 = pt 1 0 ∧
    coordBasis ((0 : I), (0 : I)) 1 = pt 0 1 := by
  refine ⟨?_, ?_⟩ <;> rw [coordBasis_apply] <;>
    simp [coordFrame, squareFrame, side_zero, sg] <;> rfl

end CornerSquareModel
