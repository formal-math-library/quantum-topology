/-
Points with a sign, as pieces of a chain, and the end of an interval with its orientation.
-/
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary

/-!
# Points with a sign

A point with a sign as a piece of a chain of dimension zero, and the sign of an outward vector at
the end of the interval.
-/

noncomputable section

namespace ComplementaryLemmas.ChainBoundary

open Set Manifold

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc uniqueQuadrant

/-- The point `x` with the sign `o`, as a piece of a chain. -/
def signedPoint {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X] (x : X)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) : OrientedCornerMap I X 0 :=
  { point I x with
    orientation := fun _ ↦ o
    orientation_coordChange := fun _ ↦ .of_forall fun _ e _ ↦
      Orientation.map_of_isEmpty (Fin 0) o e }

/-- A manifold of dimension zero has no boundary points. -/
theorem mem_interior_zero {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 0) M]
    (p : M) : p ∈ (modelWithCornersEuclideanQuadrant 0).interior M := by
  by_contra h
  obtain ⟨i, -⟩ := (Bordism.Corners.isBoundaryPoint_iff_exists_eq_zero p).1
    ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p).2 h)
  exact i.elim0

/-- The point `1` of the sphere `S⁰`. -/
def plus : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The empty frame of `S⁰` is positive at the point `1`. -/
theorem sphereOrientationForm_plus (u : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    EuclideanSpace.sphereOrientationForm 0 plus u = 1 := by
  simp [EuclideanSpace.sphereOrientationForm, Module.Basis.det_apply, plus,
    Module.Basis.toMatrix_apply]

/-- An outward vector at the end `1` of the interval is positive. -/
theorem segmentOrientation_one_pos {ν : EuclideanSpace ℝ (Fin 1)}
    (hν : IsOutwardPointing (modelWithCornersEuclideanQuadrant 1) (1 : Icc (0 : ℝ) 1) ν)
    (e w : Fin 0 → EuclideanSpace ℝ (Fin 1)) :
    0 < Module.Ray.someVector (segmentOrientation 1) (Fin.append (Matrix.vecCons ν e) w) := by
  rw [segmentOrientation, if_neg (by simp)]
  exact (neg_lineOrientation_pos_iff _).2
    ((Bordism.Corners.isOutwardPointing_Icc (Or.inr rfl) _).1 hν)

end ComplementaryLemmas.ChainBoundary

end
