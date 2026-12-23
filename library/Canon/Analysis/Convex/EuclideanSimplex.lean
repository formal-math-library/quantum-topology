import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Simplices in Euclidean space

An `n`-simplex of `ℝ^m` is the convex hull of `n + 1` points in general position. It is a
subset of `ℝ^m`; the points are not part of it.
-/

/-- A subset `K` of Euclidean space `ℝ^m` is an `n`-simplex when there are `n + 1` points
`v 0, …, v n` of `ℝ^m`, with the differences `v 1 - v 0, …, v n - v 0` linearly independent,
such that `K` is their convex hull, the least convex subset of `ℝ^m` containing all of them.
The points `v i` are the vertices of `K`.
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40 -/
def IsEuclideanSimplex {m : ℕ} (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin m),
    LinearIndependent ℝ (fun i : Fin n => v i.succ - v 0) ∧ K = convexHull ℝ (Set.range v)
