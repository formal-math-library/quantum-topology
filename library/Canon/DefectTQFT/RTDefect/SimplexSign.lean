/-
The sign of a simplex of maximal dimension in a triangulated oriented manifold.
-/
import Canon.Triangulation.PositiveOrdering

/-!
# Signs of simplices in oriented manifolds

In a triangulated oriented manifold a listing of the vertices of a simplex of maximal dimension
has the sign `1` when it is a positive ordering and `-1` when it is one for the opposite
orientation.

## Main definitions

* `DefectTQFT.RTDefect.HasSimplexSign T o a ε`: the listing `a` spans a simplex of sign `ε`.
-/

open scoped Manifold

namespace DefectTQFT.RTDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]

/-- The listing `a 0, …, a d` spans a simplex of `T` of sign `ε` for the orientation `o`: it is a
positive ordering for `o` when `ε = 1` and for the opposite orientation when `ε = -1`. -/
def HasSimplexSign (T : TriangulationB X) (o : Manifold.Orientation I X) {d : ℕ}
    (a : Fin (d + 1) → Fin T.numVertices) (ε : ℤˣ) : Prop :=
  T.IsPositiveOrdering (if ε = 1 then o else -o) a

end DefectTQFT.RTDefect
