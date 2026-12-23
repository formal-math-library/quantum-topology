/-
Stated tangles all of whose states are plus.
-/
import Canon.Skein.BoundaryTangle

/-!
# Plus-stated tangles

## Main definitions

* `Export.IsPlusStated T`: every end of the stated tangle `T` carries the state `+`.
-/

open scoped Manifold ContDiff

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- A stated `∂S`-tangle `T` of the surface `S` is **plus stated** if its states are all `+`: no
end of `T` has the state `-`.  A tangle without ends is plus stated.  These are the tangles that
span Lê's submodule of the stated skein module with all states `+`.

See more: le-triangular p.28
Convention: a stated ∂S-tangle is a `Skein.StatedSurfaceTangle`, its states + and - being the units 1 and -1 of ℤ; only this condition on the tangles is defined, not the submodule that they span. -/
def IsPlusStated (T : Skein.StatedSurfaceTangle I S) : Prop :=
  T.1.2 (-1) = ∅

end Export
