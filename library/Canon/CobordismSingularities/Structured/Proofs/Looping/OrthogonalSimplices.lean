import Canon.HigherCat.SingularAction

/-!
# The simplicial group of the orthogonal group

## Main definitions

* `CobordismSingularities.Looping.orthSimplices d`: the singular simplices of `O(d)`, the group
  by which suspensions of point data are acted on.
-/

open HigherCat

noncomputable section

namespace CobordismSingularities.Looping

/-- The simplicial group of `O(d)`. -/
abbrev orthSimplices (d : ℕ) : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin d) ℝ)

end CobordismSingularities.Looping
