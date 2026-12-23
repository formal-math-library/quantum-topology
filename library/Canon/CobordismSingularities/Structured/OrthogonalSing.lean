import Canon.HigherCat.SingularGroup
import Canon.Lemmas.HigherCat.SingularGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

/-!
# The simplicial group of the orthogonal group

The group that rotates the framings of a free boundary.

## Main definitions

* `CobordismSingularities.orthogonalSing d`: the simplicial group of `O(d)`, as a simplicial set
  with the group structure of `orthogonalSingGrp d`.
-/

open CategoryTheory MonoidalCategory Simplicial HigherCat HigherBord

namespace CobordismSingularities

/-- The extended singular complex of `O(d)` as a group object of simplicial sets: two simplices of
one dimension are multiplied, and a simplex is inverted, parameter by parameter. -/
noncomputable abbrev orthogonalSingGrp (d : ℕ) : Grp SSet.{0} :=
  { X := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin d) ℝ)
    grp := extSing.grpObj _ }

/-- The simplicial group of `O(d)`: the simplicial set underlying the group object
`orthogonalSingGrp d`, whose operations it carries.

See more: standard textbooks
See more: grady-pavlov-geometric-cobordism-hypothesis p.30
See more: calaque-scheimbauer-infinity-n-cobordisms p.3
Convention: Sing O(d) in the extended-simplex model, as for families of bordisms: an l-simplex is a continuous map to O(d) from the extended l-simplex (coordinates summing to 1), not the standard one; operations are pointwise; restriction to standard simplices is a trivial fibration and homomorphism. -/
noncomputable abbrev orthogonalSing (d : ℕ) : SSet.{0} :=
  (orthogonalSingGrp d).X

end CobordismSingularities
