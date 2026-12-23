/-
Slice knots are algebraically slice.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Model.SliceConcordance
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.Unknot

/-!
# Slice knots are algebraically slice

Every slice knot has a metabolic Seifert form, and so has every knot that is concordant to a slice
knot.

## Main results

* `Checks.AlgebraicallySlice.isAlgebraicallySlice_of_isSlice`: slice knots are algebraically slice.
* `Checks.AlgebraicallySlice.isAlgebraicallySlice_of_concordant`: so are their concordance classes.
-/

open Knot Metric
open scoped Manifold

namespace Checks.AlgebraicallySlice

variable {K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Slice knots are solvable at every level. -/
theorem isSolvable_of_isSlice (h : IsSlice K) (n : ℕ) : IsSolvable n K :=
  (isSolvable_unknot_toSphere n).of_concordant
    (FarTopology.Rank.concordant_unknot_of_isSlice h).symm

/-- **Slice knots are algebraically slice.** -/
theorem isAlgebraicallySlice_of_isSlice (h : IsSlice K) : IsAlgebraicallySlice K :=
  (isSolvable_of_isSlice h 1).isAlgebraicallySlice (n := 0)

/-- A knot that is concordant to a slice knot is algebraically slice. -/
theorem isAlgebraicallySlice_of_concordant (h : IsSlice K) (hJ : Concordant K J) :
    IsAlgebraicallySlice J :=
  ((isSolvable_of_isSlice h 1).of_concordant hJ).isAlgebraicallySlice (n := 0)

end Checks.AlgebraicallySlice
