/-
The degree of the chain map of a movie over dotted cobordisms.
-/
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.MovieMapDegree

/-!
# The degree of the chain map of a movie over dotted cobordisms

## Main results

* `BarNatan.Movie.toDotted_map_mem_homDeg`
-/

open CategoryTheory

namespace BarNatan

/-- Over dotted cobordisms the chain map of a movie is homogeneous of the difference of the
`n₊ - n₋` of the two ends plus the Euler characteristics of the steps. -/
theorem Movie.toDotted_map_mem_homDeg (R : Type) [CommRing R]
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) :
    let Ψ := (Cob3l.toDotted R 0).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
    Ψ.map (m.map so).hom ∈ CochainComplex.homDeg (Mat_.homDeg (Cob3Dotl.homGrading R 0).homDeg)
      _ _ (m.eulerDegree + X.numPositive - X.numNegative - Y.numPositive + Y.numNegative) := by
  intro Ψ i p p'
  have e : m.eulerDegree + (X.numPositive : ℤ) - X.numNegative - Y.numPositive + Y.numNegative =
      (X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
        m.eulerDegree := by ring
  rw [e]
  exact Cob3l.toDotted_map_mem_homDeg R (m.map_f_mem_homogeneous so i p p')

end BarNatan
