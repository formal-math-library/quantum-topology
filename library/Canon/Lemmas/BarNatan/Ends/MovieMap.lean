/-
The chain map of a movie of tangle diagrams: its degree, and movies of diagrams without ends.
-/
import Canon.BarNatan.TangleMovieMap
import Canon.Lemmas.BarNatan.Ends.WithoutEnds

/-!
# The chain map of a movie of tangle diagrams

## Main results

* `BarNatan.Movie.map_toTangle`: the chain map of a movie of link diagrams is that of the same
  movie, regarded as a movie of tangle diagrams without ends.
* `BarNatan.TangleMovie.map_f_mem_homogeneous`, `BarNatan.TangleMovie.toDotted_map_mem_homDeg`: the
  matrix entries of the chain map and the chain map over dotted cobordisms are homogeneous.
-/

open CategoryTheory

namespace BarNatan

/-- **The chain map of a movie of link diagrams** is that of the movie as a movie of tangle diagrams
without ends. -/
theorem Movie.map_toTangle
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) : m.toTangle.map so = m.map so := by
  rw [TangleMovie.map, Movie.map_eq_bracketMap so]
  congr 1
  exact m.entry_toTangle

namespace TangleMovie

variable {s : List Bool}

/-- The matrix entries of the chain map of a movie of tangle diagrams are homogeneous of the
difference of the `n₊ - n₋` of the two ends plus the degree of the movie. -/
theorem map_f_mem_homogeneous
    (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) (i : ℤ)
    (p : (((toKob s.length).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X i).ι)
    (p' : (((toKob s.length).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X i).ι) :
    ((m.map so).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + m.degree) :=
  bracketMap_f_mem_homogeneous_of_ends (so X) (so Y) m.entry m.isChainMap_entry m.degree
    m.entry_mem_homogeneous i p p'

/-- **The degree of the chain map of a movie of tangle diagrams**, over dotted cobordisms: the
degree of the movie plus the difference of the `n₊ - n₋` of the two ends. -/
theorem toDotted_map_mem_homDeg (R : Type) [CommRing R]
    (so : ∀ Z : OrientedTangleDiagram s, LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram s} (m : TangleMovie X Y) :
    let Ψ := (Cob3l.toDotted R s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)
    Ψ.map (m.map so).hom ∈
      CochainComplex.homDeg (Mat_.homDeg (Cob3Dotl.homGrading R s.length).homDeg) _ _
        (m.degree + X.numPositive - X.numNegative - Y.numPositive + Y.numNegative) := by
  intro Ψ i p p'
  have e : m.degree + (X.numPositive : ℤ) - X.numNegative - Y.numPositive + Y.numNegative =
      (X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
        m.degree := by ring
  rw [e]
  exact Cob3l.toDotted_map_mem_homDeg R (m.map_f_mem_homogeneous so i p p')

end TangleMovie

end BarNatan
