/-
The degree of the chain map of a movie.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.BracketMapDegree
import Canon.Lemmas.BarNatan.HomologyPartDegree
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.MovieRelabelDegree

/-!
# The degree of the chain map of a movie

A birth and a death have Euler characteristic `1`, a saddle has `-1`, and a Reidemeister move
and a relabelling have `0`.  The chain map of a movie is homogeneous: its degree, between the
brackets with their shifts, is the sum of these numbers over the steps.

## Main results

* `BarNatan.Movie.map_f_mem_homogeneous`: the entries of the chain map of a movie.
* `BarNatan.Movie.khovanovHomologyPart_map_le`: on Khovanov homology the second degree is
  shifted by the same number.
-/

open CategoryTheory

namespace BarNatan

/-- The Euler characteristic of an elementary string interaction. -/
def LocalStep.eulerDegree : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s},
    LocalStep L L' → ℤ
  | _, _, _, .birth _ => 1
  | _, _, _, .death _ => 1
  | _, _, _, .saddle _ => -1
  | _, _, _, _ => 0

/-- The Euler characteristic of a step of a movie: that of its interaction, `0` for a
relabelling. -/
def MovieStep.eulerDegree : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → ℤ
  | _, _, .act _ σ _ _ _ _ _ _ _ => σ.eulerDegree
  | _, _, .relabel _ _ _ _ => 0

/-- The sum of the Euler characteristics of the steps of a movie. -/
def Movie.eulerDegree {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y → ℤ
  | _, @Quiver.Path.nil _ movieQuiver _ => 0
  | _, @Quiver.Path.cons _ movieQuiver _ _ _ m σ => Movie.eulerDegree m + σ.eulerDegree

/-- The entries of an elementary string interaction are homogeneous of the difference of the
degree shifts plus the Euler characteristic of the interaction. -/
theorem LocalStep.entry_mem_homogeneous : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (a : L.State) (a' : L'.State),
    σ.entry a a' ∈ Cob3l.homogeneous (L.smoothing a) (L'.smoothing a')
      (LocalEquiv.grade L a - LocalEquiv.grade L' a' + σ.eulerDegree)
  | _, _, _, .r1 b c, a, a' => by
    obtain ⟨E, hE⟩ := exists_localEquiv_r1 b c
    have h := E.degree a a'
    rw [hE] at h
    exact (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸ h
  | _, _, _, .r1Inv b c, a, a' => by
    obtain ⟨E, hE⟩ := exists_localEquiv_r1Inv b c
    have h := E.degree a a'
    rw [hE] at h
    exact (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸ h
  | _, _, _, .r2 b c, a, a' => by
    obtain ⟨E, hE⟩ := exists_localEquiv_r2 b c
    have h := E.degree a a'
    rw [hE] at h
    exact (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸ h
  | _, _, _, .r2Inv b c, a, a' => by
    obtain ⟨E, hE⟩ := exists_localEquiv_r2Inv b c
    have h := E.degree a a'
    rw [hE] at h
    exact (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸ h
  | _, _, _, .r3 p b c e, a, a' => by
    obtain ⟨E, hE⟩ := exists_localEquiv_r3 p b c e
    have h := E.degree a a'
    rw [hE] at h
    exact (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸ h
  | _, _, _, .r3Inv p b c e, a, a' => by
    obtain ⟨E, hE⟩ := exists_localEquiv_r3Inv p b c e
    have h := E.degree a a'
    rw [hE] at h
    exact (add_zero (LocalEquiv.grade _ a - LocalEquiv.grade _ a')).symm ▸ h
  | _, _, _, .birth b, a, a' => Cob3l.homMk_mem_homogeneous_of_eq _ (by
      revert a a'; revert b; decide)
  | _, _, _, .death b, a, a' => Cob3l.homMk_mem_homogeneous_of_eq _ (by
      revert a a'; revert b; decide)
  | _, _, _, .saddle c, a, a' => Cob3l.homMk_mem_homogeneous_of_eq _ (by
      revert a a'; revert c; decide)

/-- The entries of a step are homogeneous of the difference of the degree shifts plus the Euler
characteristic of the step. -/
theorem MovieStep.entry_mem_homogeneous : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (a : X.State) (a' : Y.State),
    σ.entry a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + σ.eulerDegree)
  | _, _, .act D σ T J ν hJ J' ν' hJ', a, a' =>
    D.actEntry_mem_homogeneous σ.entry T J ν hJ J' ν' hJ' _ σ.entry_mem_homogeneous a a'
  | X, Y, .relabel e r π h, a, a' => by
    exact (add_zero (LocalEquiv.grade X a - LocalEquiv.grade Y a')).symm ▸
      relabelEntry_mem_homogeneous e r π h a a'

/-- The matrix entries of the chain map of a movie are homogeneous of the difference of the
`n₊ - n₋` of the two ends plus the Euler characteristics of the steps. -/
theorem Movie.map_f_mem_homogeneous
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X : OrientedTangleDiagram []} : ∀ {Y : OrientedTangleDiagram []} (m : Movie X Y) (i : ℤ)
    (p : (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))).obj.X i).ι)
    (p' : (((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj.X i).ι),
    ((m.map so).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
        m.eulerDegree)
  | _, @Quiver.Path.nil _ movieQuiver _, i, p, p' => by
    have h := Kom.id_f_mem_homogeneous
      ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))) i p p'
    simpa [Movie.eulerDegree] using! h
  | Y, @Quiver.Path.cons _ movieQuiver _ W _ m σ, i, p, p' => by
    have h := Kom.comp_f_mem_homogeneous (Movie.map so m) (σ.map (so W) (so Y)) _ _
      (Movie.map_f_mem_homogeneous so m)
      (bracketMap_f_mem_homogeneous (so W) (so Y) σ.entry σ.isChainMap_entry σ.eulerDegree
        σ.entry_mem_homogeneous) i p p'
    have e : (X.numPositive : ℤ) - X.numNegative - ((W.numPositive : ℤ) - W.numNegative) +
        Movie.eulerDegree m +
        ((W.numPositive : ℤ) - W.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
          σ.eulerDegree) =
        (X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
          (Movie.eulerDegree m + σ.eulerDegree) := by ring
    rw [e] at h
    exact h

/-- On Khovanov homology the map of a movie takes `H^{i,j}` of the first diagram into
`H^{i,j+d}` of the last one, `d` being the sum of the Euler characteristics of the steps. -/
theorem Movie.khovanovHomologyPart_map_le
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    {X Y : OrientedTangleDiagram []} (m : Movie X Y) (i j : ℤ) :
    (khovanovHomologyPart X Fin.instLinearOrder (so X) i j).map
        ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).map
          ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))).hom ≤
      khovanovHomologyPart Y Fin.instLinearOrder (so Y) i (j + m.eulerDegree) := by
  have h := homologyPart_map_le_of_homogeneous (m.map so) _ (m.map_f_mem_homogeneous so) i
    (j - (i + (X.numPositive : ℤ) - X.numNegative))
  have e : j - (i + (X.numPositive : ℤ) - X.numNegative) +
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) +
        m.eulerDegree) = j + m.eulerDegree - (i + (Y.numPositive : ℤ) - Y.numNegative) := by ring
  rw [e] at h
  exact h

end BarNatan
