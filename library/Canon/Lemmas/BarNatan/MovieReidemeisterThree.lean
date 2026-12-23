/-
The homotopy equivalences of degree zero between the brackets of the two sides of the third
Reidemeister move, given by their entries.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.CubeEquivBracket
import Canon.Lemmas.BarNatan.GradedReidemeisterThree
import Canon.Lemmas.BarNatan.MovieLocal

/-!
# The chain maps of the third Reidemeister move, locally

The invariance proof of the formal Khovanov bracket under the third Reidemeister move
(Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 4.3) gives a homotopy
equivalence between the formal complexes of the cubes of the two triangles.  Carried out in the
category of smoothings with degree shifts (`Canon/Lemmas/BarNatan/GradedReidemeisterThree.lean`),
it gives entries between the smoothings of the two sides that are homogeneous of degree the
difference of the heights of the states.  As the two sides have the same numbers of positive and
of negative crossings, these entries are of degree `0` for the degree shifts of Section 6 of
that paper, and the chain maps between the two brackets with these entries are isomorphisms
modulo homotopy (`BarNatan.exists_entries_triangle`).
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- **The third Reidemeister move, by entries between the brackets.**  For the two sides of
the third Reidemeister move, three strands around a triangle before and after one of them is
moved across the crossing of the other two, with any directions, there are entries from the
smoothings of the first to the smoothings of the second, and back, that commute with the
differentials, are of degree `0`, the degree shifts being taken into account, and give chain
maps between the two brackets that are isomorphisms modulo homotopy, for all orders of the
states. -/
theorem exists_entries_triangle {a b c d e f : Bool} (h : Equiv.Perm (Fin 3))
    (L L' : OrientedTangleDiagram [a, b, c, d, e, f]) (hL : L.toTangleDiagram = triangle h)
    (hL' : L'.toTangleDiagram = triangle' h) :
    (∃ m : ∀ (x : L.State) (x' : L'.State),
        Cob3l.of (L.smoothing x) ⟶ Cob3l.of (L'.smoothing x'),
      IsChainMap L L' m ∧
      (∀ x x', m x x' ∈ Cob3l.homogeneous (L.smoothing x) (L'.smoothing x')
        (LocalEquiv.grade L x - LocalEquiv.grade L' x')) ∧
      ∀ (so : LinearOrder L.State) (so' : LinearOrder L'.State),
        IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
          (bracketHom L L' so so' m))) ∧
    ∃ m' : ∀ (x' : L'.State) (x : L.State),
        Cob3l.of (L'.smoothing x') ⟶ Cob3l.of (L.smoothing x),
      IsChainMap L' L m' ∧
      (∀ x' x, m' x' x ∈ Cob3l.homogeneous (L'.smoothing x') (L.smoothing x)
        (LocalEquiv.grade L' x' - LocalEquiv.grade L x)) ∧
      ∀ (so' : LinearOrder L'.State) (so : LinearOrder L.State),
        IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d, e, f].length))).map
          (bracketHom L' L so' so m')) := by
  obtain ⟨D, hD, hD'⟩ := exists_cubeEquivData_triangle h L L' hL hL'
  have hn := OrientedTangleDiagram.numNegative_triangle_eq h L L' hL hL'
  have hp : L.numPositive = L'.numPositive := by
    have h1 := L.numPositive_add_numNegative
    have h2 := L'.numPositive_add_numNegative
    have h3 : L.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL).trans rfl
    have h4 : L'.numCrossings = 3 := (congrArg TangleDiagram.numCrossings hL').trans rfl
    omega
  have hg : ∀ (x : L.State) (x' : L'.State),
      LocalEquiv.grade L x - LocalEquiv.grade L' x' = (cubeHeight x : ℤ) - cubeHeight x' := by
    intro x x'
    unfold LocalEquiv.grade
    rw [hn, hp]
    ring
  have hg' : ∀ (x' : L'.State) (x : L.State),
      LocalEquiv.grade L' x' - LocalEquiv.grade L x = (cubeHeight x' : ℤ) - cubeHeight x := by
    intro x' x
    unfold LocalEquiv.grade
    rw [hn, hp]
    ring
  refine ⟨⟨D.hom, D.hom_comm, fun x x' => ?_, fun so so' =>
    isIso_quotient_map_bracketHom_of_cubeEquivData L L' D so so'⟩,
    ⟨D.inv, D.inv_comm, fun x' x => ?_, fun so' so =>
      isIso_quotient_map_bracketHom_of_cubeEquivData L' L D.symm so' so⟩⟩
  · rw [hg]
    exact hD x x'
  · rw [hg']
    exact hD' x' x

end BarNatan
