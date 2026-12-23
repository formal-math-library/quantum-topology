/-
Entries of a homotopy equivalence between two cubes give an isomorphism between two brackets.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.CubeEntries
import Canon.Lemmas.BarNatan.MovieLocal

/-!
# Cube equivalences between brackets

## Main results

* `BarNatan.isIso_quotient_map_bracketHom_of_cubeEquivData`: the chain map with the entries of
  the first map of a homotopy equivalence of cubes is an isomorphism modulo homotopy.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- **Entries of a homotopy equivalence between two cubes give an isomorphism between the
brackets modulo homotopy.**  For two oriented tangle diagrams with the same ends and the entries
of a homotopy equivalence between the formal complexes of their cubes, the crossings being
ordered by their numbers, the chain map between the two brackets with the entries of the first
chain map is an isomorphism modulo homotopy, for all orders of the states. -/
theorem isIso_quotient_map_bracketHom_of_cubeEquivData {s : List Bool}
    (X Y : OrientedTangleDiagram s)
    (D : CubeEquivData X.cubeEdgeMap inferInstance X.numNegative Y.cubeEdgeMap inferInstance
      Y.numNegative) (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' D.hom)) := by
  have hX := X.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  have hY := Y.toTangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
  obtain ⟨h₁⟩ := D.nonempty_homotopy (hX.map_functor (Cob3l.quotient s.length))
    (hY.map_functor (Cob3l.quotient s.length)) so so'
  obtain ⟨h₂⟩ := D.symm.nonempty_homotopy (hY.map_functor (Cob3l.quotient s.length))
    (hX.map_functor (Cob3l.quotient s.length)) so' so
  exact isIso_quotient_map_bracketHom X Y so so' D.hom D.inv hX hY D.hom_comm D.inv_comm h₁ h₂

end BarNatan
