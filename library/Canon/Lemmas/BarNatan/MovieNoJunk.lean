/-
The chain map of a step of a movie is never the default of `bracketHom`.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.MovieChainMap
import Canon.Lemmas.BarNatan.MovieLocalChainMap
import Canon.Lemmas.BarNatan.MovieRelabel
import Canon.Lemmas.BarNatan.BracketInvariance

/-!
# The entries of a step of a movie commute with the differentials

The chain map `BarNatan.bracketHom` between the brackets of two diagrams is zero by default when
its entries do not commute with the differentials.  For the entries of a step of a movie this
does not happen:

* `BarNatan.MovieStep.isChainMap_entry`: the entries of a step of a movie commute with the
  differentials;
* `BarNatan.MovieStep.isCommCube_and_isChainMap_entry`: the three conditions under which
  `bracketHom` is the chain map with the entries of the step;
* `BarNatan.MovieStep.bracketHom_entry`: the chain map `bracketHom` for a step of a movie;
* `BarNatan.LocalEquiv.isIso_bracketHom`: the chain map `bracketHom` with the entries of a
  homotopy equivalence of degree `0` is an isomorphism modulo homotopy.
-/

open CategoryTheory

namespace BarNatan

/-- The entries of the chain map of a step of a movie commute with the differentials of the
brackets of the diagram before the step and of the diagram after it. -/
theorem MovieStep.isChainMap_entry : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y),
    IsChainMap X Y σ.entry
  | _, _, .act D σ T J ν hJ J' ν' hJ' => by
    have h := isChainMap_wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1
      D.oriented σ.entry T ν ν' σ.isChainMap_entry
    have h' : (MovieStep.act D σ T J ν hJ J' ν' hJ').entry =
        wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 σ.entry T ν ν' :=
      funext fun a => funext fun a' => D.actEntry_eq σ.entry T J ν hJ J' ν' hJ' a a'
    rw [h']
    exact h
  | _, _, .relabel e r π h => isChainMap_relabelEntry e r π h.1 h.2.1

/-- The three conditions under which `bracketHom` is not its default hold for a step of a
movie: the cubes of the two diagrams commute and the entries of the step commute with the
differentials. -/
theorem MovieStep.isCommCube_and_isChainMap_entry {X Y : OrientedTangleDiagram []}
    (σ : MovieStep X Y) :
    IsCommCube X.cubeFreeMap ∧ IsCommCube Y.cubeFreeMap ∧ IsChainMap X Y σ.entry :=
  ⟨TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _,
    TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _, σ.isChainMap_entry⟩

/-- **The chain map of a step of a movie is not the default of `bracketHom`**: it is the chain
map of the two cube complexes with the entries of the step, between the identifications of the
brackets with the cube complexes. -/
theorem MovieStep.bracketHom_entry {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    bracketHom X Y so so' σ.entry =
      eqToHom (toKob_obj_khovanovBracket_of_isCommCube X
          σ.isCommCube_and_isChainMap_entry.1 inferInstance so) ≫
        ObjectProperty.homMk
          (eqToHom (bracket_obj_of_isCommCube X
              (σ.isCommCube_and_isChainMap_entry.1.map_functor (Cob3l.quotient 0))
              inferInstance so) ≫
            cubeComplexHom (σ.isCommCube_and_isChainMap_entry.1.map_functor (Cob3l.quotient 0))
              (σ.isCommCube_and_isChainMap_entry.2.1.map_functor (Cob3l.quotient 0))
              inferInstance so X.numNegative inferInstance so' Y.numNegative σ.entry
              σ.isChainMap_entry ≫
            eqToHom (bracket_obj_of_isCommCube Y
              (σ.isCommCube_and_isChainMap_entry.2.1.map_functor (Cob3l.quotient 0))
              inferInstance so').symm) ≫
        eqToHom (toKob_obj_khovanovBracket_of_isCommCube Y
          σ.isCommCube_and_isChainMap_entry.2.1 inferInstance so').symm :=
  bracketHom_of_isChainMap X Y so so' σ.entry σ.isCommCube_and_isChainMap_entry

/-- The chain map `bracketHom` with the entries of a homotopy equivalence of degree `0` between
the brackets of two diagrams is an isomorphism modulo homotopy: it is the chain map of the
field `isEquiv`. -/
theorem LocalEquiv.isIso_bracketHom {s : List Bool} {L L' : OrientedTangleDiagram s}
    (φ : LocalEquiv L L') (so : LinearOrder L.State) (so' : LinearOrder L'.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L L' so so' φ.entry)) :=
  (isIso_quotient_map_bracketMap_iff so so' φ.comm).1 (φ.isEquiv so so')

end BarNatan
