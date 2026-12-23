/-
The bracket of a drawn tangle diagram lies over that of the abstract diagram.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.ArcDrawing.DrawnCube
import Canon.Lemmas.BarNatan.EmbeddedLocal.CubeOver
import Canon.Lemmas.BarNatan.Underlying.Quotient

/-!
# The bracket of a drawn tangle diagram

The bracket of a tangle diagram that is drawn in the disc is a formal complex of curves in the disc
and of surfaces in the cylinder.  If one forgets how they lie there, it becomes the bracket of the
abstract diagram.

## Main results

* `RefinedNotions.forget_map_comp_renameLoops`: the cubes.
* `RefinedNotions.nonempty_komMapMat_drawnBracket_iso`: the brackets.
-/

open CategoryTheory Set BarNatan ComplementaryLemmas.PlanarMorphisms

namespace RefinedNotions

variable {s : List Bool} {T : OrientedTangleDiagram s} {p : Fin s.length → ℂ}
  (hp : StrictMono fun i => (p i).arg)

/-- The drawn cube lies over the abstract cube. -/
theorem forget_map_comp_renameLoops {P : ArcPicture (fun _ : T.Crossing => 4) p}
    (hP : P.IsPictureOf T.arcs) (σ σ' : T.State) :
    (EmbeddedCob3l.forget hp rfl).map (EmbeddedCob3l.homMk (P.cobordism T.oddOver σ σ')) ≫
        (renameLoops (P.stateIso hP σ')).hom =
      (renameLoops (P.stateIso hP σ)).hom ≫ Cob3l.homMk (T.cubeCob σ σ') := by
  refine (congrArg (· ≫ (renameLoops (P.stateIso hP σ')).hom)
    (EmbeddedCob3l.forget_map_homMk' hp rfl _)).trans ?_
  refine (Cob3l.homMk_comp _ _).trans ((congrArg Cob3l.homMk ?_).trans (Cob3l.homMk_comp _ _).symm)
  exact ArcPicture.forget_map_cobordism hP σ σ'

/-- **The bracket of a drawn tangle diagram** becomes the bracket of the abstract diagram if one
forgets how the surfaces lie in the cylinder. -/
theorem nonempty_komMapMat_drawnBracket_iso (T : OrientedTangleDiagram s)
    (P : TanglePicture T p) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((komMapMat (EmbeddedCob3l.forget hp rfl)).obj (drawnBracket T P lo so) ≅
      (toKob s.length).obj (khovanovBracket T lo so)) :=
  nonempty_komMapMat_cubeComplex_iso (EmbeddedCob3l.forget hp rfl) T
    (P.isCommCube_cobordism T.oddOver)
    (fun σ => renameLoops (ArcPicture.stateIso P.shows.1 σ))
    (fun σ σ' _ => forget_map_comp_renameLoops hp P.shows.1 σ σ') lo so

end RefinedNotions
