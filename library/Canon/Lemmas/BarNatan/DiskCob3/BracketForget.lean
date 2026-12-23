/-
The Khovanov bracket of a drawn tangle diagram when the embedding of the cobordisms is forgotten.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.DiskCob3.PlacedForget
import Canon.Lemmas.CategoryTheory.FreeFunctor

/-!
# Forgetting the embedding of the cobordisms in a Khovanov bracket

The Khovanov bracket of a drawn tangle diagram is a formal complex of smoothings in the disc and of
cobordisms embedded in the cylinder.  When one only remembers the types of the smoothings and of the
cobordisms, this complex becomes the Khovanov bracket of the tangle diagram, over the category of
cobordisms that are given by their components and the genera of these.

## Main result

* `BarNatan.nonempty_forget_diskBracket_iso`: the comparison of the two brackets.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- **The Khovanov bracket with embedded cobordisms** becomes the Khovanov bracket of the tangle
diagram when the embedding is forgotten. -/
theorem nonempty_forget_diskBracket_iso {s : List Bool} (T : OrientedTangleDiagram s)
    (P : T.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty (((Free.mapFunctor ℤ (DiskCob3.forget s.length)).mapMat_.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (diskBracket T P lo so).obj ≅ (khovanovBracket T lo so).obj) := by
  obtain ⟨θ, hθ⟩ := P.exists_forget_iso
  let F := Free.embedding ℤ (Cob3 s.length)
  have h (t t' : T.State) : (Free.mapFunctor ℤ (DiskCob3.forget s.length)).map
      ((Free.embedding ℤ _).map (P.cubeCob t t')) ≫ F.map (θ t').hom =
        F.map (θ t).hom ≫ T.cubeFreeMap t t' :=
    (congrArg (· ≫ F.map (θ t').hom) (Free.mapFunctor_map_embedding _ _ _)).trans
      ((F.map_comp _ _).symm.trans ((congrArg F.map (hθ t t')).trans (F.map_comp _ _)))
  exact ⟨eqToIso (mapHomologicalComplex_cubeComplex (Free.mapFunctor ℤ (DiskCob3.forget s.length)) _
    P.isCommCube_map_cubeCob lo so T.numNegative) ≪≫ cubeComplexMapIso _ T.cubeFreeMap_comm
      (fun t => F.mapIso (θ t)) (fun t t' _ => h t t') lo so T.numNegative⟩

end BarNatan
