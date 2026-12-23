import Canon.CobordismLurie.HomotopyBicategory.Proofs.DiagramReading
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreSimplices
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FirstHoCatPoint

/-!
# Spaces of simplices over objects, read in the pinned space of the cells

The objects and classes of arrows of the spaces of simplices over objects go to the simplices of
the pinned space of the cells with the marks of these objects, strictly compatibly with maps of
labelled simplices.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.simplexReal`
* `CobordismLurie.HomotopyBicategory.simplexReal_map`, `markAt_simplexReal`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace CobordismLurie.HomotopyBicategory

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))
  {hrows : ∀ a, IsSegalSpace ((X.cells 1).obj a)}
  {hcols : ∀ b, IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b)}

/-- The simplices over the objects of a labelled simplex, as simplices of the pinned space. -/
noncomputable def simplexReal (s : LabelledSimplex X.Obj)
    (hs : IsSegalSpace (simplexSpace X s.vert).zeroSlice) :
    FirstHoCat (simplexSpace X s.vert) hs ⥤
      HoPoint ((isMarked_pinned hrows hcols).isPinned.segal s.len) :=
  FirstHoCat.toHoPoint (simplexToPinned X s.vert)

/-- The reading is strictly natural in the labelled simplex. -/
theorem simplexReal_map {s t : LabelledSimplex X.Obj} (f : s ⟶ t)
    (hs : IsSegalSpace (simplexSpace X s.vert).zeroSlice)
    (ht : IsSegalSpace (simplexSpace X t.vert).zeroSlice) :
    FirstHoCat.map (simplexMap X f) ⋙ simplexReal (hrows := hrows) (hcols := hcols) X s hs =
      simplexReal (hrows := hrows) (hcols := hcols) X t ht ⋙
        HoPoint.map ((pinned (X.cells 1)).map f.1.op) :=
  FirstHoCat.map_comp_toHoPoint (simplexMap X f) (simplexToPinned X t.vert)
    (simplexToPinned X s.vert) _ (simplexToPinned_map X f)

/-- The marks of the vertices of a simplex read are the objects there. -/
theorem markAt_simplexReal (s : LabelledSimplex X.Obj)
    (hs : IsSegalSpace (simplexSpace X s.vert).zeroSlice) (x : FirstHoCat _ hs)
    (i : Fin (s.len + 1)) :
    markAt (pinnedMark (X.cells 1))
      ((simplexReal (hrows := hrows) (hcols := hcols) X s hs).obj x).point i =
      cellMark X (s.vert i) :=
  markOf_simplexToPinned X s.vert ((simplexSpace X s.vert).objZero x.obj) i

end CobordismLurie.HomotopyBicategory
