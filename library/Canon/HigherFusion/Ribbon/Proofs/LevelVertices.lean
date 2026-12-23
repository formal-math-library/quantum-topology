import Canon.HigherFusion.Ribbon.Proofs.ArrowPaths
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelIndex
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelReading

/-!
# The objects selected by a vertex of a multi-index

A vertex of the level at a multi-index selects, at every position of the last entry, an object of
the level in the first two directions, and so an object of the truncation at every pair of
intervals of the first two entries.

## Main definitions

* `HigherFusion.levelVertex Y k t y`: the object of the level at a position.
* `HigherFusion.squareAt Y k t y r s`: the object of the truncation at a unit square.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- The object of the level at a position of a vertex. -/
def levelVertex (Y : NUpleSimplicialSpace.{0} (2 + 1)) (k : Fin 3 → SimplexCategory)
    (t : Fin ((k 2).len + 1)) (y : (Y.obj (op k)) _⦋0⦌) :
    hoCat ((firstDirection Y (k 1)).obj (op (k 0))) :=
  hoCat.mk (Ribbon.objAt (Y := (firstDirection Y (k 1)).obj (op (k 0)))
    ((Y.map (levelOperator k (SimplexCategory.const ⦋0⦌ (k 2) t)).op).app (op ⦋0⦌) y))

/-- The object of the truncation at a unit square of a vertex at a position. -/
def squareAt (Y : NUpleSimplicialSpace.{0} (2 + 1)) (k : Fin 3 → SimplexCategory)
    (t : Fin ((k 2).len + 1)) (y : (Y.obj (op k)) _⦋0⦌) (r : Fin (k 0).len) (s : Fin (k 1).len) :
    BraidedTruncation Y :=
  (levelCellFunctor Y (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)).obj (levelVertex Y k t y)

end HigherFusion

end
