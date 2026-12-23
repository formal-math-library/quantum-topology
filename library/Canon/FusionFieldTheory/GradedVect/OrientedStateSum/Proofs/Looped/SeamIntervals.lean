/-
The intervals of a bordism cut around a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Cut
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ProductFamily

/-!
# The intervals of a seam

A closed manifold cut around a seam is cut by fixed intervals: two around zero in the first two
directions and, in the last, one below `-4`, one of radius one half around zero and one above
`4`.  The middle vertex of such a cut has the middle interval in the last direction.

## Main definitions

* `FusionFieldTheory.seamIntervals`, `FusionFieldTheory.seamSurfaceIntervals`: the intervals of
  the cut and of its middle vertex.
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

/-- The numbers of steps of a bordism cut once in the last direction. -/
abbrev seamSteps : Fin 3 → ℕ := fun i =>
  ((loopIndex 2 ((consFunctor 0).obj (⦋2⦌, zeroIndex 0))) i).len

/-- The intervals of a seam: around zero in the first two directions; below `-4`, of radius one
half around zero and above `4` in the last. -/
def seamIntervals : ∀ i : Fin 3, IntSimplex (seamSteps i) 0 := fun i =>
  match i with
  | 0 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 2 => cutInterval 4 (1 / 2) (by norm_num) (by norm_num)

/-- The intervals of the middle vertex of a seam. -/
def seamSurfaceIntervals : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0 := fun i =>
  match i with
  | 0 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 => IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 2 =>
    { a _ _ := -(1 / 2)
      b _ _ := 1 / 2
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt _ _ := by norm_num
      a_mono _ _ _ _ := le_rfl
      b_mono _ _ _ _ := le_rfl }

end FusionFieldTheory
