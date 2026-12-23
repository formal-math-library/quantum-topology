/-
The generating morphisms of the open category.
-/
import Canon.ChainFactorization.OpenCategory
import Canon.Lemmas.ChainFactorization.OpenPresentation.DiscCells

/-!
# The discs in `O^d_Λ`

A sequence of intervals is an object of `O^d_Λ`, and a generating disc beside further intervals a
morphism between two of them.

## Main definitions

* `ChainFactorization.TheoryCalabiYau.openObject`: the object of a sequence of intervals.
* `ChainFactorization.TheoryCalabiYau.discHom`: the morphism of a disc beside intervals.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- A sequence of intervals as an object. -/
def openObject (α : List (L × L)) : Open K d L := ⟨⟨openBoundary α⟩, rfl⟩

/-- The morphism of `O^d_Λ` given by a generating disc beside the intervals `α`: the cell that is
the union of the strips of `α` and of the disc with its marked points in one fixed cyclic order,
the incoming intervals first and the outgoing ones after them.

See more: costello-tcft-calabi-yau p.36
See more: costello-tcft-calabi-yau p.35
See more: costello-tcft-calabi-yau p.42
Convention: the disc is oriented by that order of its marked points and the determinant line by the basis of the cellular model; the source picks both arbitrarily (p.35). -/
def discHom (g : Disc L) (α : List (L × L)) :
    (openObject (α ++ g.source) : Open K d L) ⟶ openObject (α ++ g.target) :=
  ObjectProperty.homMk (chainClass K d (g.cellBeside α))

end ChainFactorization.TheoryCalabiYau

end
