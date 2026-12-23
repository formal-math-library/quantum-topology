/-
Cells of units and merges between open boundary types.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Strips

/-!
# Units and merges

At an interval `j` whose two ends carry the same brane the unit is a disc with one marked point at
`j` beside strips, from the boundary type without `j`.  If the interval `m` starts at that brane,
the disc with three marked points joining `j` to `m`, beside strips, goes back.

* `ChainFactorization.dropBoundary`: the boundary type without an interval.
* `ChainFactorization.CellList.unitCell`: the unit.
* `ChainFactorization.CellList.mergeCell`: the merge.
-/

universe u

namespace ChainFactorization

variable {L : Type u} (T : OpenClosedBoundary L) (j : Fin T.numOpen)

/-- The interval in the place of `i` once `j` is removed. -/
def dropSlot {n : ℕ} (j : Fin n) (i : Fin (n - 1)) : Fin n :=
  if i.val < j.val then ⟨i, by omega⟩ else ⟨i + 1, by omega⟩

/-- The place of an interval other than `j` once `j` is removed. -/
def undropSlot {n : ℕ} (j m : Fin n) (h : m ≠ j) : Fin (n - 1) :=
  if hlt : m.val < j.val then ⟨m, by omega⟩
  else ⟨m - 1, by have := Fin.val_ne_of_ne h; omega⟩

theorem dropSlot_undropSlot {n : ℕ} (j m : Fin n) (h : m ≠ j) :
    dropSlot j (undropSlot j m h) = m := by
  have := Fin.val_ne_of_ne h
  unfold dropSlot undropSlot
  apply Fin.ext
  split_ifs <;> simp at * <;> omega

theorem dropSlot_ne {n : ℕ} (j : Fin n) (i : Fin (n - 1)) : dropSlot j i ≠ j := by
  unfold dropSlot
  split_ifs with h <;> simp [Fin.ext_iff] <;> omega

theorem dropSlot_injective {n : ℕ} (j : Fin n) : Function.Injective (dropSlot j) := by
  intro a b h
  simp [dropSlot, Fin.ext_iff] at h
  split_ifs at h <;> simp [Fin.ext_iff] at * <;> omega

theorem undropSlot_dropSlot {n : ℕ} (j : Fin n) (i : Fin (n - 1)) :
    undropSlot j (dropSlot j i) (dropSlot_ne j i) = i :=
  dropSlot_injective j (dropSlot_undropSlot _ _ _)

/-- The open boundary type without the interval `j`. -/
abbrev dropBoundary : OpenClosedBoundary L where
  numClosed := 0
  numOpen := T.numOpen - 1
  src i := T.src (dropSlot j i)
  tgt i := T.tgt (dropSlot j i)

namespace CellList

/-- The strips beside a unit at `j`. -/
def unitStrips : List (Strip (dropBoundary T j) T) :=
  (List.finRange (T.numOpen - 1)).map fun i => (i, dropSlot j i, 2 * i.val + 1, 2 * i.val + 2)

/-- **The unit** at `j`: a disc with one marked point there, strips elsewhere. -/
def unitCell : CellList (dropBoundary T j) T :=
  [.disc [(0, some (T.src j))], .openOut j 0] ++ (unitStrips T j).flatMap stripItems

variable (m : Fin T.numOpen) (h : m ≠ j)

/-- The strips beside a merge of `j` into `m`. -/
def mergeStrips : List (Strip T (dropBoundary T j)) :=
  ((List.finRange (T.numOpen - 1)).filter fun o => decide (o ≠ undropSlot j m h)).map fun o =>
    (dropSlot j o, o, 2 * o.val + 3, 2 * o.val + 4)

/-- **The merge** of `j` into `m`: a disc with the outgoing interval, `j` and `m`, strips
elsewhere. -/
def mergeCell : CellList T (dropBoundary T j) :=
  [.disc [(0, some (T.src j)), (1, some (T.tgt j)), (2, some (T.tgt m))],
      .openOut (undropSlot j m h) 0, .openIn j 1, .openIn m 2] ++
    (mergeStrips T j m h).flatMap stripItems

end CellList

end ChainFactorization
