/-
The elementary moves on planar grid diagrams: cyclic permutation, commutation, stabilization and
destabilization.
-/
import Canon.Grid.Diagram
import Canon.Grid.Rect
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Grid moves

Two planar grid diagrams of the same oriented link are connected by a finite sequence of
elementary moves (Cromwell).  This file defines the moves for the diagrams of
`Canon.Grid.Diagram`, in which the column `i`, counted from the left, has its `O` in the row
`G.O i` and its `X` in the row `G.X i`, rows being counted from the bottom.

## Main definitions

* `Grid.Diagram.IsCyclicPermutation G G'`: `G'` is `G` with its rows permuted cyclically and then
  its columns permuted cyclically.
* `Grid.Diagram.IsCommutation G G'`: `G'` is `G` with two adjacent columns, or two adjacent rows,
  exchanged, the decorations of the two not being interleaved.
* `Grid.Diagram.IsStabilization G G'`: `G'` arises from `G` by splitting a row in two and inserting
  a new column, whose two decorations lie in the two new rows.
* `Grid.Diagram.Move G G'`: `G'` arises from `G` by one grid move.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid diagram `G'` arises from `G` by a cyclic permutation: the rows of `G` are permuted
cyclically and then its columns.  For some `a` and `b`, every decoration of `G` moves up by `a`
rows, the top `a` rows going to the bottom, and then left by `b` columns, the leftmost `b`
columns going to the far right: the column `i` of `G'` is the column `i + b` of `G`, with its
decorations `a` rows higher than in `G`, all numbers being taken modulo `n`.

See more: most-combinatorial-link-floer p.12
Convention: finCycle a is the permutation i ↦ i + a of the residues modulo n, so finCycle a * G.O * finCycle b takes the column i to the row G.O (i + b) + a; the shifts a and b may be zero, and G' = G for a = b = 0; a diagram of grid number 0 has no cyclic permutation. -/
def IsCyclicPermutation (G G' : Diagram n) : Prop :=
  ∃ a b : Fin n, G'.O = finCycle a * G.O * finCycle b ∧ G'.X = finCycle a * G.X * finCycle b

instance (G G' : Diagram n) : Decidable (G.IsCyclicPermutation G') := by
  unfold IsCyclicPermutation; infer_instance

/-- The two decorations at the positions `c` and `d` of a circle of `n` squares lie on a single
one of the two arcs into which the decorations at the positions `a` and `b` divide the circle:
both strictly between `a` and `b`, or both strictly between `b` and `a`, walking upwards
cyclically. -/
def OnOneArc (a b c d : Fin n) : Prop :=
  (InOpenArc a b c ∧ InOpenArc a b d) ∨ (InOpenArc b a c ∧ InOpenArc b a d)

instance (a b c d : Fin n) : Decidable (OnOneArc a b c d) := by
  unfold OnOneArc; infer_instance

/-- The grid diagram `G'` arises from `G` by a commutation.  Either two adjacent columns `i` and
`j` of `G`, with `i < j ≤ i + 1`, exchange their decorations, where, on the vertical circle
obtained from a column by identifying its top and its bottom, the `O` and the `X` of column `j`
both lie on one of the two arcs into which the `O` and the `X` of column `i` divide the circle; or
the same happens with two adjacent rows, whose decorations are compared on the horizontal circle
obtained from a row by identifying its two ends.

See more: most-combinatorial-link-floer p.12
Convention: the two columns (rows) are adjacent in the planar diagram, numbered i and j = i + 1; the arcs are open, so the four decorations lie in four different rows (columns): a decoration in the row of a decoration of the other column lies on neither arc and no commutation is allowed. -/
def IsCommutation (G G' : Diagram n) : Prop :=
  (∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ OnOneArc (G.O i) (G.X i) (G.O j) (G.X j) ∧
      G'.O = G.O * Equiv.swap i j ∧ G'.X = G.X * Equiv.swap i j) ∨
    ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧
      OnOneArc (G.O.symm i) (G.X.symm i) (G.O.symm j) (G.X.symm j) ∧
      G'.O = Equiv.swap i j * G.O ∧ G'.X = Equiv.swap i j * G.X

instance (G G' : Diagram n) : Decidable (G.IsCommutation G') := by
  unfold IsCommutation; infer_instance

/-- The row of the enlarged diagram to which a decoration of the row `r` goes when the row `j` is
replaced by the two rows `j` and `j + 1`: the rows below `j` keep their number, the rows above
`j` move up by one, and a decoration of the row `j` itself goes to the row `t`. -/
def splitRow (j : Fin n) (t : Fin n.succ) (r : Fin n) : Fin n.succ :=
  if r = j then t else if r < j then r.castSucc else r.succ

/-- The grid diagram `G'`, of grid number `n + 1`, arises from the grid diagram `G`, of grid
number `n`, by a stabilization.  The row `j` of `G` is replaced by the two adjacent rows `j` and
`j + 1` and a new column is inserted at any position `p`, so that the column `i` of `G` becomes
the column `p.succAbove i` of `G'`.  The `O` of the row `j` stays in its column and goes to the row
`rO`, the `X` of the row `j` stays in its column and goes to the row `rX`, where `rO` and `rX` are
the two new rows in one of the two orders; all other decorations keep their places.  The new
column gets its `O` in the row `rX` and its `X` in the row `rO`.

The source adds two remarks, which hold for this definition.  The stabilizations whose new
column stands next to the `O` or the `X` of the split row suffice: every stabilization arises
from such a one by commutations and cyclic permutations
(`Grid.Diagram.IsStabilization.exists_restricted`).  A stabilization with the roles of rows and
columns exchanged is a sequence of grid moves (`Grid.Diagram.reflTransGen_move_of_column_split`).

See more: most-combinatorial-link-floer p.12
Convention: a row is split and the new column may stand at any of the n + 1 positions; the stabilizations that split a column instead are not counted as moves, the source noting that they reduce to these and commutations. -/
def IsStabilization (G : Diagram n) (G' : Diagram n.succ) : Prop :=
  ∃ (j : Fin n) (p rO rX : Fin n.succ),
    ((rO = j.castSucc ∧ rX = j.succ) ∨ (rO = j.succ ∧ rX = j.castSucc)) ∧
      (∀ i : Fin n, G'.O (p.succAbove i) = splitRow j rO (G.O i)) ∧
      (∀ i : Fin n, G'.X (p.succAbove i) = splitRow j rX (G.X i)) ∧
      G'.O p = rX ∧ G'.X p = rO

instance (G : Diagram n) (G' : Diagram n.succ) : Decidable (G.IsStabilization G') := by
  unfold IsStabilization; infer_instance

/-- The grid diagram `G'` arises from the grid diagram `G` through one grid move: a cyclic
permutation, a commutation, a stabilization (which raises the grid number by one), or a
destabilization, the inverse of a stabilization (which lowers it by one).

See more: most-combinatorial-link-floer p.12 -/
inductive Move : {n m : ℕ} → Diagram n → Diagram m → Prop
  | cyclicPermutation {n : ℕ} {G G' : Diagram n} (h : G.IsCyclicPermutation G') : Move G G'
  | commutation {n : ℕ} {G G' : Diagram n} (h : G.IsCommutation G') : Move G G'
  | stabilization {n : ℕ} {G : Diagram n} {G' : Diagram n.succ} (h : G.IsStabilization G') :
      Move G G'
  | destabilization {n : ℕ} {G : Diagram n} {G' : Diagram n.succ} (h : G.IsStabilization G') :
      Move G' G

end Diagram

end Grid
