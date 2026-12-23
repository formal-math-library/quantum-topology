/-
The transposition word of a Stendhal diagram, after Webster, Knot invariants and higher
representation theory, §4.
-/
import Canon.KLR.TensorProductAlgebra
import Mathlib.Algebra.Group.End

/-!
# The transposition word of a Stendhal diagram

In a Stendhal diagram whose crossings are at different heights, each crossing of two black
strands exchanges two neighbouring black strands. Reading these crossings from the bottom of the
diagram upwards gives a word in the simple transpositions of the black strands.

A Stendhal diagram is given here, as for `KLR.StendhalAlgebra.diagramDegree`, by the list of its
pieces from top to bottom, each a generating diagram of `KLR.StendhalAlgebra` with a single dot
or a single crossing; the crossings of such a diagram are at different heights.

## Main definitions

* `KLR.StendhalAlgebra.genCrossing g`: the pair of black strands that cross in the generating
  diagram `g`, if there is one.
* `KLR.StendhalAlgebra.transpositionWord D`: the transposition word of the diagram `D`.
-/

universe u

namespace KLR

namespace StendhalAlgebra

open KLRAlgebra (lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The crossing of two black strands in a generating diagram, if it has one: `some a` for the
crossing of the neighbouring black strands `a` and `a + 1`, and `none` for a diagram with
straight strands, with a dot, or with a crossing of a black and a red strand. -/
def genCrossing : Gen lam ν → Option (Fin (Multiset.card ν - 1)) :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none)
    (Sum.elim (fun x => some x.1.1) (fun _ => none)))

/-- The **transposition word** `s_d` of a Stendhal diagram `d` with `n` black strands whose
crossings are at different heights: the list of the simple transpositions of `{0, …, n - 1}`
given by the crossings of two black strands of `d`, from the lowest crossing upwards. A
crossing of the black strands that are, at its height, the `a`-th and the `(a + 1)`-st black
strand from the left gives the transposition of `a` and `a + 1`. A crossing of a black strand
with a red strand gives no entry.

See more: webster-knot-invariants-higher-rep p.33
See more: webster-knot-invariants-higher-rep p.33
Convention: a Stendhal diagram is given by the list of its dots and crossings from top to bottom, each a generating diagram of `KLR.StendhalAlgebra`, as for `KLR.StendhalAlgebra.diagramDegree`, so the word reads the list from its end; black strands are counted from 0, and the permutations are those of `Fin n` for the number `n` of black strands; a list whose entries do not fit on top of each other gets the word of its crossings all the same. -/
def transpositionWord (D : List (Gen lam ν)) : List (Equiv.Perm (Fin (Multiset.card ν))) :=
  (D.reverse.filterMap genCrossing).map fun a => Equiv.swap (lo a) (hi a)

end StendhalAlgebra

end KLR
