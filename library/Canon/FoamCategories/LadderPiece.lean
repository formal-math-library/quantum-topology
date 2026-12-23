/-
Cups and caps of coloured link diagrams as words of divided powers, after Queffelec and Rose.
-/
import Canon.FoamCategories.LinkDiagram
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Int.Units

/-!
# Cups and caps in ladder form

At a stage `s` every word of a coloured link diagram is a sequence of `2 * s` labels
(`FoamCat.stageObject`): the labels of the strands, then labels `n`, then labels `0`.  A cup
takes a pair `n`, `0` to the place where it opens and splits it by one rung; a cap merges its two
legs by one rung and takes the pair back.  A label `n` or `0` changes places with its neighbour
by one rung, the only term of the Rickard complex at such a pair of labels.

Letters are recorded as for divided powers in `Canon.KacMoody.DividedPower`: the sign (`1` for
`E`, `-1` for `F`), the node, counted from `0`, and the exponent; the last letter acts first.

## Main definitions

* `FoamCat.cupWord`, `FoamCat.capWord`: the words of a cup and of a cap.
-/

namespace FoamCat

variable {n : ℕ}

/-- The rung by which the label `v` at the upright `i` changes places with the label `c` at the
upright `i + 1`: `E` or `F` by the difference of the two labels. -/
def transposeLetter (i v c : ℕ) : ℤˣ × ℕ × ℕ :=
  if c ≤ v then (-1, i, v - c) else (1, i, c - v)

/-- The word that takes the label `v` from the upright `i + cs.length` leftwards past the labels
`cs`, which stand from the upright `i` on. -/
def leftwardWord (v i : ℕ) (cs : List ℕ) : List (ℤˣ × ℕ × ℕ) :=
  cs.mapIdx fun t c => transposeLetter (i + t) c v

/-- The word that takes the label `v` from the upright `i` rightwards past the labels `cs`, which
stand from the upright `i + 1` on. -/
def rightwardWord (v i : ℕ) (cs : List ℕ) : List (ℤˣ × ℕ × ℕ) :=
  (cs.mapIdx fun t c => transposeLetter (i + t) v c).reverse

/-- The word of divided powers of a cup that opens the strands `x`, `x.reverse` between the
strands `p` and `q`, at the stage `s`.  It acts on the object of `p ++ q` and ends at the object
of `p ++ [x, x.reverse] ++ q`: the first label `n` is brought to the place `p.length`, the first
label `0` to the place after it, and the pair `n, 0` is split by `F ^ (n - a)`, `a` the label
of `x`.

A splitter of the label `n` is a rung into an upright of label `0`, and the equivalences between
sequences are the unshifted single divided powers; for a cup that does not fit the stage the
value is not used. -/
def cupWord (s : ℕ) (p : List (Strand n)) (x : Strand n) (q : List (Strand n)) :
    List (ℤˣ × ℕ × ℕ) :=
  (-1, p.length, n - x.label) ::
    (leftwardWord 0 (p.length + 1)
        (q.map Strand.label ++ List.replicate (s - (p.length + q.length) / 2 - 1) n) ++
      leftwardWord n p.length (q.map Strand.label))

/-- The word of divided powers of a cap that closes the strands `x.reverse`, `x` between the
strands `p` and `q`, at the stage `s`.  It acts on the object of `p ++ [x.reverse, x] ++ q` and
ends at the object of `p ++ q`: the two legs are merged by `E ^ a`, `a` the label of `x`, into
the pair `n, 0`, which then returns to the labels `n` and `0` at the end.

A merger into the label `n` is a rung that leaves an upright of label `0`, and the equivalences
between sequences are the unshifted single divided powers; for a cap that does not fit the stage
the value is not used. -/
def capWord (s : ℕ) (p : List (Strand n)) (x : Strand n) (q : List (Strand n)) :
    List (ℤˣ × ℕ × ℕ) :=
  rightwardWord n p.length (q.map Strand.label) ++
    rightwardWord 0 (p.length + 1)
      (q.map Strand.label ++ List.replicate (s - (p.length + q.length) / 2 - 1) n) ++
    [(1, p.length, x.label)]

end FoamCat
