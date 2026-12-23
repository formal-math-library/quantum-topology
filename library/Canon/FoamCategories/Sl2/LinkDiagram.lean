/-
Link diagrams drawn by ladders with crossings.
-/
import Canon.FoamCategories.Sl2.LadderWeb
import Canon.Diagram.Sliced
import Canon.Bicategory.Presented.Diagram
import Mathlib.Logic.Equiv.Basic

/-!
# Link diagrams of ladders with crossings

A composite of divided powers `E_i^(r)`, `F_i^(r)` and Rickard complexes `T_i^{±1}` is drawn on
`m` uprights: a rung for a divided power and, for `T_i^{±1}`, a crossing where the uprights `i`
and `i + 1` are both labelled `1`. When the edges labelled `0` and `2` are erased, what remains
between two sequences without the label `1` is a link diagram.

* `FoamCat.Sl2.Letter m`, `FoamCat.Sl2.Letter.act`: the factors and their action on the labels.
* `FoamCat.Sl2.linkRows`, `FoamCat.Sl2.linkDiagram`: the picture that remains, row by row, and
  the link diagram that it draws.
* `FoamCat.Sl2.linkPicture`: this diagram as a picture in the plane.
-/

open Diagram PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A factor of a composite: a divided power `E_i^(r)` or `F_i^(r)` with `r ∈ {1, 2}`, given by
its rung, or a Rickard complex `T_i` (`e = 1`) or `T_i⁻¹` (`e = -1`), as `crossing (e, i)`.

See more: lqr-khovanov-homology-skew p.160
Convention: divided powers with `r = 0` are identities and those with `r ≥ 3` send every sequence to zero, so neither is a letter. -/
inductive Letter (m : ℕ) : Type
  | rung (l : Rung m)
  | crossing (a : Step m)
  deriving DecidableEq

/-- The sequence of labels above a factor: a rung moves its units, a Rickard complex exchanges
the labels of its two uprights; `none` is the zero object.

See more: lqr-khovanov-homology-skew p.160
Convention: only the effect on the sequence of labels; the complex of the factor is `FoamCat.Sl2.Letter.complex`. -/
def Letter.act : Letter m → Option (Labels m) → Option (Labels m)
  | .rung l, x => l.act x
  | .crossing a, x => x.map fun ℓ => ℓ ∘ Equiv.swap a.left a.right

/-- The two uprights at which a factor acts, as a step. -/
def Letter.step : Letter m → Step m
  | .rung l => l.step
  | .crossing a => a

/-- The pieces that remain at the two uprights of a factor: a crossing of two uprights labelled
`1`, and otherwise what joins the segments labelled `1` below to those above, a maximum, a
minimum, a vertical strand or nothing.  `T_i` gives the crossing whose strand from the bottom
left to the top right passes over. -/
def Letter.piece (L : Letter m) (ℓ ℓ' : Labels m) : List Elementary :=
  match L, [ℓ L.step.left, ℓ L.step.right].count 1, [ℓ' L.step.left, ℓ' L.step.right].count 1 with
  | .crossing a, 2, _ => if (a.1 : ℤˣ) = 1 then [.crossPos] else [.crossNeg]
  | _, 2, 0 => [.max]
  | _, 0, 2 => [.min]
  | _, 1, 1 => [.id]
  | _, _, _ => []

/-- The row that a factor draws from `ℓ` to `ℓ'`: its piece between vertical strands on the other
uprights labelled `1`. -/
def Letter.row (L : Letter m) (ℓ ℓ' : Labels m) : List Elementary :=
  List.replicate (((List.ofFn ℓ).take L.step.left).count 1) .id ++ L.piece ℓ ℓ' ++
    List.replicate (((List.ofFn ℓ).drop ((L.step.right : ℕ) + 1)).count 1) .id

/-- The rows of what remains of a composite over `x` when the edges labelled `0` and `2` are
erased, from the top down; the last letter of the word acts first, at the bottom. -/
def linkRows (x : Option (Labels m)) : List (Letter m) → List (List Elementary)
  | [] => []
  | L :: w =>
    match wordAct Letter.act w x, wordAct Letter.act (L :: w) x with
    | some ℓ, some ℓ' => L.row ℓ ℓ' :: linkRows x w
    | _, _ => linkRows x w

/-- A sequence of labels without a `1`, the ends of closed pictures. -/
def IsClosedLabels (ℓ : Labels m) : Prop := ∀ j, ℓ j ≠ 1

/-- The link diagram `L_D` of a composite `D` from `ℓ` to itself, for `ℓ` without a label `1`:
the factors `T_i^{±1}` at two uprights labelled `1` are crossings and the edges labelled `0` and
`2` are erased.

See more: lqr-khovanov-homology-skew p.160
Convention: a link diagram is a code `Diagram.PD`, read off the rows by `Diagram.Sliced.toPD`; the crossing of `T_i` is `crossPos`, whose 0-smoothing is vertical, and that of `T_i⁻¹` is `crossNeg`; composites through the zero object are not used. -/
def linkDiagram (ℓ : Labels m) (w : List (Letter m)) : PD :=
  Sliced.toPD (linkRows (some ℓ) w)

/-- The picture of the link diagram `L_D` in the plane, cut into rows from the top down: the rows
of the composite in which more remains than vertical strands.

See more: lqr-khovanov-homology-skew p.160
Convention: for composites that do not reach the zero object; in any other one, the factors from there on draw nothing, a default without meaning. A word of rows as in `Diagram.IsSliced`: known up to planar isotopy, not only by its code; each row has one crossing, maximum or minimum beside vertical strands, and a strand that moves to another upright is drawn straight. -/
def linkPicture (ℓ : Labels m) (w : List (Letter m)) : List (List Elementary) :=
  (linkRows (some ℓ) w).filter fun r => r.any (· ≠ .id)

end FoamCat.Sl2
