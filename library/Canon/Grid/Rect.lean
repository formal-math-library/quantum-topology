/-
Rectangles on the toroidal grid of size `n`, following Manolescu, Ozsváth, Szabó and Thurston,
*On combinatorial link Floer homology*.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Rectangles on a toroidal grid

The torus is cut by `n` vertical circles and `n` horizontal circles, both numbered by `Fin n`
(from the left, and from the bottom, in a fixed fundamental square). A *grid state* is a
permutation `x : Equiv.Perm (Fin n)`: its points are the intersections `(i, x i)` of the vertical
circle `i` with the horizontal circle `x i`. A *cell* `(i, j)` is the unit square whose lower left
vertex is the point `(i, j)`.

## Main definitions

* `Grid.InArc`, `Grid.InOpenArc`: cyclic intervals of `Fin n`.
* `Grid.RectB`: a rectangle on the torus; `Grid.RectB.chain` is its 2-chain.
* `Grid.EmptyRectB`: an empty rectangle joining two grid states.
-/

namespace Grid

variable {n : ℕ}

/-- `InArc a b i`: the index `i` lies on the half-open cyclic interval from `a` to `b`, that is,
it is met when walking upwards from `a` (included), passing from `n - 1` to `0` if needed, and
stopping just before `b`. The interval from `a` to `a` is empty. -/
def InArc (a b i : Fin n) : Prop :=
  (a ≤ i ∧ i < b) ∨ (b < a ∧ (a ≤ i ∨ i < b))

instance (a b i : Fin n) : Decidable (InArc a b i) := by
  unfold InArc; infer_instance

/-- `InOpenArc a b i`: the index `i` lies strictly between `a` and `b` when walking upwards
cyclically from `a` to `b`. -/
def InOpenArc (a b i : Fin n) : Prop :=
  (a < i ∧ i < b) ∨ (b < a ∧ (a < i ∨ i < b))

instance (a b i : Fin n) : Decidable (InOpenArc a b i) := by
  unfold InOpenArc; infer_instance

/-- A rectangle on the toroidal grid of size `n` whose four sides lie on grid circles: it is
bounded on the left and on the right by the vertical circles `left` and `right`, below and above
by the horizontal circles `bottom` and `top`, and it is the region swept when going rightwards
from `left` to `right` and upwards from `bottom` to `top`, cyclically. Being embedded, its two
vertical sides lie on different circles, and so do its two horizontal sides.

See more: most-combinatorial-link-floer p.3
Convention: a rectangle is recorded by its four bounding circles, numbered from the left and the bottom: it is the region swept rightwards from `left` to `right` and upwards from `bottom` to `top`, cyclically, possibly across the edges of the fundamental square; embedded means `left ≠ right`, `bottom ≠ top`. -/
structure RectB (n : ℕ) where
  /-- The vertical circle carrying the left side. -/
  left : Fin n
  /-- The vertical circle carrying the right side. -/
  right : Fin n
  /-- The horizontal circle carrying the lower side. -/
  bottom : Fin n
  /-- The horizontal circle carrying the upper side. -/
  top : Fin n
  left_ne_right : left ≠ right
  bottom_ne_top : bottom ≠ top
deriving DecidableEq, Fintype

/-- The 2-chain of a rectangle, for the cell structure of the torus whose 2-cells are the `n * n`
unit squares: the function on cells that is `1` on the cells covered by the rectangle and `0`
elsewhere. The cell `(i, j)` is covered when `i` lies on the cyclic interval from `left` to
`right` and `j` on the one from `bottom` to `top`. Its value at a cell is the multiplicity with
which a marking placed in that cell appears in the rectangle. A cell is named by its lower left
vertex, so `(i, j)` is the square between the vertical circles `i`, `i + 1` and the horizontal
circles `j`, `j + 1`. -/
def RectB.chain (r : RectB n) : Fin n × Fin n → ℤ := fun p =>
  if InArc r.left r.right p.fst ∧ InArc r.bottom r.top p.snd then 1 else 0

/-- An empty rectangle connecting two grid states. It consists of an initial state `src`, a final
state `tgt` and a rectangle `rect` such that `src` occupies the lower left and the upper right
corner of `rect`, `tgt` occupies the two other corners, the two states agree on every other
vertical circle, and no point of `src` lies in the interior of `rect`. The set `RectB°(x, y)` of
empty rectangles connecting `x` to `y` consists of those `r` with `r.src = x` and `r.tgt = y`.

See more: most-combinatorial-link-floer p.3
Convention: a grid state is the permutation sending a vertical circle to the horizontal circle that it meets in a point of the state; a rectangle is recorded by its four bounding circles, numbered from the left and from the bottom, and is swept rightwards and upwards, cyclically, from `left` and `bottom`. -/
structure EmptyRectB (n : ℕ) where
  /-- The initial grid state. -/
  src : Equiv.Perm (Fin n)
  /-- The final grid state. -/
  tgt : Equiv.Perm (Fin n)
  /-- The underlying rectangle. -/
  rect : RectB n
  src_left : src rect.left = rect.bottom
  src_right : src rect.right = rect.top
  tgt_left : tgt rect.left = rect.top
  tgt_right : tgt rect.right = rect.bottom
  agree : ∀ i, i ≠ rect.left → i ≠ rect.right → tgt i = src i
  empty : ∀ i, InOpenArc rect.left rect.right i → ¬ InOpenArc rect.bottom rect.top (src i)
deriving DecidableEq

set_option synthInstance.maxSize 4000 in
deriving instance Fintype for EmptyRectB

end Grid
