import Canon.Diagram.Basic

/-!
# Following the strands of a plat closure: the model for the proof of planarity

The plat closure of a braid word on `2n` strands is cut by horizontal lines, one above each letter
and one below the word.  The germs of strands at the points where the strands meet these lines
are the half-edges of the picture.  The definition of the plat closure, `Braid.platClosure` in
`Canon/Braid/Plat.lean`, finds its arcs by a rule, `Braid.platStrand`: from an end of a crossing
the strand is followed through vertical segments, caps and cups up to the next end of a crossing.

This file places the ends of the crossings on the lines (`Braid.platDart`, which the definition
uses), and states the rest of the rule once more, in the namespace `Braid.PlatModel`, so that the
proof that the arcs pair the ends of the crossings and can be drawn in the plane
(`Canon/Lemmas/Braid/PlatPlanar.lean`) can precede the definition.  The theorem
`Braid.platStrand_eq_model` of `Canon/Braid/Plat.lean` says that the rule of the definition is
this one.

* `Braid.platDart`: the half-edge that is a given end of a crossing.
* `Braid.PlatModel.follow`: following a strand through half-edges.
* `Braid.PlatModel.platStrand`: the end of a crossing at which the strand that leaves a given end
  of a crossing next arrives.
-/

namespace Braid

section

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- The half-edge that is the end number `d.2` of the crossing of the letter at level `d.1`. If
the letter crosses the positions `i` and `i + 1`, its ends are, counterclockwise: `0` the lower
right one, `1` the upper right one, `2` the upper left one, `3` the lower left one. -/
def platDart (d : Fin w.length × ZMod 4) : ℕ × ℕ × Bool :=
  match d.2.val with
  | 0 => (d.1.val + 1, (w.get d.1).1.val + 1, false)
  | 1 => (d.1.val, (w.get d.1).1.val + 1, true)
  | 2 => (d.1.val, (w.get d.1).1.val, true)
  | _ => (d.1.val + 1, (w.get d.1).1.val, false)

end

namespace PlatModel

/-- Follow a strand through a list of half-edges. Starting at the half-edge `x`, as long as `x`
is not an end of a crossing, move to the other end `β x` of the piece of strand that `x` begins,
pass to the half-edge `α (β x)` on the other side of the point reached, and go on from there. The
walk stops at the first end of a crossing, or when the number `k` of remaining steps is zero. -/
def follow {H : Type*} (α β : H → H) (isDart : H → Bool) : ℕ → H → H
  | 0, x => x
  | Nat.succ k, x => if isDart x then x else follow α β isDart k (α (β x))

/-- The position joined to the position `p` by a cap or a cup: positions `2k` and `2k + 1` are
partners. -/
def platMate (p : ℕ) : ℕ :=
  if p % 2 = 0 then p + 1 else p - 1

section

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- Whether the letter at level `l` of the word crosses the strand in position `p`. Levels count
from the top and positions from the left, both starting at `0`; the letter `i` crosses the strands
in positions `i` and `i + 1`. -/
def platTouches (l p : ℕ) : Bool :=
  match w[l]? with
  | some x => p == x.1.val || p == x.1.val + 1
  | none => false

/-- Whether a half-edge is an end of a crossing. A half-edge `(l, p, s)` is the germ of strand at
the point in position `p` on the horizontal line `l`, below the line if `s` is `true` and above it
if `s` is `false`. Line `l` lies just above the letter at level `l`, and the last line lies below
the whole word. The half-edge is an end of a crossing when the letter next to the line on the
side of the half-edge crosses the position `p`. -/
def platIsDart : ℕ × ℕ × Bool → Bool
  | (l, p, true) => platTouches w l p
  | (l, p, false) => l != 0 && platTouches w (l - 1) p

/-- The half-edge at the same point on the other side of the line. -/
def platFlip : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, s) => (l, p, !s)

/-- The other end of the piece of strand that begins at a half-edge which is not an end of a
crossing: the piece is a vertical segment to the neighbouring line, or a cup below the last line,
or a cap above the first line. -/
def platAcross : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (l, p, true) => if l < w.length then (l + 1, p, false) else (l, platMate p, true)
  | (l, p, false) => if 0 < l then (l - 1, p, true) else (l, platMate p, false)

/-- The level of the crossing and the number of the end that a half-edge is, when it is an end of
a crossing. -/
def platSlot : ℕ × ℕ × Bool → ℕ × ZMod 4
  | (l, p, true) => (l, if (w[l]?).map (fun x => x.1.val) = some p then 2 else 1)
  | (l, p, false) => (l - 1, if (w[l - 1]?).map (fun x => x.1.val) = some p then 3 else 0)

/-- The end of a crossing at which the strand that leaves the end `d` of a crossing next arrives,
after running along vertical segments, caps and cups, given by the level of its crossing and its
number. -/
def platStrand (d : Fin w.length × ZMod 4) : ℕ × ZMod 4 :=
  platSlot w (follow platFlip (platAcross w) (platIsDart w) (4 * n * (w.length + 1))
    (platFlip (platDart w d)))

end

end PlatModel

end Braid
