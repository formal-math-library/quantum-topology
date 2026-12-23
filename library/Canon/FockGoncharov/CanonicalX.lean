import Canon.FockGoncharov.CanonicalA
import Canon.Lemmas.FockGoncharov.TropicalFlip
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Integral tropical points of the `X`-space and the canonical map `I_X`

A point of the moduli space of framed `PSL₂`-local systems on an open surface with values in
the tropical semifield of the integers is a collection of integer coordinate vectors, one for
each chart of the atlas of the space, carried into one another by the tropical transition maps.
Fock and Goncharov call these points laminations, and they are the integral `X`-laminations:
collections of disjoint simple curves with positive integer weights, each curve being closed and
not peripheral or joining two holes, together with an orientation of every hole that is met by a
curve. The coordinate of such a lamination on an edge of a trivalent ribbon graph is the signed
total weight of the curves that run along the edge diagonally.

This file contains these points, the reconstruction of the curves from the coordinates, and the
canonical map of Fock and Goncharov, which sends such a point to a rational function on the
moduli space of twisted decorated `SL₂`-local systems. For the orientations induced by the
surface a closed curve contributes the trace of a power of its monodromy and a curve between two
holes its `λ`-length; the other orientations are reached by the involutions of the holes, which
rescale the decoration at a hole by its horocycle length.

## Main definitions

* `FockGoncharov.XTropicalPoint Γ`: the integral tropical points of the `X`-space.
* `FockGoncharov.canonicalX Γ l`: the function `I_X(l)` in the coordinates of the chart of `Γ`.

The tropical transition maps are computed by `tropXFlip` and `tropXChart` of
`Canon.Lemmas.FockGoncharov.TropicalFlip`. The
reconstruction of the curves is in the helper definitions `XTropicalPoint.next`, `rev`,
`IsSwitch`, `switches`, `closed`, `route`, `mult`, `initial`, `lastTime`, `lastSwitch`; the
transport along the curves is `XTropicalPoint.transport`, the function of the curves
`XTropicalPoint.curveValue`, and the holes with the other orientation
`XTropicalPoint.reversedHoles`.
-/

namespace FockGoncharov

open TrivalentRibbonGraph

variable {E : Type*}

/-- A point of the moduli space of framed `PSL₂`-local systems on the surface of the trivalent
ribbon graph `Γ` with values in the tropical semifield of the integers, in which the sum is
`max` and the product is `+`; the source calls these points laminations. It is a collection of
integer coordinate vectors, one for each chart of the atlas `xAtlas Γ`, that the transition maps
of the atlas, read in this semifield, carry into one another: `coord` is the vector in the chart
of `Γ`, and `chart w` is the vector in the chart `w`. A transition map is a positive rational
map, and its component read in the semifield at `coord` is the tropical value
`HasTropicalValue coord` of that rational function: the largest weight of a monomial of the
numerator minus that of the denominator. Every family of integers is the `coord` of exactly one
point, `XTropicalPoint.ofCoord`.

By the source these points are the integral `X`-laminations: the collections of disjoint simple
curves with positive integer weights, closed and not retractable to a hole or joining two holes,
with an orientation of each hole that a curve enters; `coord e` is the total weight of the
curves that run along `e` diagonally, with the sign `+` when the curve enters by a left turn
and leaves by a right turn. The curves are recovered from `coord` in this file.

See more: fock-goncharov-moduli-local-systems p.54
See more: fock-goncharov-moduli-local-systems p.85
See more: fock-goncharov-moduli-local-systems p.176
Convention: P = ℤ^t with max as sum and + as product; the positive space is given by the charts of xAtlas, so the maps ψ from Γ's chart are those of (12.11) under its convention, on eyes too; the vector of Γ's chart is a separate field, and compatibility with it gives that between any two charts. -/
structure XTropicalPoint [DecidableEq E] (Γ : TrivalentRibbonGraph E) where
  /-- The coordinates in the chart of `Γ`: the signed total weight of the curves of the
  lamination that run diagonally along each edge. -/
  coord : E → ℤ
  /-- The coordinates in all the charts of the atlas. -/
  chart : List E → E → ℤ
  /-- The coordinates in a chart are the values in the tropical semifield, at the coordinates in
  the chart of `Γ`, of the transition map to that chart of the atlas. -/
  chart_hasTropicalValue : ∀ w e, HasTropicalValue coord (xAtlas Γ w e) (chart w e)

namespace XTropicalPoint

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The tropical point with the coordinates `x` in the chart of `Γ`: its coordinates in the
other charts are obtained from `x` by the tropical transition maps. -/
def ofCoord (x : E → ℤ) : XTropicalPoint Γ :=
  ⟨x, tropXChart Γ x, hasTropicalValue_xAtlas Γ x⟩

/-- The coordinates of a tropical point in the charts are computed from those in the chart of `Γ`
by the tropical transition maps: tropical values are unique. -/
theorem chart_eq (l : XTropicalPoint Γ) (w : List E) : l.chart w = tropXChart Γ l.coord w :=
  funext fun e => (l.chart_hasTropicalValue w e).unique (hasTropicalValue_xAtlas Γ l.coord w e)

variable [Fintype E] (l : XTropicalPoint Γ)

/-- The sum of the coordinates along the face path of the hole `p`, an edge with the hole on
both sides being counted twice. Its absolute value is the total weight of the ends of curves at
`p`; it is negative exactly when curves enter `p` and the orientation of `p` is opposite to the
one induced by the surface. -/
def holeSum (p : Γ.Hole) : ℤ :=
  ∑ d : E × Bool, if Γ.hole d = p then l.coord d.1 else 0

/-- The next place of a leaf. A place `(d, j)` is the piece of a leaf that runs along the
oriented edge `d` in position `j`; along every oriented edge there is one piece for each integer,
the positions increasing from left to right, and the pieces in negative positions turn left at
the end of `d` while the others turn right. The pieces that enter an oriented edge `d'` by a left
turn fill the positions below `l.coord d'`. -/
def next (s : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  if s.2 < 0 then (Γ.left s.1, s.2 + l.coord (Γ.left s.1).1)
  else (Γ.right s.1, s.2 + l.coord (Γ.right s.1).1)

/-- The same piece of a leaf run in the opposite direction. -/
def rev (s : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  (otherEnd s.1, l.coord s.1.1 - 1 - s.2)

/-- The piece `s` of a leaf runs diagonally along its edge: it enters by a left turn and leaves
by a right turn, or it enters by a right turn and leaves by a left turn. -/
def IsSwitch (s : (E × Bool) × ℤ) : Prop :=
  (0 ≤ s.2 ∧ s.2 < l.coord s.1.1) ∨ (l.coord s.1.1 ≤ s.2 ∧ s.2 < 0)

instance (s : (E × Bool) × ℤ) : Decidable (l.IsSwitch s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The diagonal pieces of the leaves, each in both directions. There are finitely many, and
the leaves of the lamination are the leaves through them: a leaf without a diagonal piece runs
around a single hole and is discarded. -/
def switches : Finset ((E × Bool) × ℤ) :=
  Finset.univ.biUnion fun d =>
    (Finset.Ico (min 0 (l.coord d.1)) (max 0 (l.coord d.1))).image (Prod.mk d)

open Classical in
/-- The diagonal pieces of the closed leaves: those to which their leaf returns. -/
noncomputable def closed : Finset ((E × Bool) × ℤ) :=
  l.switches.filter fun s => s ∈ Function.periodicPts l.next

/-- The closed path on the graph of the leaf through the piece `s`: the oriented edges along
which it runs from `s` up to its first return to `s`. For a leaf that is not closed the list is
empty. -/
noncomputable def route (s : (E × Bool) × ℤ) : List (E × Bool) :=
  (List.range (Function.minimalPeriod l.next s)).map fun n => (l.next^[n] s).1

open Classical in
/-- The number of closed leaves parallel to the closed leaf through the diagonal piece `s`, this
leaf included: the number of diagonal pieces from which the leaf follows the same path. It is
the weight of the closed curve in the lamination. -/
noncomputable def mult (s : (E × Bool) × ℤ) : ℕ :=
  (l.closed.filter fun t => l.route t = l.route s).card

open Classical in
/-- The first diagonal pieces of the leaves that join two holes, for both directions of every
such leaf: the diagonal pieces before which there is no other one on their leaf, so that before
them the leaf only winds around a hole. -/
noncomputable def initial : Finset ((E × Bool) × ℤ) :=
  l.switches.filter fun s => ∀ n : ℕ, ¬ l.IsSwitch (l.next^[n + 1] (l.rev s))

/-- The number of steps from the piece `s` to the last diagonal piece of its leaf. It is meant for
the first diagonal piece of a leaf that joins two holes, after which there are only finitely
many others. -/
noncomputable def lastTime (s : (E × Bool) × ℤ) : ℕ :=
  sSup {n : ℕ | l.IsSwitch (l.next^[n] s)}

/-- The last diagonal piece of the leaf through the piece `s`, after which the leaf only winds
around a hole. -/
noncomputable def lastSwitch (s : (E × Bool) × ℤ) : (E × Bool) × ℤ :=
  l.next^[l.lastTime s] s

/-- The holes whose orientation in the lamination is opposite to the one induced by the surface:
those with a negative sum of the coordinates around them. -/
def reversedHoles : Finset Γ.Hole :=
  Finset.univ.filter fun p => l.holeSum p < 0

variable {K : Type*} [Field K]

/-- The term of a corner of the dual triangulation in the coordinates `a` of the `A`-space: the
coordinate of the opposite side divided by the product of the coordinates of the two sides at
the corner, for the corner that the leaf passes when it leaves the piece `s`. -/
def cornerTerm (Γ : TrivalentRibbonGraph E) (a : E → K) (s : (E × Bool) × ℤ) : K :=
  if s.2 < 0 then a (Γ.right s.1).1 / (a s.1.1 * a (Γ.left s.1).1)
  else a (Γ.left s.1).1 / (a s.1.1 * a (Γ.right s.1).1)

/-- The matrix of a diagonal passage along the edge `e`, in the coordinates `a` of the
`A`-space: the transport of the twisted decorated local system from one side of the edge of the
dual triangulation to the other, with the sign of the source removed. -/
def aCross (a : E → K) (e : E) : Matrix (Fin 2) (Fin 2) K :=
  !![0, a e; (a e)⁻¹, 0]

/-- The matrix of the passage through a corner with the term `c`: the unipotent transport around
a vertex of the dual triangulation, with the sign of the source removed. -/
def aCorner (c : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; c, 1]

/-- The transport along the piece `s` of a leaf and the corner after it: the passage across the
edge when the piece is diagonal, then the passage through the corner. -/
def stepMatrix (a : E → K) (s : (E × Bool) × ℤ) : Matrix (Fin 2) (Fin 2) K :=
  (if l.IsSwitch s then aCross a s.1.1 else 1) * aCorner (cornerTerm Γ a s)

/-- The transport along `n` consecutive pieces of the leaf through `s`, from `s` on, with the
corners after them. -/
def transport (a : E → K) (s : (E × Bool) × ℤ) (n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  ((List.range n).map fun i => l.stepMatrix a (l.next^[i] s)).prod

open Classical in
/-- The function of the curves of the lamination, their orientations at the holes left aside. It
is the product of two factors. The first is the product, over the classes of parallel closed
leaves, of the trace of the `k`-th power of the transport once around the leaf, `k` being the
number of leaves in the class. The second is the product, over the leaves that join two holes,
of the `λ`-length of the leaf: the upper right entry of the transport from its first diagonal
piece through its last one. The products are taken over pairs of a name of the class or leaf and
its value; the value is the same for all the pieces with the same name. -/
noncomputable def curveValue (a : E → K) : K :=
  (∏ p ∈ l.closed.image fun s =>
      (routeClass (l.route s),
        Matrix.trace (l.transport a s (Function.minimalPeriod l.next s) ^ l.mult s)),
      p.2) *
    ∏ p ∈ l.initial.image fun s =>
      (s(s, l.rev (l.lastSwitch s)),
        (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1), p.2

/-- The value of the canonical function of the lamination of `l` at the point of the `A`-space
with coordinates `a` in the chart of `Γ`: the function of the curves at the image of the point
under the involutions of the holes with the orientation opposite to that of the surface. -/
noncomputable def value (a : E → K) : K :=
  l.curveValue (twist Γ l.reversedHoles a)

end XTropicalPoint

/-- The canonical map `I_X` of Fock and Goncharov for `SL₂`: the rational function on the moduli
space of twisted decorated `SL₂`-local systems attached to the tropical point `l`, that is, to
the integral `X`-lamination with the coordinates `l.coord`, in the coordinates `A_e` of the
chart of `Γ`. The map is multiplicative on unions of curves that are pairwise not isotopic. A
closed curve of weight `k` gives the trace of the `k`-th power of the monodromy of the twisted
local system along the curve, with the sign for which it is a Laurent polynomial with positive
coefficients. A curve of weight `k` that joins two holes, both oriented as the boundary of the
surface, gives the `k`-th power of its `λ`-length, the pairing of the decorations at its two
ends, which is the upper right entry of the transport along the curve. For the other
orientations of the holes the map is defined by equivariance under the involutions of the holes:
if `σ` is the set of the holes with the opposite orientation, the function of `l` is the
pull-back of the function of the same curves with the orientation of the surface under the
involution that rescales the decoration at each hole of `σ` by its horocycle length.

See more: fock-goncharov-moduli-local-systems p.181
See more: fock-goncharov-moduli-local-systems p.196
See more: fock-goncharov-moduli-local-systems p.174
Convention: a rational function in the A_e of Γ; the matrices of p.184 without minus signs (the positive one of ±I'); curves as reconstructed from the coordinates (p.174), their windings cut off; a hole is reversed exactly when the sum of the coordinates around it is negative (p.177). -/
noncomputable def canonicalX [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
    (l : XTropicalPoint Γ) : FractionRing (MvPolynomial E ℤ) :=
  l.value coord

end FockGoncharov
