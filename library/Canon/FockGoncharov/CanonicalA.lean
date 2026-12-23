import Canon.FockGoncharov.Atlas
import Mathlib.Data.List.Cycle
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Integral tropical points of the `A`-space and the canonical map `I_A`

A point of the moduli space of twisted decorated `SL₂`-local systems on an open surface with
values in the tropical semifield of the integers is a collection of integer coordinate vectors,
one for each chart of the atlas of the space, carried into one another by the tropical
transition maps. Fock and Goncharov call these points laminations: such a point is a collection
of disjoint simple closed curves with integer weights, the weights being positive except for the
loops around the holes, and its coordinate on an edge of a trivalent ribbon graph is half the
total weight of the curves that cross the edge. They are the integral `A`-laminations with
integer coordinates.

This file contains these points, the reconstruction of the curves from the coordinates, and the
canonical map of Fock and Goncharov, which sends such a point to a rational function on the
moduli space of framed `PSL₂`-local systems: a loop that is not peripheral contributes the trace
of a power of its monodromy, and a peripheral loop the eigenvalue of its monodromy on the framing
line.

## Main definitions

* `FockGoncharov.ATropicalPoint Γ`: the integral tropical points of the `A`-space.
* `FockGoncharov.canonicalA Γ l`: the function `I_A(l)` in the coordinates of the chart of `Γ`.

The tropical transition maps are the helper definitions `tropAFlip`, `tropAChart`,
`tropHorocycle`, `tropTwist`. The reconstruction is in the helper definitions
`ATropicalPoint.corner`, `loopWeight`, `bundle`, `width`, `strands`, `next`, `route`, `mult`;
`closedRoute`, `routeClass`, `pathMatrix` and `loopMatrix` are shared with the file on the
`X`-space.
-/

namespace FockGoncharov

open TrivalentRibbonGraph

variable {E : Type*}

/-- The closed path followed by a point `s₀` that is moved by a map `next`, read through a map
`dart` to the oriented edges of a graph: the list of the oriented edges `dart s` of the points
`s` met from the given point up to the first return to `s₀`, provided that this return happens
within `n` steps; otherwise there is no value. -/
def closedRoute {S : Type*} [DecidableEq S] (next : S → S) (dart : S → E × Bool) (s₀ : S) :
    ℕ → S → Option (List (E × Bool))
  | 0, _ => none
  | n + 1, s =>
    if next s = s₀ then some [dart s]
    else (closedRoute next dart s₀ n (next s)).map fun r => dart s :: r

/-- The closed path on the graph through the oriented edges of the list `r`, without base point
and without direction: the cyclic list `r` together with the cyclic list of the opposite
oriented edges in the opposite order. Two closed curves that are retracted to the graph without
backtracking are isotopic exactly when they have the same such path. -/
def routeClass (r : List (E × Bool)) : Sym2 (Cycle (E × Bool)) :=
  s((r : Cycle (E × Bool)), (r : Cycle (E × Bool)).reverse.map otherEnd)

section Matrices

variable {K : Type*} [Field K] [DecidableEq E]

/-- The product of the matrices of the steps of a path on the graph `Γ`. The path is the list of
the oriented edges that it runs along; a step leads from an oriented edge `d` to the next one,
and its matrix is `stepL d` when the path turns left after `d` and `stepR d` when it turns
right. -/
def pathMatrix (Γ : TrivalentRibbonGraph E)
    (stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K) :
    List (E × Bool) → Matrix (Fin 2) (Fin 2) K
  | d :: d' :: r =>
    (if d' = Γ.left d then stepL d else stepR d) * pathMatrix Γ stepL stepR (d' :: r)
  | _ => 1

/-- The product of the matrices of the steps of a closed path on the graph `Γ`, read from its
first oriented edge once around and back to it. -/
def loopMatrix (Γ : TrivalentRibbonGraph E) (stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K)
    (r : List (E × Bool)) : Matrix (Fin 2) (Fin 2) K :=
  pathMatrix Γ stepL stepR (r ++ r.take 1)

/-- The monodromy, in the coordinates `x` of the `X`-space, of a framed local system along a
path that runs along the oriented edge `d` and then turns left: the product of the diagonal
matrix with entries `1` and `(x d)⁻¹` and the upper unipotent matrix. It is the matrix of the
source divided by the square root of the coordinate. -/
def xLeftStep (x : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 1; 0, (x d.1)⁻¹]

/-- The monodromy, in the coordinates `x` of the `X`-space, of a framed local system along a
path that runs along the oriented edge `d` and then turns right: the product of the diagonal
matrix with entries `1` and `(x d)⁻¹` and the lower unipotent matrix. -/
def xRightStep (x : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; (x d.1)⁻¹, (x d.1)⁻¹]

end Matrices

section Tropical

variable [DecidableEq E]

/-- The change of the coordinates of an integral tropical point of the `A`-space under the flip
of the graph `Γ` at the edge `k`: the tropical form of `aFlip`, with `max` for the sum, `+` for
the product and `-` for the quotient. Only the coordinate of `k` changes: its new value is the
greater of the two sums of the coordinates of opposite sides of the quadrilateral with diagonal
`k`, minus its old value. At a loop nothing changes. -/
def tropAFlip (Γ : TrivalentRibbonGraph E) (k : E) (a : E → ℤ) : E → ℤ :=
  if Γ.IsLoop k then a
  else Function.update a k
    (max (a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1)
      (a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1) - a k)

/-- The coordinates of an integral tropical point of the `A`-space in the chart reached from the
chart `a` of the graph `Γ` by flipping, one after the other, the edges of the list `w`: the
tropical form of `aChart`. -/
def tropAChart (Γ : TrivalentRibbonGraph E) (a : E → ℤ) : List E → E → ℤ
  | [] => a
  | k :: w => tropAChart (Γ.flip k) (tropAFlip Γ k a) w

variable [Fintype E]

/-- The tropical form of the horocycle length of the hole on the left of the oriented edge `d`:
the greatest, over the corners `d'` of the face path of that hole, of the coordinate of the edge
opposite to the corner minus the coordinates of the two edges that meet at the corner. -/
def tropHorocycle (Γ : TrivalentRibbonGraph E) (a : E → ℤ) (d : E × Bool) : ℤ :=
  (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).sup'
    ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, rfl⟩⟩
    fun d' => a (Γ.right d').1 - a d'.1 - a (Γ.left d').1

/-- The coordinates of an integral tropical point of the `A`-space after the decoration at every
hole of the set `σ` has been rescaled by the horocycle length of that hole: the tropical form of
`twist`. The tropical horocycle length of the hole at each of the two sides of an edge that
belongs to `σ` is added to the coordinate of the edge. -/
def tropTwist (Γ : TrivalentRibbonGraph E) (σ : Finset Γ.Hole) (a : E → ℤ) : E → ℤ :=
  fun e => a e + (if Γ.hole (e, false) ∈ σ then tropHorocycle Γ a (e, false) else 0) +
    (if Γ.hole (e, true) ∈ σ then tropHorocycle Γ a (e, true) else 0)

end Tropical

/-- A point of the moduli space of twisted decorated `SL₂`-local systems on the surface of the
trivalent ribbon graph `Γ` with values in the tropical semifield of the integers, in which the
sum is `max` and the product is `+`; the source calls these points laminations. It is a
collection of integer coordinate vectors, one for each chart of the atlas `aAtlas Γ` and each
image of such a chart under the involutions of the holes, that the tropical transition maps carry
into one another: `coord` is the vector in the chart of `Γ`, and
`chart (σ, w)` is the vector in the chart reached by rescaling the decorations at the holes of
`σ` and then flipping the edges of `w`. The point is determined by `coord`, which may be any
family of integers.

By the source these points are the collections of disjoint simple closed curves with integer
weights, positive except for the loops around the holes, whose coordinates are integers:
`coord e` is half the total weight of the curves through the edge `e`. The curves are recovered
from `coord` in this file.

See more: fock-goncharov-moduli-local-systems p.127
See more: fock-goncharov-moduli-local-systems p.54
See more: fock-goncharov-moduli-local-systems p.172
Convention: charts: those of aAtlas and their images under the involutions of the holes, named by a hole set and a flip sequence from Γ; the vector of Γ's chart is a separate field; transition maps in tropical form: flip (12.5), a_k to max(a_p+a_r, a_q+a_s) - a_k, none at a loop; rescaling at a hole. -/
structure ATropicalPoint [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E) where
  /-- The coordinates in the chart of `Γ`: half the total weight of the curves of the lamination
  that run along each edge. -/
  coord : E → ℤ
  /-- The coordinates in all the charts of the atlas. -/
  chart : Finset Γ.Hole × List E → E → ℤ
  /-- The coordinates in the charts are the images of those in the chart of `Γ` under the
  tropical transition maps. -/
  chart_eq : ∀ c, chart c = tropAChart Γ (tropTwist Γ c.1 coord) c.2

namespace ATropicalPoint

variable [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : ATropicalPoint Γ)

/-- The tropical point with the coordinates `a` in the chart of `Γ`: its coordinates in the
other charts are obtained from `a` by the tropical transition maps. -/
def ofCoord (a : E → ℤ) : ATropicalPoint Γ :=
  ⟨a, fun c => tropAChart Γ (tropTwist Γ c.1 a) c.2, fun _ => rfl⟩

/-- The total weight of the curves of the lamination that pass through a corner of the graph:
the corner at which a path running along the oriented edge `d` turns left, between the edge of
`d` and the edge of `Γ.left d`. It is the sum of the coordinates of these two edges minus the
coordinate of the third edge at the vertex. -/
def corner (d : E × Bool) : ℤ :=
  l.coord d.1 + l.coord (Γ.left d).1 - l.coord (Γ.right d).1

/-- The weight of the loop of the lamination that surrounds the hole on the left of the oriented
edge `d`: the least of the weights through the corners of the face path of that hole. It may be
negative. -/
def loopWeight (d : E × Bool) : ℤ :=
  (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).inf'
    ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, rfl⟩⟩ l.corner

/-- The number of strands of the curves that do not surround a hole which, running along the
oriented edge `d`, turn left at its end: the weight through that corner minus the weight of the
loop around the hole on the left. -/
def bundle (d : E × Bool) : ℕ :=
  (l.corner d - l.loopWeight d).toNat

/-- The number of strands of the curves that do not surround a hole which run along the edge of
`d`: those that turn left at the end of `d` and those that turn right there. -/
def width (d : E × Bool) : ℕ :=
  l.bundle d + l.bundle (otherEnd (Γ.right d))

/-- The strands of the lamination with their directions: a strand `(d, j)` is the piece of a
curve not surrounding a hole that runs along the oriented edge `d` in position `j`, the positions
across the edge being counted from the left of `d`, from `0` to `l.width d - 1`. Every piece
occurs twice, once for each direction. -/
def strands : Finset ((E × Bool) × ℕ) :=
  Finset.univ.biUnion fun d => (Finset.range (l.width d)).image (Prod.mk d)

/-- The strand that follows a strand on its curve. The strands in the positions below
`l.bundle d` turn left and keep their position from the left; the others turn right and keep
their position from the right. The curves so obtained do not cross. -/
def next (s : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  if s.2 < l.bundle s.1 then (Γ.left s.1, s.2)
  else (Γ.right s.1, l.width (Γ.right s.1) + s.2 - l.width s.1)

/-- The closed path on the graph of the curve through a strand: the oriented edges along which
the curve runs, from the strand once around the curve. -/
def route (s : (E × Bool) × ℕ) : List (E × Bool) :=
  (closedRoute l.next Prod.fst s l.strands.card s).getD []

/-- The number of curves of the lamination parallel to the curve through the strand `s`, this
curve included: the number of strands that follow the same path from the same oriented edge.
It is the weight of the curve in the lamination. -/
def mult (s : (E × Bool) × ℕ) : ℕ :=
  (l.strands.filter fun t => l.route t = l.route s).card

variable {K : Type*} [Field K]

open Classical in
/-- The value of the canonical function of the lamination of `l` at the point of the `X`-space
with coordinates `x` in the chart of `Γ`: the monomial `∏ x e ^ l.coord e` times the product,
over the classes of parallel curves of `l` that do not surround a hole, of the trace of the `n`-th
power of the monodromy along the curve, `n` being the number of curves in the class. The
monodromy is the product along the curve of the matrices `xLeftStep` and `xRightStep`. The
product over the classes is taken over the pairs of a closed path and a trace; the trace is the
same for all the strands of a class. -/
noncomputable def value (x : E → K) : K :=
  (∏ e, x e ^ l.coord e) *
    ∏ p ∈ l.strands.image fun s =>
      (routeClass (l.route s),
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s)), p.2

end ATropicalPoint

/-- The canonical map `I_A` of Fock and Goncharov for `SL₂`: the rational function on the moduli
space of framed `PSL₂`-local systems attached to the tropical point `l`, that is, to the
integral `A`-lamination with the coordinates `l.coord`, in the coordinates `X_e` of the chart
of `Γ`. The map is multiplicative on unions of curves that are pairwise not isotopic. A curve
of weight `k` that does not surround a hole gives the trace of the `k`-th power of the
monodromy of the local system along the curve, lifted to `SL₂` so that the trace is a Laurent
polynomial with positive coefficients. A loop of weight `k` around a hole gives the `k`-th
power of the eigenvalue of the monodromy around the hole on the framing line; `k` may be
negative. The result is `∏ X_e ^ a_e`, for the coordinates `a_e` of `l`, times the product over
the curves not surrounding a hole of the traces of the products of the matrices
`diag (1, X_e⁻¹)` and the unipotent matrices of the left and right turns; the square roots of
the source cancel because the coordinates are integers.

See more: fock-goncharov-moduli-local-systems p.181
See more: fock-goncharov-moduli-local-systems p.182
See more: fock-goncharov-moduli-local-systems p.184
Convention: the sign is positive; ∏ X_e ^ a_e, for a_e half the weight crossing e, gathers the eigenvalues of the hole loops and the square roots of the matrices (12.19) of all curves, so each curve gives the trace of its normalised monodromy's power; classes with equal traces stay separate factors. -/
noncomputable def canonicalA [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
    (l : ATropicalPoint Γ) : FractionRing (MvPolynomial E ℤ) :=
  l.value coord

end FockGoncharov
