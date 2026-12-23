import Canon.FockGoncharov.Flip
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The positive atlases of the two moduli spaces of a surface

For an open surface `S` with a trivalent ribbon graph `Γ`, Fock and Goncharov put coordinates on
the moduli space of framed `PSL₂`-local systems (the `X`-space) and on the moduli space of twisted
decorated `SL₂`-local systems (the `A`-space): one coordinate for each edge of `Γ`. A flip of the
graph changes the coordinates by an explicit rational map without subtraction. Here both spaces
are presented by their fields of rational functions, the field of fractions of the polynomial
ring in the coordinates of the chart of `Γ`, and by the family of all the coordinate systems
reached from `Γ` by sequences of flips. The horocycle lengths of the holes and the rescaling of
the decorations at holes by them are also given in these coordinates.

## Main definitions

* `FockGoncharov.coord`: the variables of the field of rational functions in variables indexed
  by `E`.
* `FockGoncharov.xFlip`, `FockGoncharov.aFlip`: the change of the coordinates under a flip.
* `FockGoncharov.horocycleLength`: the function `α(p)` of a hole.
* `FockGoncharov.xAtlas`, `FockGoncharov.aAtlas`: the two atlases.
-/

namespace FockGoncharov

open TrivalentRibbonGraph

variable {E : Type*}

/-- The variable of index `e` in the field of rational functions in variables indexed by `E`,
the field of fractions of the ring of polynomials with integer coefficients. -/
noncomputable def coord (e : E) : FractionRing (MvPolynomial E ℤ) :=
  algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) (MvPolynomial.X e)

section Flip

variable {K : Type*} [Field K] [DecidableEq E]

/-- The change of the coordinates of the `X`-space under the flip of the graph `Γ` at the edge
`k`: from the coordinates `x` in the chart of `Γ`, the coordinates of the same point in the chart
of `Γ.flip k`. The coordinate of `k` is inverted. Let the ends at the two vertices of `k` be
`(k, false), p, q` and `(k, true), r, s` in the cyclic order, which the pictures of the source
show clockwise: in the picture (12.11) they are the ends of `X₀, X₁, X₂` and `X₀, X₃, X₄`. The
coordinate of every other edge is multiplied by `1 + x k` once for each of its ends among
`p, r`, and by `(1 + (x k)⁻¹)⁻¹` once for each of its ends among `q, s`. At a loop nothing
changes.

This is the geometric change of the coordinates: the rule of the picture (12.11) at each end of
an edge. When no edge has both an end among `p, r` and an end among `q, s`, it is the mutation
(10.2) of the cluster ensemble. An edge with two such ends, as on an eye or a virus of the
source, gets both factors, whose product is `x k` when `1 + x k` is not zero: this is Figure
10.6 of the source, where the mutation (10.2), which would not change that coordinate, is not
the flip. -/
def xFlip (Γ : TrivalentRibbonGraph E) (k : E) (x : E → K) : E → K :=
  if Γ.IsLoop k then x
  else fun e =>
    if e = k then (x k)⁻¹
    else x e *
      ((if (Γ.rot (k, false)).1 = e then 1 + x k else 1) *
        (if (Γ.rot (k, true)).1 = e then 1 + x k else 1)) *
      ((if (Γ.rot (Γ.rot (k, false))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1) *
        (if (Γ.rot (Γ.rot (k, true))).1 = e then (1 + (x k)⁻¹)⁻¹ else 1))

/-- The change of the coordinates of the `A`-space under the flip of the graph `Γ` at the edge
`k`. Let the ends at the two vertices of `k` be `(k, false), p, q` and `(k, true), r, s`
counterclockwise, so that the edges of `p, q, r, s` are dual to the sides of a quadrilateral with
diagonal `k`, those of `p` and `r` being opposite. Only the coordinate of `k` changes, and the
product of its old and its new value is the sum of the products of the coordinates of opposite
sides (the Ptolemy relation). At a loop nothing changes.

This is the geometric change of the coordinates, the rule of the picture (12.10) with each of
the four sides counted. When no edge is both one of the sides `p, r` and one of the sides
`q, s`, it is the mutation (10.3) of the cluster ensemble; on an eye or a virus of the source,
where one edge is two adjacent sides, the mutation (10.3) is not the flip. -/
def aFlip (Γ : TrivalentRibbonGraph E) (k : E) (a : E → K) : E → K :=
  if Γ.IsLoop k then a
  else Function.update a k
    ((a (Γ.rot (k, false)).1 * a (Γ.rot (k, true)).1 +
      a (Γ.rot (Γ.rot (k, false))).1 * a (Γ.rot (Γ.rot (k, true))).1) / a k)

/-- The coordinates of the `X`-space in the chart reached from the chart `x` of the graph `Γ` by
flipping, one after the other, the edges of the list `w`. -/
def xChart (Γ : TrivalentRibbonGraph E) (x : E → K) : List E → E → K
  | [] => x
  | k :: w => xChart (Γ.flip k) (xFlip Γ k x) w

/-- The coordinates of the `A`-space in the chart reached from the chart `a` of the graph `Γ` by
flipping, one after the other, the edges of the list `w`. -/
def aChart (Γ : TrivalentRibbonGraph E) (a : E → K) : List E → E → K
  | [] => a
  | k :: w => aChart (Γ.flip k) (aFlip Γ k a) w

end Flip

section Holes

variable [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

variable {K : Type*} [Field K]

/-- The horocycle length `α(p)` of a hole `p`, as a function of the coordinates `a` of the
`A`-space in the chart of `Γ`: the sum, over the corners at `p` of the triangles of the dual
triangulation, of the coordinate of the side opposite to the corner divided by the product of
the coordinates of the two sides that meet at the corner. The corners at `p` are the left turns
of the face path of `p`: after the oriented edge `d` the path turns from the edge of `d` to the
edge of `Γ.left d`, and the third edge at that vertex is the edge of `Γ.right d`. For positive
real coordinates it is the length of the decorating horocycle at `p`.

See more: fock-goncharov-moduli-local-systems p.196
Convention: the coordinates are elements of a field and a quotient by zero is zero, as for the division of Mathlib; the coordinates of the charts of the atlas are not zero. -/
def horocycleLength (a : E → K) (p : Γ.Hole) : K :=
  ∑ d : E × Bool, if Γ.hole d = p then a (Γ.right d).1 / (a d.1 * a (Γ.left d).1) else 0

/-- The coordinates of the `A`-space after the decoration at every hole of the set `σ` has been
rescaled by the horocycle length of that hole: the coordinate of an edge is multiplied by the
horocycle length of the hole at each of its two sides that belongs to `σ` (twice when the same
hole of `σ` lies on both sides). -/
def twist (σ : Finset Γ.Hole) (a : E → K) : E → K := fun e =>
  a e * (if Γ.hole (e, false) ∈ σ then horocycleLength Γ a (Γ.hole (e, false)) else 1) *
    (if Γ.hole (e, true) ∈ σ then horocycleLength Γ a (Γ.hole (e, true)) else 1)

end Holes

/-- The positive atlas of the moduli space of framed `PSL₂`-local systems on the surface of the
trivalent ribbon graph `Γ`, read in its field of rational functions. The field is the field of
rational functions in the edge coordinates of the chart of `Γ`. There is one chart for each
finite sequence `w` of edges: `xAtlas Γ w e` is the coordinate of the edge `e` in the chart of
the ribbon graph obtained from `Γ` by flipping the edges of `w` one after the other. Since any
two trivalent ribbon graphs of the surface are joined by flips, these are the charts of all the
trivalent ribbon graphs onto which the surface retracts (a chart may occur many times).

A flip changes the coordinates by the geometric rule of the picture (12.11), applied at each
end of an edge at the two vertices of the flipped edge `k`: the factor `1 + X_k` at an end that
follows an end of `k` in the cyclic order `rot`, the factor `(1 + X_k⁻¹)⁻¹` at an end that
precedes one. This is forced by the definition of the coordinates: `X_k` is the cross-ratio `r⁺`
of the flags at the four holes around `k`, in the order given by the orientation of the surface,
counted from a hole beside `k`, which is an end of the edge dual to `k` (p.12, p.166). The edge
functions of Section 9 are counted from the other two flags (p.137): they are the inverses
`X_k⁻¹`, and the exchange matrix (1.28) that belongs to them is the negative of the matrix of
p.169, which belongs to the coordinates `X_k`.

The source draws the orientation of the surface, and with it the cyclic order, clockwise on its
pictures (p.82). In the left graph of the picture (12.11) the edge `X₀` is upright, with `X₁`,
`X₂` at its upper and `X₃`, `X₄` at its lower end. So there `X₁` and `X₃` get the factor
`1 + X₀`. Where no edge has both an end that follows an end of `k` and an end that precedes one,
the rule is the mutation (10.2) of the cluster ensemble. An edge with two such ends, as on an eye
or a virus of the source, is multiplied by `X_k`: this is Figure 10.6 of the source, which remarks
that the mutation leaves such a coordinate unchanged and does not agree with the geometric rule
there.

See more: fock-goncharov-moduli-local-systems p.176
See more: fock-goncharov-moduli-local-systems p.161
See more: fock-goncharov-moduli-local-systems p.82
Convention: function field; charts by flip sequences from Γ, a loop not flipped, no 1/0; X_k is r+ from a hole beside k in the orientation of S (p.166): so 1+X_k at ends after k's in rot, X_1, X_3 in (12.11) (clockwise, p.82; X_0 upright in the left graph, X_1, X_2 on top); eye: X_i X_k, Fig 10.6, not (10.2). -/
noncomputable def xAtlas [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    List E → E → FractionRing (MvPolynomial E ℤ) :=
  xChart Γ coord

/-- The positive atlas of the moduli space of twisted decorated `SL₂`-local systems on the surface
of the trivalent ribbon graph `Γ`, read in its field of rational functions, the field of rational
functions in the edge coordinates of the chart of `Γ`. There is one chart for each finite
sequence `w` of edges: `aAtlas Γ w e` is the coordinate of the edge `e` in the chart of the
ribbon graph obtained from `Γ` by flipping the edges of `w` one after the other. Since any two
trivalent ribbon graphs of the surface are joined by flips, these are the charts of all the
trivalent ribbon graphs onto which the surface retracts (a chart may occur many times).

A flip changes the coordinates by the geometric rule of the picture (12.10), the Ptolemy
relation with each of the four sides of the quadrilateral counted. Where no edge is both a side
that follows an end of the flipped edge and a side that precedes one, this is the mutation
(10.3) of the cluster ensemble; on an eye or a virus of the source, where one edge is two such
sides, the mutation does not agree with the geometric rule, as the source remarks.

See more: fock-goncharov-moduli-local-systems p.175
See more: fock-goncharov-moduli-local-systems p.161
See more: fock-goncharov-moduli-local-systems p.82
Convention: the space is given by its function field, charts by flip sequences from Γ; a loop is not flipped; no 1/0 occurs; a flip changes only A_k, to (A_p A_r + A_q A_s)/A_k, p, r the edges after the two ends of k in rot, q, s those before: so (12.10), applied to each side also on an eye, rather than (10.3). -/
noncomputable def aAtlas [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    List E → E → FractionRing (MvPolynomial E ℤ) :=
  aChart Γ coord

end FockGoncharov
