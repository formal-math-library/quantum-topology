import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Marked graphs in a disc

Khovanov and Rozansky attach a factorization to a planar graph of a particular kind, embedded in
a disc: the graph has unoriented wide edges, oriented edges, which may end on the boundary of the
disc, and oriented loops, and it carries marks on its oriented edges and loops. This file defines
these graphs, the sign of a boundary point, and the polynomial rings in the variables at the
marks and at the boundary points, with their grading.

The disc is the closed unit disc of the complex plane.

## Main definitions

* `KhovanovRozansky.MarkedGraph a b c`: the marked graphs in the disc with `a` wide edges, `b`
  oriented edges and `c` oriented loops.
* `KhovanovRozansky.MarkedGraph.boundary`: the set `∂Γ` of boundary points.
* `KhovanovRozansky.MarkedGraph.sign`: the sign `s(i)` of a boundary point.
* `KhovanovRozansky.MarkedGraph.boundaryRing`: the subring `R′ = ℚ[xᵢ : i ∈ ∂Γ]` of the ring
  `R = ℚ[xᵢ : i ∈ m(Γ)]`.
* `KhovanovRozansky.MarkedGraph.homogeneousPart`: the grading of `R` in which every variable
  has degree `2`.
-/

namespace KhovanovRozansky

/-- A marked graph in a disc, with `a` wide edges, `b` oriented edges and `c` oriented loops: a
graph embedded in the closed unit disc of the complex plane, together with a finite set of
marks.

The graph has unoriented edges, the wide edges, oriented edges, and oriented loops, which are
closed curves without vertices. Every edge is a continuous curve parametrised by `[0, 1]`, an
oriented edge along its orientation, and every loop is a continuous curve parametrised by the
unit circle, whose counterclockwise direction gives the orientation. That the graph is embedded
means that these curves are injective and meet only as follows. A loop meets nothing else, two
wide edges do not meet, and an oriented edge meets a wide edge or another oriented edge only at
an end of a wide edge. Wide edges and loops lie in the open disc, and so do the oriented edges,
except that each of their two ends lies either on the boundary circle or at an end of a wide
edge. The ends of the wide edges are the vertices: at the end `wide k 0` exactly two oriented
edges meet the wide edge, and both end there, and at the other end `wide k 1` exactly two
oriented edges meet it, and both start there.

The marks are points of the oriented edges and of the loops, none of them on a wide edge. Every
end of an oriented edge on the boundary circle is a mark, and every oriented edge with no end on
the boundary circle contains a mark. Further marks on the oriented edges are allowed, and a loop
may carry any finite number of marks, or none.

See more: khovanov-rozansky-matrix-factorizations-i p.48
See more: khovanov-rozansky-matrix-factorizations-i p.8
See more: khovanov-rozansky-matrix-factorizations-i p.3
Convention: the disc is the closed unit disc of `ℂ`; edges are curves on the unit interval, loops are curves on the unit circle, run through counterclockwise; a wide edge, which has no orientation, is parametrised from its end where two oriented edges come in to its end where two go out; the set of marks is finite; no smoothness is asked of the curves.
-/
structure MarkedGraph (a b c : ℕ) where
  /-- The wide edges. -/
  wide : Fin a → C(unitInterval, ℂ)
  /-- The oriented edges, from `edge i 0` to `edge i 1`. -/
  edge : Fin b → C(unitInterval, ℂ)
  /-- The oriented loops. -/
  loop : Fin c → C(Circle, ℂ)
  /-- The marks. -/
  marks : Finset ℂ
  /-- Wide edges lie in the open disc. -/
  wide_mem_ball : ∀ k t, wide k t ∈ Metric.ball (0 : ℂ) 1
  /-- Loops lie in the open disc. -/
  loop_mem_ball : ∀ j z, loop j z ∈ Metric.ball (0 : ℂ) 1
  /-- Oriented edges lie in the open disc, except possibly for their ends. -/
  edge_mem_ball : ∀ i t, t ≠ 0 → t ≠ 1 → edge i t ∈ Metric.ball (0 : ℂ) 1
  /-- An oriented edge starts on the boundary circle or at the end `wide k 1` of a wide edge. -/
  edge_zero : ∀ i, edge i 0 ∈ Metric.sphere (0 : ℂ) 1 ∨ ∃ k, edge i 0 = wide k 1
  /-- An oriented edge ends on the boundary circle or at the end `wide k 0` of a wide edge. -/
  edge_one : ∀ i, edge i 1 ∈ Metric.sphere (0 : ℂ) 1 ∨ ∃ k, edge i 1 = wide k 0
  /-- Wide edges are injective curves, and two of them do not meet. -/
  wide_injective : ∀ k k' s t, wide k s = wide k' t → k = k' ∧ s = t
  /-- Loops are injective curves, and two of them do not meet. -/
  loop_injective : ∀ j j' z z', loop j z = loop j' z' → j = j' ∧ z = z'
  /-- Oriented edges meet themselves and each other only on wide edges. -/
  edge_injective : ∀ i i' s t, edge i s = edge i' t →
    (i = i' ∧ s = t) ∨ ∃ k t', edge i s = wide k t'
  /-- An oriented edge meets a wide edge only by ending at its end `wide k 0` or by starting at
  its end `wide k 1`. -/
  edge_eq_wide : ∀ i s k t, edge i s = wide k t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)
  /-- Loops do not meet wide edges. -/
  loop_ne_wide : ∀ j z k t, loop j z ≠ wide k t
  /-- Loops do not meet oriented edges. -/
  loop_ne_edge : ∀ j z i t, loop j z ≠ edge i t
  /-- Exactly two oriented edges end at the end `wide k 0` of a wide edge. -/
  ncard_in : ∀ k, {i | edge i 1 = wide k 0}.ncard = 2
  /-- Exactly two oriented edges start at the end `wide k 1` of a wide edge. -/
  ncard_out : ∀ k, {i | edge i 0 = wide k 1}.ncard = 2
  /-- The marks lie on the oriented edges and on the loops. -/
  marks_subset : (marks : Set ℂ) ⊆ (⋃ i, Set.range (edge i)) ∪ ⋃ j, Set.range (loop j)
  /-- Wide edges carry no marks. -/
  wide_notMem_marks : ∀ k t, wide k t ∉ marks
  /-- The ends of oriented edges on the boundary circle are marks. -/
  boundary_mem_marks : ∀ i t, edge i t ∈ Metric.sphere (0 : ℂ) 1 → edge i t ∈ marks
  /-- An oriented edge with no end on the boundary circle contains a mark. -/
  exists_mark : ∀ i, edge i 0 ∉ Metric.sphere (0 : ℂ) 1 → edge i 1 ∉ Metric.sphere (0 : ℂ) 1 →
    ∃ t, edge i t ∈ marks

namespace MarkedGraph

variable {a b c : ℕ}

/-- The set `∂Γ` of boundary points of a marked graph in a disc: the ends of its oriented edges
that lie on the boundary circle of the disc. -/
def boundary (Γ : MarkedGraph a b c) : Set ℂ :=
  {p | p ∈ Metric.sphere (0 : ℂ) 1 ∧ ∃ i, Γ.edge i 0 = p ∨ Γ.edge i 1 = p}

open Classical in
/-- The sign `s(i)` of a boundary point `i` of a marked graph in a disc: `1` if the oriented edge
at `i` is directed outward, out of the disc, that is, ends at `i`, and `-1` if it is directed
inward, that is, starts at `i`.

See more: khovanov-rozansky-matrix-factorizations-i p.48
-/
noncomputable def sign (Γ : MarkedGraph a b c) (p : Γ.boundary) : ℤ :=
  if ∃ i, Γ.edge i 1 = p then 1 else -1

/-- The subring `R′ = ℚ[xᵢ : i ∈ ∂Γ]` of the ring `R = ℚ[xᵢ : i ∈ m(Γ)]` of a marked graph `Γ`
in a disc. The ring `R` is the ring of polynomials with rational coefficients in variables `xᵢ`,
one for every mark `i` of `Γ`, and `R′` consists of the polynomials in the variables at the
boundary points of `Γ`.

See more: khovanov-rozansky-matrix-factorizations-i p.48
-/
noncomputable def boundaryRing (Γ : MarkedGraph a b c) : Subalgebra ℚ (MvPolynomial Γ.marks ℚ) :=
  MvPolynomial.supported ℚ {m | (m : ℂ) ∈ Γ.boundary}

/-- The part of degree `d` of the ring `R = ℚ[xᵢ : i ∈ m(Γ)]` of a marked graph `Γ` in a disc,
for the grading in which every variable `xᵢ` has degree `2`: the span of the monomials with `2`
times the sum of the exponents equal to `d`. The subring `R′` is graded by its intersections
with these parts.

See more: khovanov-rozansky-matrix-factorizations-i p.48
-/
noncomputable def homogeneousPart (Γ : MarkedGraph a b c) (d : ℕ) :
    Submodule ℚ (MvPolynomial Γ.marks ℚ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ => 2) d

end MarkedGraph

end KhovanovRozansky
