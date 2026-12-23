/-
Configuration space integrals of uni-trivalent graphs on a knot.
-/
import Canon.Jacobi.TangleDiagram
import Canon.Manifold.SolidAngle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Configuration space integrals of Jacobi diagrams on a knot

Let `γ` be a knot in `ℝ³`, a closed curve of period `2π`, and `D` a uni-trivalent graph with
trivalent vertices `Fin t` and univalent vertices `Fin s`, the latter lying on the circle in
their natural cyclic order.  A configuration gives a parameter on the circle to each univalent
vertex, in this cyclic order, and a point of space to each trivalent vertex, the points of all
the vertices being distinct.  Each edge gives a direction, and the product of the pull-backs of
the normalised area form by the directions is a form of top degree.

The configurations are oriented as by Bott and Taubes: the coordinates `u l` and `y v i` stand
for the half-edges `l` and `(v, i)`, and the half-edges are listed edge by edge, each tail before
its head.  Reversing an edge changes two signs, so the choice of tails does not matter.

## Main definitions

* `Jacobi.Diagram.edgeTails`: one half of each edge.
* `Jacobi.Diagram.directionFormValue`: the value of the product of the direction forms on a list
  of tangent vectors indexed by the half-edges.
* `Jacobi.Diagram.knotConfigurationDomain`: the configurations of `D` on the knot.
* `Jacobi.Diagram.knotConfigurationDensity`: the pulled-back form in the coordinates `(u, y)`.
* `Jacobi.Diagram.IsLoopFree`: the graphs without small loop.
* `Jacobi.Diagram.IsEdgeDirection`: the choices of a direction for every edge.
* `Jacobi.Diagram.reverseVertex`: the reversal of the orientation of a vertex.
* `Jacobi.Diagram.knotConfigurationIntegral`: the number `I(K; Γ)`.
-/

open MeasureTheory

noncomputable section

namespace Jacobi.Diagram

variable {t s : ℕ}

/-- A uni-trivalent graph has no small loop: no edge has both its ends at the same vertex.

See more: ohtsuki-problems-invariants p.58
Convention: the ends of an edge are the vertices of its two half-edges; several edges between two vertices are allowed. -/
def IsLoopFree {V L : Type*} (D : Diagram V L) : Prop :=
  ∀ h, vertexOf (D.pair h) ≠ vertexOf h

/-- A choice of a direction for every edge, given by the tails: `T` contains exactly one of the
two half-edges of each edge, and the edge goes from the vertex of this one to that of the other.

See more: ohtsuki-problems-invariants p.58
Convention: directions are given by the set of the tails; the two edges between one pair of vertices, or the ends of a loop, are told apart by their half-edges. -/
def IsEdgeDirection {V L : Type*} (D : Diagram V L) (T : Finset (HalfEdge V L)) : Prop :=
  ∀ h, h ∈ T ↔ D.pair h ∉ T

/-- The diagram `θ` on the circle with one chord. -/
def singleChord : Diagram (Fin 0) (Fin 2) where
  pair := Equiv.swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := Equiv.swap_apply_self _ _
  pair_ne := by
    rintro (⟨v, _⟩ | l)
    · exact v.elim0
    · fin_cases l <;> simp

/-- The graph with the orientation of the trivalent vertex `v` reversed: two of the three
half-edges at `v` exchange their names, and the edges stay.

See more: ohtsuki-problems-invariants p.58
Convention: an orientation is the cyclic order of the slots `0, 1, 2`; the slots exchanged are `1` and `2`. -/
def reverseVertex {V L : Type*} [DecidableEq V] [DecidableEq L] (D : Diagram V L) (v : V) :
    Diagram V L :=
  D.conj (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)))

/-- Every trivalent vertex lies in a component with a univalent vertex. -/
def IsLegLinked {V L : Type*} (D : Diagram V L) : Prop :=
  ∀ v : V, ∃ l : L, D.Linked (Sum.inl v) (Sum.inr l)

/-- The half-edges numbered: the slots vertex by vertex, then the legs. -/
def halfEdgeIndex : HalfEdge (Fin t) (Fin s) ≃ Fin (t * 3 + s) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin s))).trans finSumFinEquiv

/-- The chosen tails: of the two halves of an edge, the one with the smaller number. -/
def edgeTails (D : Diagram (Fin t) (Fin s)) : Finset (HalfEdge (Fin t) (Fin s)) :=
  Finset.univ.filter fun h => halfEdgeIndex h < halfEdgeIndex (D.pair h)

/-- The value, at the positions `p` of the vertices, of the product over the edges of the
pull-backs of the normalised area form of the sphere by the directions from tail to head, on
the tangent vectors `w a` listed by the half-edges `a` edge by edge, tail before head: the sum
over the permutations of the half-edges, with their signs, of the products over the edges of
the solid angle form at the difference of the two ends, divided by `2` to the number of edges. -/
def directionFormValue (D : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
    (p : Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ * ∑ σ : Equiv.Perm (HalfEdge (Fin t) (Fin s)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T,
      Manifold.solidAngleForm (p (vertexOf (D.pair h)) - p (vertexOf h))
        ![w (σ h) (vertexOf (D.pair h)) - w (σ h) (vertexOf h),
          w (σ (D.pair h)) (vertexOf (D.pair h)) - w (σ (D.pair h)) (vertexOf h)]

/-- The points of the vertices in a configuration `(u, y)` on the curve `γ`. -/
def knotPosition (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim c.2 fun l => γ (c.1 l)

/-- The coordinate vector of a half-edge, as velocities of the vertices: the leg `l` moves with
velocity `γ' (u l)`, and the slot `(v, i)` moves the vertex `v` with the `i`-th basis vector. -/
def knotCoordinateVector (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun a => Pi.single (Sum.inl a.1) (EuclideanSpace.single a.2 1))
    fun l => Pi.single (Sum.inr l) (deriv γ (c.1 l))

/-- The space `C(K; Γ)` of configurations of a diagram on a knot, given as a closed curve `γ` of
period `2π`: parameters of the legs in `[0, 2π)` whose increasing order is a rotation of
`0, …, s - 1`, and points of the trivalent vertices, all the points of the vertices being
distinct.

See more: ohtsuki-problems-invariants p.58
Convention: a point of the circle is its parameter in `[0, 2π)`; the univalent vertices are `Fin s` in natural cyclic order. -/
def knotConfigurationDomain (_D : Diagram (Fin t) (Fin s)) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :=
  {c | (∀ l, c.1 l ∈ Set.Ico 0 (2 * Real.pi)) ∧
    (∃ r : List (Fin s), r.IsRotated (List.finRange s) ∧ r.Pairwise fun a b => c.1 a < c.1 b) ∧
    Function.Injective (knotPosition γ c)}

/-- The form `Ψ*(∧_E ω)` on `C(K; Γ)` in the coordinates `(u, y)`: `ω` is the rotation-invariant
area form of total mass one, `Ψ` gives every edge the direction from its tail, the element of `T`,
to its head, and the coordinates are ordered as their half-edges are listed edge by edge, tail
first.

See more: ohtsuki-problems-invariants p.58
Convention: meant for a set `T` with one half of every edge and for configurations of distinct points; where two ends of an edge meet, the factor of the edge is zero. -/
def knotConfigurationDensity (D : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) : ℝ :=
  D.directionFormValue T (knotPosition γ c) (knotCoordinateVector γ c)

/-- The **configuration space integral** `I(K; Γ)` of a uni-trivalent graph `Γ` on a knot `K`,
given as a closed curve `γ` of period `2π`: the integral, over the open set `C(K; Γ)` of the
configurations of distinct points of the vertices, the univalent ones on the knot in their
cyclic order, of the pull-back by the directions of the edges of the product of the rotation
invariant area forms of total mass one.

`C(K; Γ)` lies in `(S¹)^U × (ℝ³)^T`, whose coordinates correspond to the half-edges, the three
coordinates of a trivalent vertex in the cyclic order of its slots; listing the half-edges edge
by edge, tail first, orients it.  The value then changes sign with the orientation of a vertex
and does not depend on the directions of the edges or on the names of the vertices.

See more: ohtsuki-problems-invariants p.58
Convention: the legs are `Fin s` in cyclic order on `ℝ/2πℤ`, cut at `0`; the halves of an edge are ordered by number; the integral is read as zero where it does not converge absolutely, which by Bott and Taubes does not happen for knots and graphs without small loop. -/
def knotConfigurationIntegral (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ c in D.knotConfigurationDomain γ, D.knotConfigurationDensity D.edgeTails γ c

end Jacobi.Diagram
