/-
The Tait graph data of an alternating diagram and the Nahm sum of Garoufalidis and Lê.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.Diagram.Alternating
import Canon.Diagram.Circle
import Canon.Diagram.Isthmus
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Nahm sum of an alternating diagram

The Tait graph of an alternating diagram used here has the circles of the all-`A` state as
vertices and the crossings as edges.  Its faces are the regions of the diagram that are not
bounded by these circles, and every arc of the diagram is one incidence of a vertex with a face.
A vertex and a face thus carry a multiplicity, and these data give a lattice, a quadratic and a
linear form and a sum of `q`-series.

## Implementation notes

A dart names a corner as for `Diagram.PD.nextCorner`.  In an alternating diagram the corners
named by over darts lie in the regions bounded by the all-`A` circles and those named by under
darts in the remaining regions; the walk around a region keeps this label.  Each arc has exactly
one under dart, which therefore stands for an incidence.
-/

namespace PowerSeries

/-- The infinite product `(x; q)_∞ = ∏_{i ≥ 0} (1 - x q ^ i)` for a power series `x` in `q`:
the coefficient of `q ^ d` is that of the partial product over `i ≤ d`, which no later factor
changes.

See more: garoufalidis-le-nahm-sums p.7
Convention: `x` is a power series in `q` over a commutative ring, so that the product converges coefficientwise; the Nahm sum uses the value `(q)_∞` at `x = q`. -/
noncomputable def qPochhammerInfty {R : Type*} [CommRing R] (x : PowerSeries R) : PowerSeries R :=
  mk fun d => coeff d (∏ i ∈ Finset.range (d + 1), (1 - x * X ^ i))

/-- At `x = q` the partial product up to `q ^ d` already has the coefficient of `q ^ d`. -/
theorem coeff_qPochhammerInfty_X (d : ℕ) :
    coeff d (qPochhammerInfty (X : PowerSeries ℤ)) = coeff d (qPochhammerSelf X d) := by
  have e : ∀ n, ∏ i ∈ Finset.range n, (1 - X * X ^ i : PowerSeries ℤ) = qPochhammerSelf X n := by
    intro n
    induction n with
    | zero => simp [qPochhammerSelf]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, qPochhammerSelf, qPochhammerSelf,
        Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), pow_succ']
  rw [qPochhammerInfty, coeff_mk, e, qPochhammerSelf,
    Finset.prod_Icc_succ_top (Nat.le_add_left 1 d), mul_sub, mul_one, map_sub,
    coeff_mul_X_pow', if_neg (by omega), sub_zero]
  rfl

end PowerSeries

namespace Diagram

namespace PD

/-- The incidences between the vertices and the faces of the Tait graph of an alternating
diagram: the arcs, each given by its under dart. -/
abbrev TaitIncidence (D : PD) : Type := {d : D.Dart // D.isOver d = false}

/-- Two incidences border one face when one closed walk around a region passes through both of
their corners. -/
def taitFaceSetoid (D : PD) : Setoid D.TaitIncidence :=
  (Equiv.Perm.SameCycle.setoid D.nextCorner).comap Subtype.val

/-- The faces of the Tait graph whose vertices are the circles of the all-`A` state, for an
alternating diagram: the regions of the diagram other than those bounded by these circles, given
by the walks around their boundaries, which are the walks through the corners named by under
darts.

See more: garoufalidis-le-nahm-sums p.6
Convention: intended for connected alternating diagrams with a crossing, where these are exactly the A-vertices of the source's dual graph; for other diagrams the same expression is used and not interpreted. -/
def TaitFace (D : PD) : Type := Quotient D.taitFaceSetoid

instance instDecidableRelTaitFaceSetoid (D : PD) : DecidableRel D.taitFaceSetoid.r :=
  fun a b => inferInstanceAs (Decidable (D.nextCorner.SameCycle a.1 b.1))

instance instFintypeTaitFace (D : PD) : Fintype D.TaitFace :=
  inferInstanceAs (Fintype (Quotient D.taitFaceSetoid))

instance instDecidableEqTaitFace (D : PD) : DecidableEq D.TaitFace :=
  inferInstanceAs (DecidableEq (Quotient D.taitFaceSetoid))

/-- The vertex of an incidence: the circle of the all-`A` state through the arc. -/
def incidenceVertex (D : PD) (e : D.TaitIncidence) : D.Circle fun _ => false :=
  D.dartCircle (fun _ => false) e.1

/-- The face of an incidence: the face bordered by the arc. -/
def incidenceFace (D : PD) (e : D.TaitIncidence) : D.TaitFace :=
  Quotient.mk D.taitFaceSetoid e

/-- The number `m(v, p)` of incidences of the vertex `v` with the face `p`.  A corner of the face
`p` at the vertex `v` of the Tait graph is an arc of the diagram between the region of `v` and
that of `p`, so this is the number of these corners. -/
def incidenceMult (D : PD) (v : D.Circle fun _ : Fin D.numCrossings => false) (p : D.TaitFace) : ℕ :=
  (Finset.univ.filter fun e => D.incidenceVertex e = v ∧ D.incidenceFace e = p).card

/-- The number of incidences that involve a vertex or a face. -/
def incidenceDegree (D : PD) : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℕ
  | Sum.inl v => (Finset.univ.filter fun e => D.incidenceVertex e = v).card
  | Sum.inr p => (Finset.univ.filter fun e => D.incidenceFace e = p).card

/-- The set `Λ` of the admissible integer labellings of the vertices and faces for a chosen face
`p₀`: the label of `p₀` is `0`, and the labels of an incident vertex and face have a sum that is
not negative.

See more: garoufalidis-le-nahm-sums p.6
Convention: the source's A-vertices are the faces and its B-vertices the circles of the all-`A` state; `p₀` is its chosen A-vertex. -/
def nahmLattice (D : PD) (p₀ : D.TaitFace) :
    Set ((D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) :=
  {l | l (Sum.inr p₀) = 0 ∧
    ∀ v p, 0 < D.incidenceMult v p → 0 ≤ l (Sum.inl v) + l (Sum.inr p)}

/-- The quadratic form `A(λ) = 2 Q(λ)`: the sum of `deg(u) * λ(u) ^ 2` over vertices and faces,
plus `2 * m(v, p) * λ(v) * λ(p)` over vertices `v` and faces `p`, minus `(λ(v) - λ(w)) ^ 2` over
the edges `{v, w}` of the Tait graph, one for each crossing, joining the circles through the two
arcs of its `A`-smoothing.

See more: garoufalidis-le-nahm-sums p.7
See more: garoufalidis-le-nahm-sums p.6
Convention: the value is the integer `2 Q(λ)`, and the source's Laplacian is adjacency minus degree. -/
def nahmA (D : PD) (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) : ℤ :=
  (∑ u, (D.incidenceDegree u : ℤ) * l u ^ 2) +
    2 * (∑ v, ∑ p, (D.incidenceMult v p : ℤ) * l (Sum.inl v) * l (Sum.inr p)) -
    ∑ c : D.Crossing, (l (Sum.inl (D.dartCircle (fun _ => false) (c, 0))) -
      l (Sum.inl (D.dartCircle (fun _ => false) (c, 2)))) ^ 2

/-- Twice the linear form `B(λ) = L(λ)`: the form `B` is `1` on every vertex and `deg(p) / 2 - 1`
on every face `p`.

See more: garoufalidis-le-nahm-sums p.7
Convention: the value is `2 B(λ)`, so that it is an integer. -/
def nahmTwiceB (D : PD) (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) : ℤ :=
  2 * (∑ v, l (Sum.inl v)) +
    ∑ p, ((D.incidenceDegree (Sum.inr p) : ℤ) - 2) * l (Sum.inr p)

/-- The exponent `A(λ) / 2 + B(λ)` of a term; the division is exact when this number is an
integer. -/
def nahmExponent (D : PD) (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) : ℤ :=
  (D.nahmA l + D.nahmTwiceB l) / 2

/-- The product `∏ ((q; q)_{λ(v) + λ(p)}) ^ (-m(v, p))` over vertices `v` and faces `p`, a power
series in `q`. -/
noncomputable def nahmDenominatorInv (D : PD)
    (l : (D.Circle fun _ : Fin D.numCrossings => false) ⊕ D.TaitFace → ℤ) : PowerSeries ℤ :=
  ∏ v, ∏ p, PowerSeries.invOfUnit
    (qPochhammerSelf (PowerSeries.X : PowerSeries ℤ) (l (Sum.inl v) + l (Sum.inr p)).toNat) 1 ^
      D.incidenceMult v p

open Classical in
/-- The coefficient of `q ^ d` in the product of `(q; q)_∞ ^ c` with the Nahm sum
`∑_{λ ∈ Λ} (-1) ^ (2 B(λ)) q ^ (A(λ) / 2 + B(λ)) / ∏ ((q; q)_{λ(v) + λ(p)}) ^ m(v, p)`
of a diagram with `c` crossings and a chosen face `p₀`, computed term by term: the sum over the
labellings in `Λ` of exponent at most `d` of their contributions.

See more: garoufalidis-le-nahm-sums p.7
Convention: the factor `(q; q)_∞ ^ c` is multiplied into each term; the value is meant for sums with integer exponents that are regular, so that only finitely many labellings contribute, and it is `0` when infinitely many do. -/
noncomputable def nahmSumCoeff (D : PD) (p₀ : D.TaitFace) (d : ℤ) : ℤ :=
  ∑ᶠ (l) (_ : l ∈ D.nahmLattice p₀),
    if D.nahmExponent l ≤ d then
      (((-1 : ℤˣ) ^ D.nahmTwiceB l : ℤˣ) : ℤ) *
        PowerSeries.coeff (d - D.nahmExponent l).toNat
          (PowerSeries.qPochhammerInfty PowerSeries.X ^ D.numCrossings * D.nahmDenominatorInv l)
    else 0

end PD

end Diagram
