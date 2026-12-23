/-
The coloured vertex sum of a planar diagram code.
-/
import Canon.Algebra.BigOperators.QPochhammer
import Canon.Diagram.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The coloured vertex sum of a diagram code

A state of colour `N` assigns to every dart `d` a number `m d ≤ N`, the number of strands of the
band that leave the crossing at `d`; the two ends of an arc carry `m` and `N - m`, and the four
numbers at a crossing add up to `2 N`.  With `U c` the sum of `m` over the two under darts of a
crossing, `k = U c - N` is not negative.  Write `B d` for the dart joined to `d` by the
`B`-smoothing.  In a ring with units `η`, `A` with `η ^ 4 = -A ^ 2` and `q = A ^ (-4)` the weight
of a state is

`A ^ (c N² - 2 R) * η ^ (2 K + ∑ d, τ d * m d) *
  ∏_{under d} ((q)_{m d} / (q)_{N - m d}) / ∏_c (q)_k`

where `R` is the sum over under darts of `(N - m d) * m (B d)`, `K` the sum of the numbers `k`,
and `τ` a turning of the arcs in quarter turns.  This product is the product over the crossings
of `[N; k, r₀, r₂] [N; k, r₁, r₃] (q)_k` divided by that of `[N; m]` over the arcs.  For `N = 1`
it is the six-vertex model of the Kauffman bracket.

## Main definitions

* `Diagram.PD.cornerTurn`, `Diagram.PD.turnWeight`, `Diagram.PD.IsStateTurning`: the turns at the
  corners of a state, and turnings for which every directed circle of every state turns once.
* `Diagram.PD.vertexStates`, `Diagram.PD.cornerForm`, `Diagram.PD.transferSum`: states and the
  two forms in their weights.
* `Diagram.PD.vertexSeries`, `Diagram.PD.vertexWeight`, `Diagram.PD.vertexSum`: the weights and
  their sum.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable (D : PD)

/-- The quarter turn of a strand that arrives at the dart `e` and follows the smoothing of the
state `s`: `-1` to the right, to the dart `e + 1`, and `1` to the left, to the dart `e - 1`. -/
def cornerTurn (s : D.State) (e : D.Dart) : ℤ :=
  if D.isOver e = s e.1 then -1 else 1

/-- The turning of the step that leaves at the dart `d`, follows the arc and then the smoothing
of the state `s`. -/
def turnWeight (τ : D.Dart → ℤ) (s : D.State) (d : D.Dart) : ℤ :=
  τ d + D.cornerTurn s (D.edge d)

/-- The turning of the directed circle of a state through the dart `d`, which leaves at `d`. -/
def circleTurn (τ : D.Dart → ℤ) (s : D.State) (d : D.Dart) : ℤ :=
  ∑ e with (D.smoothPerm s * D.edgePerm).SameCycle d e, D.turnWeight τ s e

/-- An odd function on the arcs is a state turning when every directed circle of every state
turns once around, by four quarter turns to the left or to the right. -/
def IsStateTurning (τ : D.Dart → ℤ) : Prop :=
  (∀ d, τ (D.edge d) = -τ d) ∧ ∀ s d, D.circleTurn τ s d = 4 ∨ D.circleTurn τ s d = -4

/-- The darts of the undercrossing strands. -/
def underDarts : Finset D.Dart :=
  univ.filter fun d => D.isOver d = false

/-- The sum of a function over the two under darts of a crossing. -/
def underSum {M : Type*} [AddCommMonoid M] (f : D.Dart → M) (c : D.Crossing) : M :=
  ∑ i : ZMod 4, if D.isOver (c, i) = false then f (c, i) else 0

/-- The dart joined to `d` by the `B`-smoothing. -/
def bPartner (d : D.Dart) : D.Dart :=
  D.smooth (fun _ => true) d

/-- The states of colour `N`: out counts in `[0, N]` that are complementary along the arcs, add up
to `2 N` at every crossing and to at least `N` on its two under darts. -/
def vertexStates (N : ℕ) : Finset (D.Dart → ℕ) :=
  (Fintype.piFinset fun _ : D.Dart => range (N + 1)).filter fun m =>
    (∀ d, m d + m (D.edge d) = N) ∧ (∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N) ∧
      ∀ c, N ≤ D.underSum m c

/-- The bilinear form of the weight: the sum over the under darts `d` of the number of strands
arriving at `d` times the number leaving at its partner in the `B`-smoothing. -/
def cornerForm (N : ℤ) (m : D.Dart → ℤ) : ℤ :=
  ∑ d ∈ D.underDarts, (N - m d) * m (D.bPartner d)

/-- The sum over the crossings of the transfers `k`. -/
def transferSum (N : ℤ) (m : D.Dart → ℤ) : ℤ :=
  ∑ c, (D.underSum m c - N)

/-- The exponent of `A` in the weight of a state. -/
def weightAExponent (N : ℤ) (m : D.Dart → ℤ) : ℤ :=
  D.numCrossings * N ^ 2 - 2 * D.cornerForm N m

/-- The exponent of `η` in the weight of a state. -/
def weightTurnExponent (τ : D.Dart → ℤ) (N : ℤ) (m : D.Dart → ℤ) : ℤ :=
  2 * D.transferSum N m + ∑ d, τ d * m d

/-- The `q`-series of the weight of a state, with constant coefficient `1`. -/
noncomputable def vertexSeries (N : ℕ) (m : D.Dart → ℕ) : PowerSeries ℤ :=
  (∏ d ∈ D.underDarts,
      qPochhammerSelf X (m d) * invOfUnit (qPochhammerSelf X (N - m d)) 1) *
    ∏ c, invOfUnit (qPochhammerSelf X (D.underSum m c - N)) 1

variable {R : Type*} [CommRing R]

/-- The weight of a state, in a ring with units `η` and `A` and with a homomorphism `φ` from the
power series in `q`. -/
noncomputable def vertexWeight (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (τ : D.Dart → ℤ) (N : ℕ)
    (m : D.Dart → ℕ) : R :=
  ((A ^ D.weightAExponent N (fun d => (m d : ℤ)) *
      η ^ D.weightTurnExponent τ N (fun d => (m d : ℤ)) : Rˣ) : R) *
    φ (D.vertexSeries N m)

/-- The value of a component without crossings in the colour `N`. -/
def loopWeight (η : Rˣ) (N : ℕ) : R :=
  ∑ j ∈ range (N + 1), ((η ^ (4 * (2 * (j : ℤ) - N)) : Rˣ) : R)

/-- **The coloured vertex sum** of colour `N`: the sum of the weights of the states, times the
values of the components without crossings. -/
noncomputable def vertexSum (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (τ : D.Dart → ℤ) (N : ℕ) : R :=
  (∑ m ∈ D.vertexStates N, D.vertexWeight η A φ τ N m) * loopWeight η N ^ D.loops

/-! ### Elementary properties -/

/-- `(q)_n` has constant coefficient `1`. -/
theorem constantCoeff_qPochhammerSelf_X (n : ℕ) :
    constantCoeff (qPochhammerSelf (X : PowerSeries ℤ) n) = 1 := by
  rw [qPochhammerSelf, map_prod]
  refine prod_eq_one fun i hi => ?_
  have hi' : i ≠ 0 := by
    have := (mem_Icc.1 hi).1
    omega
  simp [hi']

/-- `(q)_n` times the series that inverts it is `1`. -/
theorem qPochhammerSelf_X_mul_invOfUnit (n : ℕ) :
    qPochhammerSelf (X : PowerSeries ℤ) n * invOfUnit (qPochhammerSelf X n) 1 = 1 :=
  mul_invOfUnit _ _ (by simp [constantCoeff_qPochhammerSelf_X])

/-- The series of a weight has constant coefficient `1`. -/
theorem constantCoeff_vertexSeries (N : ℕ) (m : D.Dart → ℕ) :
    constantCoeff (D.vertexSeries N m) = 1 := by
  simp [vertexSeries, constantCoeff_qPochhammerSelf_X]

/-- The conditions on the states of colour `N`. -/
theorem mem_vertexStates {N : ℕ} {m : D.Dart → ℕ} :
    m ∈ D.vertexStates N ↔ (∀ d, m d + m (D.edge d) = N) ∧
      (∀ c, ∑ i : ZMod 4, m (c, i) = 2 * N) ∧ ∀ c, N ≤ D.underSum m c := by
  simp only [vertexStates, mem_filter, Fintype.mem_piFinset, mem_range]
  exact ⟨And.right, fun h => ⟨fun d => by have := h.1 d; omega, h⟩⟩

/-- The sum over the under darts is the sum over the crossings of the sums over their two under
darts. -/
theorem sum_underDarts {M : Type*} [AddCommMonoid M] (f : D.Dart → M) :
    ∑ d ∈ D.underDarts, f d = ∑ c, D.underSum f c := by
  simp [underDarts, underSum, Finset.sum_filter, Fintype.sum_prod_type]

/-- The sum over the under darts of a crossing commutes with the cast to the integers. -/
theorem cast_underSum (m : D.Dart → ℕ) (c : D.Crossing) :
    ((D.underSum m c : ℕ) : ℤ) = D.underSum (fun d => (m d : ℤ)) c := by
  simp [underSum, apply_ite (fun x : ℕ => (x : ℤ))]

end PD

end Diagram
