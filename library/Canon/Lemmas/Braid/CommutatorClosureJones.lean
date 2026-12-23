/-
The Jones polynomial of the short-circuit closure of the commutator of two full twists.
-/
import Canon.Lemmas.Braid.CommutatorClosure
import Canon.Lemmas.LinkPoly.JonesTableNat

/-!
# The Jones polynomial of the closure of the commutator of two full twists

The diagram `Braid.CommutatorClosure.diagram` of the short-circuit closure of the commutator
`[σ_0 ^ 2, σ_1 ^ 2]` has eight crossings and `256` states. Their numbers of `B`-smoothings and of
circles give its Jones polynomial
`-t ^ (-3) + 2 t ^ (-2) - 2 t ^ (-1) + 3 - 2 t + 2 t ^ 2 - t ^ 3`, the Jones polynomial of the
knot `6_3`.

## Main results

* `Braid.CommutatorClosure.jones_diagram`: the Jones polynomial of the diagram, for every
  orientation.
-/

namespace Braid

namespace CommutatorClosure

open Diagram LinkPoly LaurentPolynomial

/-- The arcs of the diagram of the closure of the commutator: the entry `4 c + i` is the dart
joined to the dart `(c, i)`. -/
def arcs : List (ℕ × ℕ) :=
  [(1, 3), (2, 3), (7, 0), (1, 0), (0, 3), (4, 2), (2, 0), (0, 0), (1, 2), (3, 2), (3, 1), (0, 1),
    (6, 3), (2, 2), (2, 1), (4, 1), (5, 3), (3, 3), (1, 1), (5, 0), (4, 3), (7, 3), (6, 0), (4, 0),
    (5, 2), (7, 2), (7, 1), (3, 0), (0, 2), (6, 2), (6, 1), (5, 1)]

/-- The directions of the darts of the diagram of the closure of the commutator: the entry
`4 c + i` tells whether the curve leaves the crossing `c` at the dart `(c, i)`. -/
def outs : List Bool :=
  [true, true, false, false, true, true, false, false, true, true, false, false, true, true, false,
    false, true, true, false, false, true, true, false, false, true, true, false, false, true,
    true, false, false]

/-- The states of the diagram of the closure of the commutator: their pairs (number of
`B`-smoothings, number of circles). -/
def states : List (ℕ × ℕ) :=
  [(0, 3), (1, 2), (1, 2), (2, 3), (1, 2), (2, 1), (2, 1), (3, 2), (1, 2), (2, 1), (2, 1), (3, 2),
    (2, 3), (3, 2), (3, 2), (4, 1), (1, 4), (2, 3), (2, 3), (3, 4), (2, 3), (3, 2), (3, 2), (4, 3),
    (2, 3), (3, 2), (3, 2), (4, 3), (3, 4), (4, 3), (4, 3), (5, 2), (1, 4), (2, 3), (2, 3), (3, 4),
    (2, 3), (3, 2), (3, 2), (4, 3), (2, 3), (3, 2), (3, 2), (4, 3), (3, 4), (4, 3), (4, 3), (5, 2),
    (2, 5), (3, 4), (3, 4), (4, 5), (3, 4), (4, 3), (4, 3), (5, 4), (3, 4), (4, 3), (4, 3), (5, 4),
    (4, 5), (5, 4), (5, 4), (6, 3), (1, 4), (2, 3), (2, 3), (3, 4), (2, 3), (3, 2), (3, 2), (4, 3),
    (2, 3), (3, 2), (3, 2), (4, 3), (3, 2), (4, 1), (4, 1), (5, 2), (2, 3), (3, 2), (3, 2), (4, 3),
    (3, 2), (4, 1), (4, 1), (5, 2), (3, 2), (4, 1), (4, 1), (5, 2), (4, 3), (5, 2), (5, 2), (6, 1),
    (2, 3), (3, 2), (3, 2), (4, 3), (3, 2), (4, 1), (4, 1), (5, 2), (3, 2), (4, 1), (4, 1), (5, 2),
    (4, 3), (5, 2), (5, 2), (6, 1), (3, 4), (4, 3), (4, 3), (5, 4), (4, 3), (5, 2), (5, 2), (6, 3),
    (4, 3), (5, 2), (5, 2), (6, 3), (5, 4), (6, 3), (6, 3), (7, 2), (1, 4), (2, 3), (2, 3), (3, 4),
    (2, 3), (3, 2), (3, 2), (4, 3), (2, 3), (3, 2), (3, 2), (4, 3), (3, 2), (4, 1), (4, 1), (5, 2),
    (2, 3), (3, 2), (3, 2), (4, 3), (3, 2), (4, 1), (4, 1), (5, 2), (3, 2), (4, 1), (4, 1), (5, 2),
    (4, 3), (5, 2), (5, 2), (6, 1), (2, 3), (3, 2), (3, 2), (4, 3), (3, 2), (4, 1), (4, 1), (5, 2),
    (3, 2), (4, 1), (4, 1), (5, 2), (4, 3), (5, 2), (5, 2), (6, 1), (3, 4), (4, 3), (4, 3), (5, 4),
    (4, 3), (5, 2), (5, 2), (6, 3), (4, 3), (5, 2), (5, 2), (6, 3), (5, 4), (6, 3), (6, 3), (7, 2),
    (2, 5), (3, 4), (3, 4), (4, 5), (3, 4), (4, 3), (4, 3), (5, 4), (3, 4), (4, 3), (4, 3), (5, 4),
    (4, 3), (5, 2), (5, 2), (6, 3), (3, 4), (4, 3), (4, 3), (5, 4), (4, 3), (5, 2), (5, 2), (6, 3),
    (4, 3), (5, 2), (5, 2), (6, 3), (5, 4), (6, 3), (6, 3), (7, 2), (3, 4), (4, 3), (4, 3), (5, 4),
    (4, 3), (5, 2), (5, 2), (6, 3), (4, 3), (5, 2), (5, 2), (6, 3), (5, 4), (6, 3), (6, 3), (7, 2),
    (4, 5), (5, 4), (5, 4), (6, 5), (5, 4), (6, 3), (6, 3), (7, 4), (5, 4), (6, 3), (6, 3), (7, 4),
    (6, 5), (7, 4), (7, 4), (8, 3)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The Jones polynomial of the diagram of the closure of the commutator, with its denominators
cleared, as the sum over the `256` states of the diagram. -/
theorem pow_mul_jones_diagram (o : diagram.Orientation) :
    (T 1 : ℤ[T;T⁻¹]) ^ (2 * 4 + 4) * jones diagram o = (-1) ^ 8 * T 1 ^ 4 *
      (states.map fun q =>
        (T 1 : ℤ[T;T⁻¹]) ^ (q.1 + (4 - (q.2 - 1))) * (-T 1 ^ 2 - 1) ^ (q.2 - 1)).sum :=
  pow_mul_jones_of_natTables diagram arcs outs (n := 8) (p := 4) (m := 4)
    (C := 4) (L := states) (by decide +kernel) (by decide +kernel) o

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- The sum over the states of the diagram of the closure of the commutator, as a polynomial. -/
theorem sum_states {R : Type*} [CommRing R] (x : R) :
    (-1) ^ 8 * x ^ 4 * (states.map
      fun q : ℕ × ℕ => x ^ (q.1 + (4 - (q.2 - 1))) * (-x ^ 2 - 1) ^ (q.2 - 1)).sum =
      -x ^ 6 + 2 * x ^ 8 - 2 * x ^ 10 + 3 * x ^ 12 - 2 * x ^ 14 + 2 * x ^ 16 - x ^ 18 := by
  simp only [states, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The Jones polynomial of the closure of the commutator of two full twists**, from the
diagram with eight crossings: `-t ^ (-3) + 2 t ^ (-2) - 2 t ^ (-1) + 3 - 2 t + 2 t ^ 2 - t ^ 3`,
for every orientation of the diagram. The variable of the Laurent polynomial is `t ^ (1 / 2)`. -/
theorem jones_diagram (o : diagram.Orientation) :
    jones diagram o = -T (-6) + 2 * T (-4) - 2 * T (-2) + 3 - 2 * T 2 + 2 * T 4 - T 6 := by
  refine (IsUnit.pow (2 * 4 + 4) (isUnit_T (R := ℤ) 1)).mul_left_cancel
    ((pow_mul_jones_diagram o).trans ?_)
  rw [sum_states]
  simp only [T_pow, mul_add, mul_sub, mul_neg, mul_left_comm _ (2 : ℤ[T;T⁻¹]), ← T_add]
  norm_num

end CommutatorClosure

end Braid
