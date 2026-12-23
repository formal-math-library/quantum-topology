import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Fin.Basic

/-!
# Chains with two ends in a finite linear order

A simplex of the differential graded nerve has one component for every chain `i < c 0 < ⋯ < j`
of vertices.  Restriction along a monotone map turns such a chain into one that may repeat
entries, so both the weakly and the strictly increasing chains are needed.

## Main definitions

* `InfinityCat.DGNerve.IsChain`: the two ends and the interior entries increase weakly.
* `InfinityCat.DGNerve.IsStrictChain`: they increase strictly.
-/

namespace InfinityCat

namespace DGNerve

/-- The tuple `i, c 0, …, c (m-1), j` is weakly increasing. -/
structure IsChain {n m : ℕ} (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1)) : Prop where
  le : i ≤ j
  mono : Monotone c
  left_le : ∀ t, i ≤ c t
  le_right : ∀ t, c t ≤ j

/-- The tuple `i, c 0, …, c (m-1), j` is strictly increasing. -/
structure IsStrictChain {n m : ℕ} (i j : Fin (n + 1)) (c : Fin m → Fin (n + 1)) : Prop where
  lt : i < j
  strictMono : StrictMono c
  left_lt : ∀ t, i < c t
  lt_right : ∀ t, c t < j

end DGNerve

end InfinityCat
