/-
The braid index of an oriented link.
-/
import Canon.Braid.Closure
import Mathlib.Order.Lattice.Nat

/-!
# Braid index

Every oriented link is the closure of a braid.  Its braid index is the least number of strands of
such a braid.

## Main definitions

* `Knot.braidIndex L`: the braid index of the oriented link `L` in `ℝ³`.
-/

namespace Knot

open scoped Manifold

/-- The braid index `b(L)` of an oriented link `L` in `ℝ³`: the least number `n` for which some
braid in the braid group on `n` strands has a closure isotopic to `L` as an oriented link
(`Braid.IsClosure`).

A closure has at most as many components as its braid has strands, so for a link with at least
one component `n ≥ 1` holds automatically; for the empty link, which is the closure of the braid
on no strands, the value is `0`.

See more: birman-brendle-braids-survey p.17
See more: ldh-homfly-polynomial-links p.2
Convention: links are parametrized links in ℝ³ up to isotopy, oriented by their parametrizations; the empty link has index 0; by Alexander's theorem some braid always has the link as closure, so the value 0 of an empty infimum never occurs. -/
noncomputable def braidIndex {m : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : ℕ :=
  sInf {n : ℕ | ∃ β : Braid.BraidGroup n, Braid.IsClosure β L}

end Knot
