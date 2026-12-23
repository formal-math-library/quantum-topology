/-
The number of arcs of a sequence of objects.
-/
import Canon.ChainFactorization.CalabiYau.Extended

/-!
# The number of arcs

A sequence of objects has one arc less than it has members.

* `ChainFactorization.length_arcs`.
-/

universe u

namespace ChainFactorization

variable {Λ : Type u}

theorem length_arcs (L : List Λ) : (arcs L).length = L.length - 1 := by
  rw [arcs, List.length_zip, List.length_tail]
  omega

end ChainFactorization
