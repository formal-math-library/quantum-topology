/-
A braid that closes to a knot permutes its strands in one cycle.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# The permutation of a braid that closes to a knot

## Main results

* `Braid.IsClosure.sameCycle_toPerm`: the permutation of a braid that closes to a knot is one cycle.
-/

open scoped Manifold

namespace Braid

/-- The permutation of a braid whose closure is a knot is one cycle. -/
theorem IsClosure.sameCycle_toPerm {N : ℕ} {b : BraidGroup N}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hb : IsClosure b K) (i j : Fin N) : (BraidGroup.toPerm N b).SameCycle i j := by
  have hsub := (Nat.card_eq_one_iff_unique.1 hb.card_eq).1
  exact Quotient.exact (s := Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm N b))
    (Subsingleton.elim _ _)

end Braid
