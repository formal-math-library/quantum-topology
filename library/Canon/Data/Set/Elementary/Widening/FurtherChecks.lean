import Mathlib.Data.Set.Prod
import Mathlib.Data.Fin.VecNotation

namespace SetElementary.FurtherChecks

/-- Mathlib's binary product `Set.prod S T` is the passage's product `S1 × S2` of `n = 2` sets:
a pair `p` lies in `Set.prod S T` exactly when the tuple `![p.1, p.2] : Fin 2 → α` lies in
`Set.pi Set.univ ![S, T]`, i.e. when its `i`-th entry lies in the `i`-th set for both `i`.

Widths: the passage's tuples `(a1, a2)` are functions on `Fin 2`, indexed from `0`, against
Mathlib's pairs, so the statement passes through `![p.1, p.2]`; here both sets lie in one type
`α`, as the passage's sets do, while `Set.prod` itself also takes sets of two different types
(wider than the statement); the cases `n ≠ 2` are not `Set.prod`'s and not claimed here.

See more: *A Computational Introduction to Number Theory and Algebra*, Preliminaries,
'Sets and families' (p. xiv).
Catalogue: nt-not-cartesian-product. -/
theorem prod_agrees_pi_fin_two {α : Type*} (S T : Set α) (p : α × α) :
    p ∈ Set.prod S T ↔ ![p.1, p.2] ∈ Set.pi Set.univ ![S, T] := by
  simp only [Set.mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Iff.rfl

end SetElementary.FurtherChecks
