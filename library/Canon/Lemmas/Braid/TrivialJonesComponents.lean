import Canon.Lemmas.Braid.TrivialJonesWords
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.TurnOver

/-!
# The components of the closures of the words with trivial Jones polynomial

The closure of a braid word has one component for each cycle of the permutation of its strands.
This file first links the counts of these cycles that the library uses, for every word, and then
counts the cycles of the words `Braid.TrivialJones.blockWord n`: there are two, so that the
closure is a link of two components.  The permutation of `σ₄ ^ a` depends on the parity of `a`
only, which leaves two permutations of eight points to be inspected.

## Main results

* `Braid.natCard_quotient_sameCycle_strandPerm`, `Braid.numCycles_toPerm_mk`,
  `Braid.numComponentsB_closureDiagram`, `Braid.card_component_closureDiagram`: for every word the
  number of classes of strands, the number of cycles of the permutation of the braid and the
  number of components of the closure diagram are the number of least slots of the cycles,
  `Braid.ClosedBraid.numCycles (strandPerm w)`.
* `Braid.strandPerm_replicate`, `Braid.strandPerm_replicate_mod_two`: the permutation of a power
  of a letter.
* `Braid.TrivialJones.numCycles_strandPerm_blockWord`: the permutation of the strands of
  `blockWord n` has two cycles.
-/

namespace Braid

variable {n : ℕ}

/-! ### The counts of the cycles of a word -/

/-- The classes of strands of a word that lie on one cycle are as many as the least slots of the
cycles. -/
theorem natCard_quotient_sameCycle_strandPerm (w : List (Fin (n - 1) × Bool)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (strandPerm w))) =
      ClosedBraid.numCycles (strandPerm w) :=
  ClosedBraid.card_quotient_sameCycle_eq
    (ClosedBraid.existsUnique_sameCycle_cycleMin (strandPerm w))

/-- The permutation of the braid of a word has as many cycles as the permutation of the strands
of the word, counted by their least slots. -/
theorem numCycles_toPerm_mk (w : List (Fin (n - 1) × Bool)) :
    Diagram.numCycles (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) =
      ClosedBraid.numCycles (strandPerm w) := by
  rw [← natCard_quotient_sameCycle_strandPerm, ← Diagram.numCycles_eq_natCard_sameCycle,
    strandPerm_eq_toPerm_inv, Diagram.numCycles_inv]

/-- The closure diagram of a word has as many components as the permutation of its strands has
cycles. -/
theorem numComponentsB_closureDiagram (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).numComponentsB = ClosedBraid.numCycles (strandPerm w) := by
  rw [numComponents_closureDiagram, numCycles_toPerm_mk]

/-- The type of the components of the closure diagram of a word has as many elements as the
permutation of its strands has cycles. -/
theorem card_component_closureDiagram (w : List (Fin (n - 1) × Bool)) :
    Fintype.card (closureDiagram w).Component = ClosedBraid.numCycles (strandPerm w) := by
  rw [Diagram.PD.card_component, numComponentsB_closureDiagram]

/-! ### Powers of a letter -/

/-- The permutation of the strands of a letter repeated `k` times is the `k`-th power of its
transposition. -/
theorem strandPerm_replicate (k : ℕ) (a : Fin (n - 1) × Bool) :
    strandPerm (List.replicate k a) = BraidGroup.adjSwap n a.1 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, strandPerm_cons, ih, pow_succ]

/-- The permutation of the strands of a letter repeated `k` times depends on the parity of `k`
only. -/
theorem strandPerm_replicate_mod_two (k : ℕ) (a : Fin (n - 1) × Bool) :
    strandPerm (List.replicate k a) = strandPerm (List.replicate (k % 2) a) := by
  rw [strandPerm_replicate, strandPerm_replicate]
  refine pow_eq_pow_mod k ?_
  rw [pow_two]
  exact Equiv.swap_mul_self _ _

namespace TrivialJones

/-- The permutation of the strands of `coreWord a b` depends on the parities of `a` and `b`
only. -/
theorem strandPerm_coreWord_mod_two (a b : ℕ) :
    strandPerm (coreWord a b) = strandPerm (coreWord (a % 2) (b % 2)) := by
  unfold coreWord
  simp only [strandPerm_append]
  rw [strandPerm_replicate_mod_two a, strandPerm_replicate_mod_two b]

/-- The permutation of the strands of `blockWord n` depends on the parity of `n` only. -/
theorem strandPerm_blockWord_mod_two (n : ℕ) :
    strandPerm (blockWord n) = strandPerm (blockWord (n % 2)) := by
  unfold blockWord
  simp only [strandPerm_append]
  rw [strandPerm_coreWord_mod_two (n + 1), strandPerm_coreWord_mod_two (n % 2 + 1)]
  have h1 : (n % 2 + 1) % 2 = (n + 1) % 2 := by omega
  have h2 : (n % 2 + 2) % 2 = (n + 2) % 2 := by omega
  rw [h1, h2]

/-- A property of the permutations of the strands of `blockWord 0` and `blockWord 1` holds for
every `blockWord n`. -/
theorem strandPerm_blockWord_induction {p : Equiv.Perm (Fin 8) → Prop}
    (h0 : p (strandPerm (blockWord 0))) (h1 : p (strandPerm (blockWord 1))) (n : ℕ) :
    p (strandPerm (blockWord n)) := by
  rw [strandPerm_blockWord_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  exacts [h0, h1]

set_option maxRecDepth 100000 in
/-- **The closure of `blockWord n` has two components:** the permutation of its strands has two
cycles. -/
theorem numCycles_strandPerm_blockWord (n : ℕ) :
    ClosedBraid.numCycles (strandPerm (blockWord n)) = 2 :=
  strandPerm_blockWord_induction (p := fun ρ => ClosedBraid.numCycles ρ = 2)
    (by decide) (by decide) n

end TrivialJones

end Braid
