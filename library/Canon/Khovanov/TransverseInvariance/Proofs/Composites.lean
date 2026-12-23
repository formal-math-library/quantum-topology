/-
Plamenevskaya's class along the invariance isomorphisms of transverse moves.
-/
import Canon.Khovanov.Plamenevskaya.Proofs
import Canon.Khovanov.TransverseInvariance.Proofs.Existence
import Canon.Lemmas.Khovanov.Transverse.StepClass

/-!
# Plamenevskaya's class along sequences of transverse moves

The invariance isomorphisms of transverse moves keep the quantum degree of Plamenevskaya's class,
the writhe less the number of strands, and carry that class to plus or minus that of the other
word.  With the existence of such isomorphisms along positive Markov moves this
is the invariance of the class under these moves.

## Main results

* `KhovanovB.plamenevskayaChain_invariant_of_positiveMarkovEquiv`: positive Markov moves.
-/

open Diagram

namespace KhovanovB

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (m - 1) × Bool)}

/-- **Invariance under positive Markov moves.**  Words of positively Markov equivalent braids
are joined by an invariance isomorphism of transverse moves, their classes have the same
bidegree, and every such isomorphism carries the one to plus or minus the other. -/
theorem plamenevskayaChain_invariant_of_positiveMarkovEquiv
    (hmk : Braid.PositiveMarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w')⟩) :
    (∃ Φ, IsTransverseInvarianceMap w w' Φ) ∧
      ∃ (j : ℤ) (h : plamenevskayaChain ℤ w ∈
          shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j)
        (h' : plamenevskayaChain ℤ w' ∈
          shiftedCycles ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j),
        j = (Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n ∧
        j = (Braid.closureDiagram w').writhe (Braid.closureOrientation w') - m ∧
        ∀ Φ, IsTransverseInvarianceMap w w' Φ →
          Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j ⟨_, h⟩) =
              cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j ⟨_, h'⟩ ∨
            Φ 0 j (cycleClass ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 j
              ⟨_, h⟩) =
              -cycleClass ℤ (Braid.closureDiagram w') (Braid.closureOrientation w') 0 j
                ⟨_, h'⟩ := by
  obtain ⟨Φ, hΦ⟩ := exists_isTransverseInvarianceMap hmk
  refine ⟨⟨Φ, hΦ⟩, _, plamenevskayaChain_mem_shiftedCycles ℤ w, ?_, rfl,
    (writhe_sub_eq_of_invarianceMap hΦ).symm, fun Ψ hΨ => hΨ.apply_plamenevskayaChain _ _⟩
  rw [← writhe_sub_eq_of_invarianceMap hΦ]
  exact plamenevskayaChain_mem_shiftedCycles ℤ w'

end KhovanovB
