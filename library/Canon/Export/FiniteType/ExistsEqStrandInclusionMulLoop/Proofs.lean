import Canon.Export.FiniteType.ExistsEqStrandInclusionMulLoop.Statements
import Canon.Lemmas.Export.FiniteType.StrandSplitting

/-!
# The stabiliser of the last point in a braid group: proof

Proof of the statement in `Statements`.
-/

namespace Export

open Braid

-- the join of subgroups is written through the same instance as in the statement
attribute [local instance high] CompleteLattice.toLattice

/-- A braid fixing the last position is a braid on the other strands times a loop, and the two
images generate the stabiliser.

Route: the library's combing:
`Braid.Combing.exists_stabHom_eq` and `Braid.Combing.inclSucc_mul_freeToBraid`, through
`Export.exists_inclSucc_mul_lastStrandLoop` and
`Export.inclSucc_range_sup_lastStrandLoop_range`. -/
theorem exists_eq_strandInclusion_mul_loop_proved (n : ℕ) :
    (∀ g : BraidGroup (n + 1), BraidGroup.toPerm (n + 1) g (Fin.last n) = Fin.last n →
      ∃ (b : BraidGroup n) (u : FreeGroup (Fin n)), g = strandInclusion n b *
        FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) u) ∧
      (strandInclusion n).range ⊔
          (FreeGroup.lift fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)).range =
        (MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n)).comap
          (BraidGroup.toPerm (n + 1)) :=
  ⟨fun _ hg => exists_inclSucc_mul_lastStrandLoop hg, inclSucc_range_sup_lastStrandLoop_range n⟩

end Export
