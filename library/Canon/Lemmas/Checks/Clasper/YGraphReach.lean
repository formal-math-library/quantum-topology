/-
Two cobordisms that no surgery along a Y-graph joins.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.InequivalentPair
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance

/-!
# A cobordism out of reach of Y-graphs

The product cobordism, with its top glued on by the turn of a band, kills other classes of the
boundary than the product does.  A surgery along a Y-graph does not change which classes die, so
none leads from one of the two cobordisms to the other.

## Main result

* `Checks.YGraphReach.exists_not_isYGraphSurgery`
-/

open FiniteTypeFoundations

namespace Checks.YGraphReach

/-- **Not every cobordism is obtained from the product by surgery along a Y-graph**, and not from
every one the product is, if the surface has a handle. -/
theorem exists_not_isYGraphSurgery {g : ℕ} (i : Fin g) :
    ∃ M : Cobordism g g, ¬ M.IsYGraphSurgery (Cobordism.identity g) ∧
      ¬ (Cobordism.identity g).IsYGraphSurgery M := by
  obtain ⟨M, hM⟩ := exists_not_ykEquivalent_identity i
  exact ⟨M, fun h => hM 1 (.rel _ _ ⟨M, _, rfl, rfl, h.isYkSurgery_one⟩),
    fun h => hM 1 (.symm _ _ (.rel _ _ ⟨_, M, rfl, rfl, h.isYkSurgery_one⟩))⟩

end Checks.YGraphReach
