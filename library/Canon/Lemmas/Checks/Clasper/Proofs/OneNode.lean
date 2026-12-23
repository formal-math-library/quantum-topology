/-
Surgery along a connected clasper with one node is surgery along a Y-graph.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.Fission
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Composite
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance

/-!
# Claspers with one node

The node of a connected clasper with one node either has three leaves, and the clasper is a Y-graph,
or it has one leaf and an edge that comes back to it.  The surgeries along both kinds are the
surgeries along Y-graphs, so the Y-equivalence class of a Lagrangian cobordism consists of the
Lagrangian cobordisms which are `Y₁`-equivalent to it.

Route: the split of a clasper at its edges, for one node.

## Main results

* `Checks.OneNodeClasper.isYkSurgery_one_iff`
* `Checks.OneNodeClasper.mem_yGraphClass_iff`
-/

open FiniteTypeFoundations

namespace Checks.OneNodeClasper

variable {g f : ℕ}

/-- **A `Y₁`-surgery is a surgery along a Y-graph**, also when the node of the clasper has an edge
that comes back to it. -/
theorem isYkSurgery_one_iff {M N : Cobordism g f} : M.IsYkSurgery 1 N ↔ M.IsYGraphSurgery N := by
  refine ⟨fun h => ?_, fun h => h.isYkSurgery_one⟩
  obtain ⟨P, G, U, κ, hG, -, hN, -⟩ := h.exists_fission
  exact FurtherTheory.SurgeryBracket.isYGraphSurgery_of_unique hG hN

/-- **The Y-equivalence class is the class of `Y₁`-equivalence** among the Lagrangian cobordisms. -/
theorem mem_yGraphClass_iff {M₀ c : LagrangianClass g f} :
    c ∈ yGraphClass M₀ ↔ YkEquivalent 1 M₀.1 c.1 := by
  simp only [yGraphClass, YkEquivalent, isYkSurgery_one_iff, Set.mem_ofPred_eq]

end Checks.OneNodeClasper
