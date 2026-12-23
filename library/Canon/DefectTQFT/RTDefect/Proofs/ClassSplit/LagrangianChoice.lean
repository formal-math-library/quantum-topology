/-
Lagrangian subspaces on the parts of surfaces.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.ExtendedParts

/-!
# Choices of Lagrangian subspaces on parts

Every part of every closed oriented surface has a Lagrangian subspace.

## Main results

* `FieldTheoryResults.RTDefect.nonempty_partLagrangians`.
-/

open BordismB

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- Lagrangian subspaces can be chosen on all parts of a surface. -/
theorem nonempty_partLagrangians {K : Type*} (S : ClosedOrientedManifold 2)
    (c : LocallyConstant S.carrier K) : Nonempty (PartLagrangians S c) := by
  choose L hL using fun r => (manifoldPart S c r).exists_isLagrangianB
  exact ⟨⟨L, hL⟩⟩

end FieldTheoryResults.RTDefect

end
