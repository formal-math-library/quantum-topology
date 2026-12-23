/-
Pairs of sites present every surface.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Linked
import Canon.DGGPR.StateSpace.Proofs.Presentation.Monoidal

/-!
# Pairs of sites present every surface

Morphisms from surfaces with projective points lift through the caps of a pair of sites, the two
orders of the caps agree, and two lifts are linked.

## Main results

* `FieldTheoryResults.DGGPR.hasPresentations`.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (L : CobordismLaws C)

/-- **The pairs of sites present every surface.** -/
theorem hasPresentations : HasPresentations L := fun _ P =>
  ⟨fun _ hQ f => P.exists_lift hQ f, P.linked, P.capSecond_comp_cap⟩

end FieldTheoryResults.DGGPR

end
