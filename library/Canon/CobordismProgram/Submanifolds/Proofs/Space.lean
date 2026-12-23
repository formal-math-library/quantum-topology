import Canon.CobordismProgram.Submanifolds.Proofs.Family
import Canon.CobordismProgram.Submanifolds.Proofs.FamilySpace

/-!
# The class of submanifolds with a field

For a kind of fields `D` on submanifolds of `E` and a set `U`, the families of `d`-dimensional
submanifolds closed in `U` form a class of families, so they have a Kan complex.

## Main definitions

* `CobordismProgram.Submanifolds.familyClass`: the class of families.
-/

open Set

noncomputable section

namespace CobordismProgram.Submanifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The class of families of submanifolds closed in `U` with a field. -/
def familyClass (D : FieldKind E) (d : ℕ) (U : Set E) : FamilyClass (Member D) where
  IsMember v := IsFamily D d U v
  comp hv φ := hv.comp φ
  glue C hC hcov hv := IsFamily.of_closedCover C hC hcov hv

end CobordismProgram.Submanifolds
