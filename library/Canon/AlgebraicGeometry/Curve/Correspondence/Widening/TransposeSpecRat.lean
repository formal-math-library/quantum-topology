import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace CorrespondenceWidening.Transpose

/-- The transpose of the diagonal of `Spec ℚ`, a correspondence over `ℚ`. -/
def transposeDiagSpecRat : Correspondence ℚ (Spec (.of ℚ)) (Spec (.of ℚ)) :=
  (Correspondence.ofHom (k := ℚ) (𝟙 (Spec (.of ℚ)))).transpose

/-- The source's standing assumption fails here: `ℚ` is not algebraically closed. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ ↦ by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

end CorrespondenceWidening.Transpose
