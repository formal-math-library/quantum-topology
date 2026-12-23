import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace CorrespondenceWidening.PicZero

/-- The zero class of `J(Spec ℚ)`, a term of the type at an object the source excludes. -/
def zeroPicZeroSpecRat : Scheme.PicZero ℚ (Spec (.of ℚ)) := 0

/-- The source's standing assumption fails here: `ℚ` is not algebraically closed. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ ↦ by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

end CorrespondenceWidening.PicZero
