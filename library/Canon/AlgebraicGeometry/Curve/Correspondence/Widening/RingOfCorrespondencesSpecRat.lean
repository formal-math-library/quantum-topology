import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace CorrespondenceWidening.RingOfCorrespondences

/-- The ring of correspondences of `Spec ℚ`, at an object the source excludes. -/
def ringSpecRat : Subring (AddMonoid.End (Scheme.PicZero ℚ (Spec (.of ℚ)))) :=
  Scheme.ringOfCorrespondences ℚ (Spec (.of ℚ))

/-- The source's standing assumption fails here: `ℚ` is not algebraically closed. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ ↦ by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

end CorrespondenceWidening.RingOfCorrespondences
