import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace CorrespondenceWidening.DivisorMap

/-- The map on cycles of `Spec ℚ` defined by its diagonal. -/
def divisorMapSpecRat : AlgebraicCycle (Spec (.of ℚ)) ℤ → AlgebraicCycle (Spec (.of ℚ)) ℤ :=
  (Correspondence.ofHom (k := ℚ) (𝟙 (Spec (.of ℚ)))).divisorMap

/-- The source's standing assumption fails here: `ℚ` is not algebraically closed. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun _ ↦ by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) two_pos
  nlinarith [sq_nonneg z]

end CorrespondenceWidening.DivisorMap
