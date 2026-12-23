/-
A differential on the ellipse.
-/
import Canon.Lemmas.Checks.KnotContact.EllipseData
import Canon.Lemmas.KnotContact.OfficialDifferential

/-!
# The ellipse has a differential

The ellipse has generic data, and for these there is a differential of the conormal torus.

* `Checks.ConormalDGA.exists_isConormalDifferential_ellipse`
-/

namespace Checks.ConormalDGA

open KnotContact

/-- **The ellipse has generic data**, and so a differential. -/
theorem exists_isConormalDifferential_ellipse : ∃ (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord ellipse → FreeAlgebra Coefficient (ReebChord ellipse)),
    IsConormalDifferential ellipse J d :=
  have ⟨J, hJ⟩ := exists_isStandardRegular_ellipse
  ⟨J, hJ.exists_isConormalDifferential⟩

end Checks.ConormalDGA
