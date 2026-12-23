/-
The orientation of a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation

/-!
# The orientation of a Riemann surface

* `EmbeddedContact.complexOrientation`: the orientation of a Riemann surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace EmbeddedContact

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D]

variable (D) in
/-- The orientation of a Riemann surface by `1, i`. -/
def complexOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) D :=
  (FloerAnalysis.Diag.exists_complexPositive_orientation D).choose

/-- At each point it is given by `1, i` in the chart there. -/
theorem complexOrientation_toFun (x : D) : (complexOrientation D).toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation :=
  (FloerAnalysis.Diag.exists_complexPositive_orientation D).choose_spec x

end EmbeddedContact
