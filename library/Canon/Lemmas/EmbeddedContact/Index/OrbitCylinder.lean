/-
The cylinder over a closed orbit.
-/
import Canon.EmbeddedContact.Current
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Cylinders over closed orbits

The cylinder over a closed orbit of a contact form is a holomorphic curve in the symplectisation,
parametrised by the sphere less two points.

## Main definitions

* `EmbeddedContact.orbitCylinder γ T`: the cylinder over the orbit `γ` of period `T`.
-/

noncomputable section

namespace EmbeddedContact

variable {M : Type*}

open Classical in
/-- The cylinder over the closed orbit `γ` of period `T`.  Its values at `0` and infinity play no
part. -/
def orbitCylinder (γ : ℝ → M) (T : ℝ) : Parametrisation M where
  Domain := OnePoint ℂ
  chartedSpace := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  punctures := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  map x := x.elim (0, γ 0) fun w =>
    (T / (2 * Real.pi) * Real.log ‖w‖, γ (T / (2 * Real.pi) * w.arg))

end EmbeddedContact
