/-
The analytic volume and Chern–Simons term on the A-polynomial curve.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.ColoredJones.NonperturbativeRecursion
import Canon.Knot.GeometricCurve

/-!
# The analytic volume along a determination

Neumann and Zagier, and Yoshida, read volume and Chern–Simons invariant of the deformed hyperbolic
structures off the integral of `v du` on the geometric component.  Borot and Eynard call the two
real functions that this integral gives the analytic volume and the analytic Chern–Simons term.

## Main definitions

* `ColoredJones.Determination.IsAnalyticVolume`: the functions `Vol_a` and `CS_a`.
-/

noncomputable section

open TopologicalRecursion
open scoped Manifold ContDiff Real

namespace ColoredJones

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- On a sheet of the geometric component of the knot `K`, which holds the point `c` of the complete
hyperbolic structure, the real function `V` is the analytic volume `Vol_a` and the real function `S`
the analytic Chern–Simons term `CS_a`: `v du = (i/2) d(V + i S)`, where `u = log m`, `v = log ℓ`,
`v = iπ` at `c`, and both vanish at `c`.  The complete structure has two complex conjugate
representations, and `c` belongs to the one for which the shape `dv/du` of the cusp lies in the
upper half-plane.  Then `V - 2 Re u Im v` is the volume of the deformed structure less that of the
complete one; for the other representation the sign would be reversed.

See more: borot-eynard-all-order-asymptotics p.11
See more: borot-eynard-all-order-asymptotics p.10
Convention: `x = m ^ 2`, so `du = dx / (2 x)`; the constants, which the page leaves open, are fixed by the value 0 at the complete structure; values off the sheet are free; `v` is the branch of p.10, with `v = iπ` there; of the conjugate points `c` is the one with `Im dv/du > 0`, as the volume on p.11 needs. -/
structure Determination.IsAnalyticVolume [RiemannSurface X] {x ℓ : X → ℂ} (D : Determination x ℓ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (c : X)
    (V S : X → ℝ) : Prop where
  /-- The surface is the geometric component of the knot, and `c` is the complete structure. -/
  isGeometricCurve : Knot.IsGeometricCurve K x ℓ c
  /-- The complete structure lies on the sheet. -/
  mem_sheet : c ∈ D.sheet
  /-- The branch of `v` has the value `iπ` there. -/
  logL_eq : D.logL c = π * Complex.I
  /-- The shape `dv/du` of the cusp is in the upper half-plane. -/
  cuspShape_pos : 0 < (dlog ℓ c / (dlog x c / 2)).im
  /-- The volume is the variation from `c`. -/
  volume_eq : V c = 0
  /-- So is the Chern–Simons term. -/
  chernSimons_eq : S c = 0
  /-- The differential of `(i/2) (V + i S)` is `v du`. -/
  hasDerivAt : ∀ p ∈ D.sheet, HasDerivAt
    (fun z => Complex.I / 2 * (V ((chartAt ℂ p).symm z) + Complex.I * S ((chartAt ℂ p).symm z)))
    (D.logL p * (dlog x p / 2)) (chartAt ℂ p p)

end ColoredJones

end
