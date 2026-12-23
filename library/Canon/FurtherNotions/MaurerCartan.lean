/-
The Maurer–Cartan forms of a Lie group.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian

/-!
# The Maurer–Cartan forms of a Lie group

The left Maurer–Cartan form `θ = g⁻¹ dg` of a Lie group carries a tangent vector at `g` to the Lie
algebra by the left translation with `g⁻¹`, and the right one `θ̄ = dg g⁻¹` by the right
translation.

## Main definitions

* `FurtherNotions.MaurerCartan.leftForm`: the form `θ`.
* `FurtherNotions.MaurerCartan.rightForm`: the form `θ̄`.
-/

open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.MaurerCartan

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The **left Maurer–Cartan form** `θ = g⁻¹ dg` of a Lie group: the one-form with values in the
Lie algebra that is at `g` the derivative of the left translation by `g⁻¹`. It takes a tangent
vector to the element of the Lie algebra whose left-invariant vector field passes through it
(`FurtherNotions.MaurerCartan.leftForm_eq_iff`). In a representation `ρ` the form is `ρ⁻¹ dρ`
(`FurtherNotions.MaurerCartan.mfderiv_leftForm`).

See more: amm-lie-group-valued p.4 -/
def leftForm [LieGroup I ∞ G] (g : G) : TangentSpace I g →L[ℝ] GroupLieAlgebra I G :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I g) E (0 : Fin 1)).symm
    (LieGroup.leftMaurerCartan I g)

/-- The **right Maurer–Cartan form** `θ̄ = dg g⁻¹` of a Lie group: the one-form with values in the
Lie algebra that is at `g` the derivative of the right translation by `g⁻¹`. It takes a tangent
vector to the element of the Lie algebra whose right-invariant vector field passes through it
(`FurtherNotions.MaurerCartan.rightForm_eq_iff`). In a representation `ρ` the form is `dρ ρ⁻¹`
(`FurtherNotions.MaurerCartan.mfderiv_rightForm`).

See more: amm-lie-group-valued p.4 -/
def rightForm [LieGroup I ∞ G] (g : G) : TangentSpace I g →L[ℝ] GroupLieAlgebra I G :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I g) E (0 : Fin 1)).symm
    (LieGroup.rightMaurerCartan I g)

end FurtherNotions.MaurerCartan

end
