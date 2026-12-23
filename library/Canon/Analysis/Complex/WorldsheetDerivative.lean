import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Complex coordinates of a flat worldsheet

On a two-dimensional worldsheet with real Cartesian coordinates `σ¹`, `σ²`, here the two
components `σ 0`, `σ 1` of a point `σ : Fin 2 → ℝ`, the complex coordinates are
`z = σ¹ + iσ²` and `z̄ = σ¹ - iσ²`. The derivatives in `z` and in `z̄` are
`∂ = (∂₁ - i∂₂)/2` and `∂̄ = (∂₁ + i∂₂)/2`. A field is holomorphic when `∂̄` of it vanishes, and
antiholomorphic when `∂` of it vanishes.

## Main definitions

* `Worldsheet.euclideanCoordinates`: the pair `(z, z̄)` of complex coordinates of a point.
* `Worldsheet.wirtingerDeriv`, `Worldsheet.wirtingerDerivConj`: the derivatives `∂` and `∂̄` of a
  field.
* `Worldsheet.HolomorphicOn`, `Worldsheet.AntiholomorphicOn`: a field is holomorphic,
  respectively antiholomorphic, on a region of the worldsheet.
-/

namespace Worldsheet

/-- The complex coordinates `(z, z̄)` of a point `σ` of the flat worldsheet: `z = σ¹ + iσ²` and
`z̄ = σ¹ - iσ²`, where `σ¹ = σ 0` and `σ² = σ 1` are the real Cartesian coordinates of `σ`.

See more: kitaev-anyons p.29
Convention: the worldsheet is the real plane `Fin 2 → ℝ` with `σ¹ = σ 0`, `σ² = σ 1`, and the pair `(z, z̄)` is returned; `∂`, `∂̄` are `Worldsheet.wirtingerDeriv`, `Worldsheet.wirtingerDerivConj`, holomorphic and antiholomorphic fields `Worldsheet.HolomorphicOn`, `Worldsheet.AntiholomorphicOn`. -/
def euclideanCoordinates (σ : Fin 2 → ℝ) : ℂ × ℂ :=
  (σ 0 + Complex.I * σ 1, σ 0 - Complex.I * σ 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative `∂ = ∂/∂z = (∂₁ - i∂₂)/2` of a field `f` on the worldsheet at the point `σ`,
where `∂₁` and `∂₂` are the partial derivatives in the real Cartesian coordinates `σ¹ = σ 0` and
`σ² = σ 1`, and `z = σ¹ + iσ²`. A field is a function of the point `σ` of the plane with values
in a complex normed space; the partial derivatives are Fréchet derivatives along the two
coordinate vectors, which are zero where the field is not differentiable. -/
noncomputable def wirtingerDeriv (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) : E :=
  (1 / 2 : ℂ) • (fderiv ℝ f σ (Pi.single 0 1) - Complex.I • fderiv ℝ f σ (Pi.single 1 1))

/-- The derivative `∂̄ = ∂/∂z̄ = (∂₁ + i∂₂)/2` of a field `f` on the worldsheet at the point `σ`,
where `∂₁` and `∂₂` are the partial derivatives in the real Cartesian coordinates `σ¹ = σ 0` and
`σ² = σ 1`, and `z̄ = σ¹ - iσ²`. A field is a function of the point `σ` of the plane with values
in a complex normed space; the partial derivatives are Fréchet derivatives along the two
coordinate vectors, which are zero where the field is not differentiable. -/
noncomputable def wirtingerDerivConj (f : (Fin 2 → ℝ) → E) (σ : Fin 2 → ℝ) : E :=
  (1 / 2 : ℂ) • (fderiv ℝ f σ (Pi.single 0 1) + Complex.I • fderiv ℝ f σ (Pi.single 1 1))

/-- The field `f` is holomorphic on the region `U` of the worldsheet: at every point of `U` it is
differentiable in the real sense and `∂̄f = 0`. Such a field depends on `z` alone; a field
holomorphic on the whole worldsheet is the case `U = Set.univ`. -/
def HolomorphicOn (f : (Fin 2 → ℝ) → E) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ σ ∈ U, DifferentiableAt ℝ f σ ∧ wirtingerDerivConj f σ = 0

/-- The field `f` is antiholomorphic on the region `U` of the worldsheet: at every point of `U`
it is differentiable in the real sense and `∂f = 0`. Such a field depends on `z̄` alone; a field
antiholomorphic on the whole worldsheet is the case `U = Set.univ`. -/
def AntiholomorphicOn (f : (Fin 2 → ℝ) → E) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ σ ∈ U, DifferentiableAt ℝ f σ ∧ wirtingerDeriv f σ = 0

end Worldsheet
