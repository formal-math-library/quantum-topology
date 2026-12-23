/-
The Knizhnik–Zamolodchikov (Drinfeld) associator as a formal power series in two noncommuting
variables.
-/
import Canon.KZ.ReducedEquation
import Canon.Lemmas.KZ.NormalisedSolutions

/-!
# The Knizhnik–Zamolodchikov (Drinfeld) associator `Φ_KZ`

The reduced Knizhnik–Zamolodchikov equation `dG/dz = (A / z + B / (z - 1)) G`, for functions of
a complex variable with values in the algebra `ℂ⟪A, B⟫` of formal power series in two
noncommuting variables, has on the domain `|z| < 1`, `|z - 1| < 1` a unique solution `G₀` with
`G₀(z) ∼ z ^ A` at `0` and a unique solution `G₁` with `G₁(z) ∼ (1 - z) ^ B` at `1`.  The
Drinfeld associator `Φ_KZ` is the ratio `G₁(z)⁻¹ G₀(z)` of the two, an element of `ℂ⟪A, B⟫`
that does not depend on `z`.

## Main definitions

* `KZ.drinfeldAssociator`: the series `Φ_KZ`.
-/

namespace KZ

/-- The **Knizhnik–Zamolodchikov (Drinfeld) associator** `Φ_KZ`, an element of the algebra
`ℂ⟪A, B⟫` of formal power series over `ℂ` in two noncommuting variables `A` and `B`: the ratio
`Φ_KZ = G₁(z)⁻¹ G₀(z)`, taken at the point `z = 1 / 2`, of the two solutions of the reduced
Knizhnik–Zamolodchikov equation `dG/dz = (A / z + B / (z - 1)) G` on the domain `|z| < 1`,
`|z - 1| < 1` that are singled out by their behaviour at the two singular points,
`G₀(z) = f(z) z ^ A` and `G₁(z) = g(1 - z) (1 - z) ^ B` with `f` and `g` analytic near `0` and
`f(0) = g(0) = 1`, where `z ^ A = exp (A log z)` and `(1 - z) ^ B = exp (B log (1 - z))`.  Each
of the two solutions exists and is unique on the domain, the values of `G₁` there are
invertible, and the ratio is the same at every point of the domain.

See more: cdm-vassiliev-book p.281
See more: ohtsuki-problems-invariants p.61
Convention: the series in the two free variables, with no factor `1 / (2 π i)` in the equation; the substitution `A = u₁₂ / (2 π i)`, `B = u₂₃ / (2 π i)` of the setting of chord diagrams gives `StrandChord.kzAssociator`; the ratio is the same at every point `z` of the domain. -/
noncomputable def drinfeldAssociator : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) :=
  Ring.inverse (exists_isSolutionAtOne.choose 2⁻¹) * exists_isSolutionAtZero.choose 2⁻¹

end KZ
