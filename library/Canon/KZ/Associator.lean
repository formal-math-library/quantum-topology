import Canon.KZ.ReducedEquation
import Canon.Lemmas.KZ.NormalisedSolutions

/-!
# The Knizhnik–Zamolodchikov associator

The reduced Knizhnik–Zamolodchikov equation `dG/dz = (A / z + B / (z - 1)) G`, for functions
with values in the algebra `ℂ⟪A, B⟫` of formal power series in two noncommuting variables, has
on the domain `|z| < 1`, `|z - 1| < 1` exactly one solution `G₀` normalised at the singular point
`0` and exactly one solution `G₁` normalised at the singular point `1`
(`KZ.exists_isSolutionAtZero`, `KZ.exists_isSolutionAtOne`). The associator is the series
`G₁(z)⁻¹ G₀(z)`, which is the same at every point `z` of the domain.

## Main definitions

* `KZ.phi`: the associator `φ(A, B)`, without the factor `1 / (2 π i)`.
-/

namespace KZ

/-- The Knizhnik–Zamolodchikov associator `φ(A, B)`, a formal power series in two noncommuting
variables `A` and `B` with complex coefficients: the ratio `G₁(z)⁻¹ * G₀(z)`, taken at the point
`z = 1 / 2` of the domain `|z| < 1`, `|z - 1| < 1`, of the two solutions of the reduced
Knizhnik–Zamolodchikov equation `dG/dz = (A / z + B / (z - 1)) G` on this domain that have the
form `G₀(z) = f(z) * z ^ A` and `G₁(z) = g(1 - z) * (1 - z) ^ B` with `f` and `g` analytic in a
neighbourhood of `0` and `f(0) = g(0) = 1`. Each of the two solutions exists and is unique on the
domain, and the values of `G₁` there are invertible.

See more: cdm-vassiliev-book p.281; cdm-vassiliev-book p.280
Convention: the ratio of the two solutions is constant on the domain and is taken at z = 1 / 2; the equation has no factor 1 / (2 π i): the source's associator is this series in A = u₁₂ / (2 π i), B = u₂₃ / (2 π i).
-/
noncomputable def phi : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) :=
  Ring.inverse (exists_isSolutionAtOne.choose 2⁻¹) * exists_isSolutionAtZero.choose 2⁻¹

end KZ
