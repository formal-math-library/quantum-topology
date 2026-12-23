import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Truncation

/-- The `2`-truncated sphere spectrum `τ_{≤2} S`: levels `Sⁿ = (Δ[1]/∂Δ[1])^∧n` for `n ≤ 2`, `Σₙ`
permuting coordinates, `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` for `n < 2` appending the circle coordinate.
See more: Schwede, Symmetric spectra, Exercise E.I.26, opening definition (truncation of `S`).
Catalogue: ht-def-k-truncated-symmetric-spectrum-and-its-category-sp-k. -/
noncomputable def truncatedSphere : SSet.SymmetricSpectrum.Truncated.{0} 2 :=
  (SSet.SymmetricSpectrum.truncation 2).obj SSet.SymmetricSpectrum.sphereSpectrum

/-- The identity morphism of `τ_{≤2} S` in `Sp_{≤2}`: levelwise identities of `S⁰`, `S¹`, `S²`.
See more: Schwede, Symmetric spectra, Exercise E.I.26, opening definition.
Catalogue: ht-def-k-truncated-symmetric-spectrum-and-its-category-sp-k. -/
noncomputable def truncatedSphereId :
    SSet.SymmetricSpectrum.Truncated.Hom truncatedSphere truncatedSphere :=
  𝟙 truncatedSphere

/-- Level `1` of `τ_{≤2} S` is the simplicial circle `S¹` of the sphere spectrum (not a point). -/
theorem truncatedSphere_X_one :
    truncatedSphere.X 1 = SSet.SymmetricSpectrum.sphereSpectrum.X 1 := rfl

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Truncation

