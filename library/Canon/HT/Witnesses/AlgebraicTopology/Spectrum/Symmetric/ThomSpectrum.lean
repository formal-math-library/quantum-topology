import Canon.AlgebraicTopology.Spectrum.Symmetric.ThomSpectrum

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.ThomSpectrum

/-- The even complex cobordism monoid `(MU)`: `(MU)ₙ = Th(BU(ℂⁿ))` over `Grₙ(ℂⁿ ⊕ ℂⁿ)`, `Σₙ`
permuting the complex coordinates through `Σₙ ⊆ U(n)`, the product the Thom-space product.
It is the monoid in symmetric sequences that Schwede loops by `Φ` to get `MU = Φ((MU))`.
See more: Schwede, Symmetric spectra, Example 1.18.
See more: Schwede, Global homotopy theory, Example 6.1.53.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
noncomputable def complexCobordismMonoid : SymmetricMonoid.{0} :=
  ComplexCobordism.evenMonoid

/-- `MU = Φ((MU))` as a monoid in symmetric sequences.
See more: Schwede, Symmetric spectra, Example 1.18.
Catalogue: ht-con-phi-construction-looping-a-commutative-monoid-of-symmetric-s. -/
noncomputable def complexCobordismPhiMonoid : SymmetricMonoid.{0} :=
  SymmetricMonoid.phi complexCobordismMonoid

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.ThomSpectrum

