import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic.Sanity

open OnePoint

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Basic

/-- Every level of the sphere spectrum has a point other than the basepoint. -/
theorem sphereSpectrum_level_ne_base (n : ℕ) :
    ∃ x : SymmetricSpectrum.Sanity.sphereSpectrum.X n,
      x ≠ SymmetricSpectrum.Sanity.sphereSpectrum.base n :=
  ⟨((0 : Fin n → ℝ) : sphere n), coe_ne_infty _⟩

/-- The unit `ι₀(0) ∈ R₀ = S⁰` of the sphere ring spectrum is not the basepoint. -/
theorem sphereRing_unit_ne_base :
    SymmetricSpectrum.Sanity.sphereRingSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0) ≠
      SymmetricSpectrum.Sanity.sphereRingSpectrum.base 0 :=
  coe_ne_infty _

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Basic

