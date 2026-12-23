import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransferMaps
import Canon.Lemmas.ComplementaryLemmas.TransferMaps.RootsOfUnity

/-!
# Transfers from the finite subgroups of the circle

## Main definitions

* `ComplementaryLemmas.TransferMaps.circleData`: the data for the transfers.
-/

open OrthogonalGSpectrum
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TransferMaps

instance (s : ℕ+) : CompactSpace (rootsOfUnity s) :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (continuous_pow (s : ℕ))).isCompact

/-- The data for the transfers from `μ_s` to the circle. -/
def circleData (s : ℕ+) {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {𝒰 : CoordinateFree.GUniverse Circle U} (h : 𝒰.IsComplete) :
    TransferData (𝓡 1) 𝒰 (rootsOfUnity s) where
  complete := h
  dim := 1
  ρ := 1
  continuous_ρ := continuous_const
  tangent := rootsTangent s
  slice := rootsSlice s

end ComplementaryLemmas.TransferMaps
