import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Postnikov covers of spectra

The Postnikov cover of a spectrum `E` at an integer level `k` is a spectrum `p≥k E` with a map
`p≥k E → E` that kills the homotopy groups of `E` below the degree `k` and keeps the others
(Schommer-Pries, *Invertible topological field theories*, §7.1). This file states the two
conditions for a map of spectra.

## Main definitions

* `SequentialSpectrum.IsConnectiveCover k f`: the map of spectra `f : X ⟶ E` is a Postnikov cover
  of `E` at the level `k`.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

/-- The map of spectra `f : X ⟶ E` is a Postnikov cover `p≥k E → E` of the spectrum `E` at the
level `k`, also called a `k`-connective cover of `E`: the homotopy groups `π_i X` are trivial for
all integers `i < k`, and the homomorphism `π_i X → π_i E` induced by `f` is an isomorphism for all
integers `i ≥ k`.

See more: schommer-pries-invertible-tft p.53
See more: schommer-pries-invertible-tft p.53 -/
structure IsConnectiveCover (k : ℤ) {X E : SequentialSpectrum.{u}} (f : X ⟶ E) : Prop where
  /-- The homotopy groups of the cover are trivial below the degree `k`. -/
  subsingleton_homotopyGroup : ∀ i : ℤ, i < k → Subsingleton (X.homotopyGroup i)
  /-- The map induces isomorphisms of the homotopy groups from the degree `k` on. -/
  bijective_homotopyGroupMap : ∀ i : ℤ, k ≤ i → Function.Bijective (f.homotopyGroupMap i)

end SequentialSpectrum
