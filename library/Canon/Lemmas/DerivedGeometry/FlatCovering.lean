import Canon.DerivedGeometry.Etale

/-!
# Coverings of the flat topology

A map of affine derived schemes is a covering of the flat topology if it is flat and every point of
the target comes from a point of the source.  These are the faithfully flat maps of algebras.

## Main results

* `DerivedGeometry.animatedAlgebras.isFaithfullyFlat_iff_forall_exists_comap`
-/

universe u

open Simplicial

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- **The coverings of the flat topology**: a map `A → B` of animated algebras is faithfully flat if
and only if it is flat and each point of the spectrum of `π₀ A` is the image of a point of that of
`π₀ B`. -/
theorem isFaithfullyFlat_iff_forall_exists_comap {e : (animatedAlgebras k) _⦋1⦌} :
    IsFaithfullyFlat e ↔ IsFlat e ∧ ∀ p, ∃ q, PrimeSpectrum.comap (piZeroMap e) q = p := by
  rw [IsFaithfullyFlat, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  exact and_congr_right fun h => and_iff_right h.1

end DerivedGeometry.animatedAlgebras
