import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Finite subfamilies of étale covering families

The spectrum of an étale algebra maps to an open part of the spectrum of the ring, and the latter is
compact.  So a family of étale algebras whose spectra together cover that of the ring has a finite
subfamily with this property.

## Main results

* `ComplementaryLemmas.isOpenMap_comap_of_etale`
* `ComplementaryLemmas.exists_finset_forall_mem_range_comap`
-/

namespace ComplementaryLemmas

variable {R : Type*} [CommRing R]

/-- The map of spectra of an étale map of rings is open. -/
theorem isOpenMap_comap_of_etale {S : Type*} [CommRing S] {f : R →+* S} (hf : f.Etale) :
    IsOpenMap (PrimeSpectrum.comap f) := by
  algebraize [f]
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

/-- If the spectra of a family of étale algebras cover that of the ring, then so do those of
finitely many of them. -/
theorem exists_finset_forall_mem_range_comap {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]
    {f : ∀ i, R →+* S i} (hf : ∀ i, (f i).Etale)
    (h : ∀ q : PrimeSpectrum R, ∃ i, q ∈ Set.range (PrimeSpectrum.comap (f i))) :
    ∃ s : Finset ι, ∀ q : PrimeSpectrum R, ∃ i ∈ s, q ∈ Set.range (PrimeSpectrum.comap (f i)) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i => Set.range (PrimeSpectrum.comap (f i)))
    (fun i => (isOpenMap_comap_of_etale (hf i)).isOpen_range)
    (fun q _ => Set.mem_iUnion.2 (h q))
  exact ⟨s, fun q => by simpa only [Set.mem_iUnion, exists_prop] using hs (Set.mem_univ q)⟩

end ComplementaryLemmas
