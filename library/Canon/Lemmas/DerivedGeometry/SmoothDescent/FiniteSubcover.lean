import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Finite subfamilies of smooth covers of an affine scheme

A family of smooth algebras over a commutative ring whose spectra jointly cover the spectrum
of the ring has a finite subfamily whose product is smooth and faithfully flat: smooth maps
have open images on spectra, and the spectrum is quasi-compact.  This is how the pullback of a
smooth atlas to an affine point is refined to a single faithfully flat algebra.

## Main results

* `Algebra.exists_finset_range_comap_cover`: finitely many members already cover.
* `Algebra.exists_finset_smooth_faithfullyFlat_pi`: their product is smooth and faithfully flat.
-/

universe u v w

namespace Algebra

variable {R : Type u} [CommRing R] {ι : Type v} {S : ι → Type w} [∀ i, CommRing (S i)]
  [∀ i, Algebra R (S i)]

/-- Flat, finitely presented algebras whose spectra jointly cover the spectrum of `R` cover it
with finitely many of them. -/
theorem exists_finset_range_comap_cover [∀ i, Module.Flat R (S i)]
    [∀ i, Algebra.FinitePresentation R (S i)]
    (h : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i)))) :
    ∃ s : Finset ι, ∀ p : PrimeSpectrum R,
      ∃ i ∈ s, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i))) := by
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (X := PrimeSpectrum R)
    (fun p => Set.range (PrimeSpectrum.comap (algebraMap R (S (h p).choose))))
    (fun p => (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
      ).mem_nhds (h p).choose_spec)
  classical
  refine ⟨s.image fun p => (h p).choose, fun p => ?_⟩
  obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ p))
  exact ⟨_, Finset.mem_image_of_mem _ hq, hp⟩

/-- A smooth family of algebras whose spectra jointly cover the spectrum of `R` has a finite
subfamily whose product is smooth and faithfully flat over `R`. -/
theorem exists_finset_smooth_faithfullyFlat_pi [∀ i, Algebra.Smooth R (S i)]
    (h : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (S i)))) :
    ∃ s : Finset ι, Algebra.Smooth R (∀ i : s, S i) ∧
      Module.FaithfullyFlat R (∀ i : s, S i) := by
  obtain ⟨s, hs⟩ := exists_finset_range_comap_cover h
  have : Algebra.Smooth R (∀ i : s, S i) := ⟨inferInstance, inferInstance⟩
  refine ⟨s, this, Module.FaithfullyFlat.of_comap_surjective fun p => ?_⟩
  obtain ⟨i, hi, q, hq⟩ := hs p
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i : s => S i) ⟨i, hi⟩) q, ?_⟩
  rw [← hq, ← PrimeSpectrum.comap_comp_apply]
  rfl

end Algebra
