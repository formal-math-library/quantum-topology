import Mathlib.RingTheory.Support

/-!
# Supports inside the vanishing locus of a set of scalars

The support of a module lies in the vanishing locus of a set `σ` of ring elements exactly when
every element of the module is killed by some power of each element of `σ`. With `σ` the classes
of degree two, this turns “singular support in the zero section” into nilpotence.

* `Module.support_subset_zeroLocus_iff`: the criterion, with no finiteness hypothesis.
* `Module.support_subset_zeroLocus_iff_of_forall_smul`: if one element controls all scalars, it is
  enough to test that element.
-/

namespace Module

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

/-- The support lies in the vanishing locus of `σ` iff every element is killed by a power of each
element of `σ`. -/
theorem support_subset_zeroLocus_iff {σ : Set S} :
    support S M ⊆ PrimeSpectrum.zeroLocus σ ↔ ∀ s ∈ σ, ∀ m : M, ∃ p : ℕ, s ^ p • m = 0 := by
  constructor
  · intro h s hs m
    by_contra hm
    have hrad : s ∉ Ideal.radical (LinearMap.ker (LinearMap.toSpanSingleton S M m)) :=
      fun ⟨p, hp⟩ => hm ⟨p, hp⟩
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hrad
    simp only [Set.mem_ofPred_eq, not_forall] at hrad
    obtain ⟨q, ⟨hle, hq⟩, hsq⟩ := hrad
    exact hsq (h (mem_support_iff_exists_annihilator.2 ⟨m, by
      rw [Submodule.annihilator_span_singleton]; exact hle⟩ : ⟨q, hq⟩ ∈ support S M) hs)
  · intro h q hq s hs
    obtain ⟨m, hm⟩ := mem_support_iff_exists_annihilator.1 hq
    obtain ⟨p, hp⟩ := h s hs m
    exact q.isPrime.mem_of_pow_mem p
      (hm ((Submodule.mem_annihilator_span_singleton _ _).2 hp))

/-- If every scalar that kills the element `e` kills the whole module, as the identity does in an
endomorphism ring, the support is tested on `e` alone. -/
theorem support_subset_zeroLocus_iff_of_forall_smul {σ : Set S} (e : M)
    (he : ∀ t : S, t • e = 0 → ∀ m : M, t • m = 0) :
    support S M ⊆ PrimeSpectrum.zeroLocus σ ↔ ∀ s ∈ σ, ∃ p : ℕ, s ^ p • e = 0 := by
  rw [support_subset_zeroLocus_iff]
  exact ⟨fun h s hs => h s hs e, fun h s hs m => (h s hs).imp fun p hp => he _ hp m⟩

end Module
