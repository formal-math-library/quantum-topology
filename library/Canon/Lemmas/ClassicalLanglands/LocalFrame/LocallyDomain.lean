import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Rings that are locally domains

A Noetherian ring whose localization at a prime is a domain becomes a domain after inverting an
element outside the prime.

## Main results

* `DerivedGeometry.exists_away_isDomain`.
-/

universe u

noncomputable section

namespace DerivedGeometry

/-- If the localization of a Noetherian ring at a prime is a domain, so is the localization away
from some element outside the prime. -/
theorem exists_away_isDomain {A : Type u} [CommRing A] [IsNoetherianRing A] (p : Ideal A)
    [p.IsPrime] [IsDomain (Localization.AtPrime p)] :
    ∃ g ∉ p, ∀ (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away g S], IsDomain S := by
  classical
  let φ := algebraMap A (Localization.AtPrime p)
  have hq : ∀ a ∈ RingHom.ker φ, ∃ s : A, s ∉ p ∧ s * a = 0 := fun a ha => by
    obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ a).1 ha
    exact ⟨s, hs, h⟩
  obtain ⟨t, ht⟩ := (inferInstance : IsNoetherian A A).noetherian (RingHom.ker φ)
  choose! s hs hsa using fun a (ha : a ∈ t) => hq a (ht ▸ Submodule.subset_span ha)
  have hg : ∏ a ∈ t, s a ∉ p := fun h => by
    obtain ⟨a, ha, hap⟩ := (inferInstance : p.IsPrime).prod_mem_iff.1 h
    exact hs a ha hap
  refine ⟨∏ a ∈ t, s a, hg, fun S _ _ _ => ?_⟩
  have hker : ∀ a, algebraMap A S a = 0 ↔ φ a = 0 := fun a => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (∏ a ∈ t, s a)) _ a).1 h
      exact (IsLocalization.map_eq_zero_iff p.primeCompl _ a).2
        ⟨⟨_, fun hp => hg ((inferInstance : p.IsPrime).mem_of_pow_mem n hp)⟩, hn⟩
    · refine (IsLocalization.map_eq_zero_iff (Submonoid.powers (∏ a ∈ t, s a)) _ a).2
        ⟨⟨_, Submonoid.mem_powers _⟩, ?_⟩
      have ha : a ∈ Submodule.span A (t : Set A) := ht ▸ RingHom.mem_ker.2 h
      show (∏ a ∈ t, s a) * a = 0
      clear h
      induction ha using Submodule.span_induction with
      | mem b hb => rw [← Finset.prod_erase_mul _ _ (Finset.mem_coe.1 hb), mul_assoc,
          hsa b hb, mul_zero]
      | zero => rw [mul_zero]
      | add b c _ _ hb hc => rw [mul_add, hb, hc, add_zero]
      | smul r b _ hb => rw [smul_eq_mul, mul_left_comm, hb, mul_zero]
  have : Nontrivial S := nontrivial_of_ne 1 0 fun h =>
    one_ne_zero ((map_one φ).symm.trans ((hker 1).1 ((map_one _).trans h)))
  have : NoZeroDivisors S := ⟨fun {x y} hxy => by
    obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj (Submonoid.powers (∏ a ∈ t, s a)) x
    obtain ⟨⟨b, v⟩, hv⟩ := IsLocalization.surj (Submonoid.powers (∏ a ∈ t, s a)) y
    have h : φ a * φ b = 0 := by
      rw [← map_mul]
      refine (hker _).1 ?_
      rw [map_mul, ← hu, ← hv, mul_mul_mul_comm, hxy, zero_mul]
    refine (mul_eq_zero.1 h).imp (fun ha => ?_) fun hb => ?_
    · exact (IsLocalization.map_units S u).mul_left_eq_zero.1 (hu.trans ((hker a).2 ha))
    · exact (IsLocalization.map_units S v).mul_left_eq_zero.1 (hv.trans ((hker b).2 hb))⟩
  exact NoZeroDivisors.to_isDomain S

end DerivedGeometry
