import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.QuasiIsomorphism
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Locality

/-!
# The amplitude conditions, prime by prime

Exactness of the linear complex above degree one after tensor products is invariant under maps
bijective on homology. It and finite generation of the homology in degree one hold as soon as
they hold near every prime of `H₀`.

## Main results

* `DerivedGeometry.Amplitude.isExactAfterTensor_iff`: invariance;
* `DerivedGeometry.Localisation.conditions_of_forall_prime`: locality.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} (G : FreeGenerators A)

namespace Amplitude

/-- Exactness after tensor products is invariant under maps bijective on homology. -/
theorem isExactAfterTensor_iff {φ : B ⟶ A} (GB : FreeGenerators B)
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c) :
    IsExactAfterTensor GB ↔ IsExactAfterTensor G :=
  ⟨fun h => isExactAfterTensor G ((linearDWith_exact_iff G GB hinj hsurj).1
      fun N _ _ _ hd => h.exists_linearDWith N hd),
    fun h => isExactAfterTensor GB ((linearDWith_exact_iff G GB hinj hsurj).2
      fun N _ _ _ hd => h.exists_linearDWith N hd)⟩

end Amplitude

namespace Localisation

open Amplitude

/-- **The amplitude conditions are local**: they hold if near every prime of `H₀` they hold after
inverting some cycle. -/
theorem conditions_of_forall_prime
    (h : ∀ p : Ideal A.zeroHomology, p.IsPrime → ∃ a : A.zeroCycles, A.toZeroHomology a ∉ p ∧
      IsExactAfterTensor (generators a G) ∧ IsFiniteDegreeOne (generators a G)) :
    IsExactAfterTensor G ∧ IsFiniteDegreeOne G := by
  classical
  choose a hap hexact hfin using fun p : PrimeSpectrum A.zeroHomology => h p.asIdeal p.isPrime
  have htop : Ideal.span (Set.range fun p => A.toZeroHomology (a p)) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hap ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  refine ⟨isExactAfterTensor_of_span G a htop hexact, ?_⟩
  obtain ⟨s, hs, hstop⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  choose q hq using fun z : {z // z ∈ s} => hs z.2
  refine isFiniteDegreeOne_of_span G (fun z => a (q z)) (top_le_iff.1 ?_) fun z => hfin (q z)
  rw [← hstop, Ideal.span_le]
  exact fun z hz => Ideal.subset_span ⟨⟨z, hz⟩, hq ⟨z, hz⟩⟩

end Localisation

end DerivedGeometry
