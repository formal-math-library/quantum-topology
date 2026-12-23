import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IsGaloisGroup.Basic

/-!
# The ring of invariants of a discrete valuation ring

If a finite group acts on a discrete valuation ring, the ring of invariants is a discrete valuation
ring.
-/

open IsLocalRing IsDiscreteValuationRing

namespace ComplementaryLemmas.LocalGalois

/-- The ring of invariants `B` of a finite group acting on a discrete valuation ring `C` is a
discrete valuation ring. -/
theorem isDiscreteValuationRing_of_isInvariant (B C H : Type*) [CommRing B] [IsDomain B]
    [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra B C] [FaithfulSMul B C] [Group H]
    [Finite H] [MulSemiringAction H C] [SMulCommClass H B C] [Algebra.IsInvariant B C H] :
    IsDiscreteValuationRing B := by
  have hinj := FaithfulSMul.algebraMap_injective B C
  -- an element of `B` divides another if it does so in `C`
  have hdvd : ∀ a b : B, a ≠ 0 → algebraMap B C a ∣ algebraMap B C b → a ∣ b := by
    rintro a b ha ⟨c, hc⟩
    have ha' : algebraMap B C a ≠ 0 := (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨d, rfl⟩ := Algebra.IsInvariant.isInvariant (A := B) (G := H) c fun h =>
      mul_left_cancel₀ ha' (by rw [← hc, ← smul_algebraMap h b, hc, smul_mul', smul_algebraMap])
    exact ⟨d, hinj (by rw [hc, map_mul])⟩
  have hunit : ∀ b : B, IsUnit (algebraMap B C b) → IsUnit b := fun b hb =>
    isUnit_of_dvd_one (hdvd b 1 (by rintro rfl; simp at hb) (by rw [map_one]; exact hb.dvd))
  have hval : ∀ b : B, b ≠ 0 → ∃ n : ℕ, addVal C (algebraMap B C b) = n := fun b hb =>
    (ENat.ne_top_iff_exists.1 fun h => hb (hinj (by
      rw [addVal_eq_top_iff.1 h, map_zero]))).imp fun _ => Eq.symm
  -- choose a nonunit of least valuation
  have hex : ∃ n : ℕ, ∃ b : B, b ≠ 0 ∧ ¬ IsUnit b ∧ addVal C (algebraMap B C b) = n := by
    have : Fintype H := Fintype.ofFinite H
    obtain ⟨ϖ, hϖ⟩ := exists_irreducible C
    obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := B) (G := H) (∏ h : H, h • ϖ)
      (Finset.smul_prod_perm ϖ)
    have h0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Finset.prod_eq_zero_iff] at hb
      obtain ⟨h, -, hh⟩ := hb
      exact hϖ.ne_zero ((smul_eq_zero_iff_eq h).1 hh)
    obtain ⟨n, hn⟩ := hval b h0
    refine ⟨n, b, h0, fun hu => hϖ.not_isUnit (isUnit_of_dvd_unit ?_ (hu.map (algebraMap B C))), hn⟩
    rw [hb]
    exact (one_smul H ϖ).symm.dvd.trans
      (Finset.dvd_prod_of_mem (fun h : H => h • ϖ) (Finset.mem_univ 1))
  classical
  obtain ⟨ϖ, h0, hϖ, hn⟩ := Nat.find_spec hex
  have hmin : ∀ b : B, b ≠ 0 → ¬ IsUnit b → ∀ m : ℕ, addVal C (algebraMap B C b) = m →
      Nat.find hex ≤ m := fun b hb hb' m hm => Nat.find_min' hex ⟨b, hb, hb', hm⟩
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => hϖ (hunit _ (addVal_eq_zero_iff.1
    (by rw [hn, h, Nat.cast_zero])))
  refine ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, ⟨hϖ, fun a b hab => ?_⟩, fun {x} hx => ?_⟩
  · by_contra! h
    have ha : a ≠ 0 := by rintro rfl; exact h0 (by rw [hab, zero_mul])
    have hb : b ≠ 0 := by rintro rfl; exact h0 (by rw [hab, mul_zero])
    obtain ⟨m, hm⟩ := hval a ha
    obtain ⟨m', hm'⟩ := hval b hb
    have h1 := hmin a ha h.1 m hm
    have h2 := hmin b hb h.2 m' hm'
    rw [hab, map_mul, addVal_mul, hm, hm'] at hn
    have h3 : m + m' = Nat.find hex := by exact_mod_cast hn
    omega
  · obtain ⟨m, hm⟩ := hval x hx
    induction m using Nat.strong_induction_on generalizing x with | _ m ih
    by_cases hu : IsUnit x
    · exact ⟨0, by rw [pow_zero]; exact (associated_one_iff_isUnit.2 hu).symm⟩
    obtain ⟨y, rfl⟩ := hdvd ϖ x h0 (addVal_le_iff_dvd.1 (by
      rw [hn, hm]
      exact_mod_cast hmin x hx hu m hm))
    have hy := right_ne_zero_of_mul hx
    obtain ⟨m', hm'⟩ := hval y hy
    rw [map_mul, addVal_mul, hn, hm'] at hm
    have h3 : Nat.find hex + m' = m := by exact_mod_cast hm
    obtain ⟨n, hn'⟩ := ih m' (by omega) hy hm'
    exact ⟨n + 1, by rw [pow_succ']; exact hn'.mul_left ϖ⟩

end ComplementaryLemmas.LocalGalois
