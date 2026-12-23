/-
The ideles of the automorphisms of the complex numbers.
-/
import Canon.Lemmas.Algebra.RootOfUnityAutomorphism
import Canon.Lemmas.ComplementaryLemmas.ClassField.CyclotomicIdele
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The ideles of the automorphisms of the complex numbers

An automorphism of the complex numbers acts on the roots of unity through a finite idele of `ℚ`.
Modulo `ℚ` and an open subgroup every finite idele arises in this way.

* `ComplementaryLemmas.CyclotomicIdele.exists_inv_mul_cyclotomicIdele_mem`
-/

open IsDedekindDomain HeightOneSpectrum Rat.HeightOneSpectrum

namespace ComplementaryLemmas.CyclotomicIdele

/-- The complex numbers have enough roots of unity. -/
instance hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  have : NeZero (n : ℂ) := NeZero.charZero
  inferInstance

/-- Every finite idele of `ℚ` is the idele of an automorphism of the complex numbers modulo `ℚ` and
an open subgroup. -/
theorem exists_inv_mul_cyclotomicIdele_mem {U : Subgroup (FiniteAdeleRing ℤ ℚ)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing ℤ ℚ)ˣ))
    (hQ : ∀ x : ℚˣ, FiniteAdeleRing.unitEmbedding ℤ ℚ x ∈ U) (a : (FiniteAdeleRing ℤ ℚ)ˣ) :
    ∃ σ : ℂ ≃+* ℂ, a⁻¹ * cyclotomicIdele ℂ σ ∈ U := by
  classical
  obtain ⟨x, hx⟩ := exists_valuation_eq_finiteIdele a
  obtain ⟨u, hu⟩ := exists_padicIdele_eq (inv_mul_mem_integralUnits hx)
  obtain ⟨S, n, hS⟩ := exists_forall_padicIdele_mem hU
  have hn (q) : (primesEquiv q : ℕ) ^ n q ≠ 0 := pow_ne_zero _ (primesEquiv q).2.ne_zero
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset
    (fun q => (PadicInt.toZModPow (n q) (u q : ℤ_[primesEquiv q])).val)
    (fun q => (primesEquiv q : ℕ) ^ n q) S (fun q _ => hn q)
    fun q _ q' _ hqq' => Nat.coprime_pow_primes _ _ (primesEquiv q).2 (primesEquiv q').2
      fun h => hqq' (primesEquiv.injective (Subtype.ext h))
  have hm' (q) (hq : q ∈ S) : (m : ZMod ((primesEquiv q : ℕ) ^ n q)) =
      PadicInt.toZModPow (n q) (u q : ℤ_[primesEquiv q]) := by
    have := NeZero.mk (hn q)
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 (hm q hq), ZMod.natCast_zmod_val]
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_forall_map_eq_pow
    (Finset.prod_ne_zero_iff.2 fun q _ => hn q) (M := ∏ q ∈ S, (primesEquiv q : ℕ) ^ n q) (u := m)
    (Nat.Coprime.prod_right fun q hq => (ZMod.isUnit_iff_coprime _ _).1 (by
      rw [hm' q hq]
      exact (u q).isUnit.map _))
  have h1 := hS (u⁻¹ * fun q => cyclotomicCharacter ℂ (primesEquiv q) σ) fun q hq => by
    have h2 : PadicInt.toZModPow (n q) (cyclotomicCharacter ℂ (primesEquiv q) σ :
        ℤ_[primesEquiv q]) = m := toZModPow_cyclotomicCharacter fun t ht => hσ t (by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q => (primesEquiv q : ℕ) ^ n q) hq
      rw [hk, pow_mul, ht, one_pow])
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, map_mul, h2, hm' q hq, ← map_mul, Units.inv_mul,
      map_one]
  rw [map_mul, map_inv, hu, mul_inv_rev, inv_inv, mul_right_comm] at h1
  exact ⟨σ, (mul_mem_cancel_right (hQ x)).1 h1⟩

end ComplementaryLemmas.CyclotomicIdele
