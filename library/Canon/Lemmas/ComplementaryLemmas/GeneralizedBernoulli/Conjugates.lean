import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.CarlitzDenominator
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Conjugates of generalised Bernoulli numbers

Let `χ ≠ 1` be a primitive Dirichlet character and `n` a positive integer with `χ(-1) = (-1) ^ n`.
The product of the `X - d B_{n,ψ} / n`, over the powers `ψ` of `χ` with exponent prime to the order
of `χ`, has integral coefficients. Here `d` is Carlitz's denominator of `ψ`.

See more: Stein, *Modular Forms: A Computational Approach*, §5.2.2.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.exists_map_eq_prod_galoisConjugates`: this statement.
-/

open Polynomial

namespace ComplementaryLemmas.GeneralizedBernoulli

section Field

variable (k : Type*) [Field k] [CharZero k] [Algebra k ℂ]

/-- The field of the complex numbers that are algebraic over a field `k`. -/
noncomputable abbrev algNum : IntermediateField k ℂ := algebraicClosure k ℂ

variable {k}

/-- An automorphism over `k` of the field of algebraic numbers raises the roots of unity of order
dividing `m` to a power, with an exponent prime to `m`. -/
theorem exists_pow_eq (s : algNum k ≃ₐ[k] algNum k) {m : ℕ} (hm : m ≠ 0) :
    ∃ c : ℕ, c.Coprime m ∧ ∀ z : algNum k, z ^ m = 1 → s z = z ^ c := by
  have : NeZero m := ⟨hm⟩
  have : IsAlgClosed (algNum k) := IsAlgClosure.isAlgClosed k
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (algNum k) m
  obtain ⟨c, -, hc, hcw⟩ := hw.isPrimitiveRoot_iff.1 (hw.map_of_injective s.injective)
  refine ⟨c, hc, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hw.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hcw, pow_right_comm]

/-- A product of factors `X - v`, over finitely many algebraic numbers permuted by every
automorphism over `k` of the field of algebraic numbers, has its coefficients in `k`. -/
theorem exists_map_eq_prod {ι : Type*} (t : Finset ι) (v : ι → algNum k)
    (h : ∀ s : algNum k ≃ₐ[k] algNum k, ∏ i ∈ t, (X - C (s (v i))) = ∏ i ∈ t, (X - C (v i))) :
    ∃ Q : k[X], Q.map (algebraMap k ℂ) = ∏ i ∈ t, (X - C (v i : ℂ)) := by
  set P : (algNum k)[X] := ∏ i ∈ t, (X - C (v i)) with hP
  have hPmap : P.map (algebraMap (algNum k) ℂ) = ∏ i ∈ t, (X - C (v i : ℂ)) := by
    rw [hP, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub, map_X, map_C]; rfl
  rw [← hPmap, ← mem_lifts, lifts_iff_coeff_lifts]
  intro j
  have hfix : ∀ s : algNum k ≃ₐ[k] algNum k, s (P.coeff j) = P.coeff j := fun s => by
    have hs : P.map (s : algNum k →+* algNum k) = P := by
      nth_rw 1 [hP]
      rw [Polynomial.map_prod, ← h s]
      exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_sub, map_X, map_C]; rfl
    have := congrArg (fun f => f.coeff j) hs
    simpa [coeff_map] using this
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  refine ⟨q, ?_⟩
  rw [coeff_map, ← hq]
  rfl

end Field

/-- A product of factors `X - v`, over finitely many algebraic integers, has integral coefficients
if it has rational coefficients. -/
theorem exists_int_map_eq_prod {ι : Type*} (t : Finset ι) (v : ι → ℂ)
    (hv : ∀ i ∈ t, IsIntegral ℤ (v i)) {P : ℚ[X]}
    (hP : P.map (algebraMap ℚ ℂ) = ∏ i ∈ t, (X - C (v i))) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom ℂ) = ∏ i ∈ t, (X - C (v i)) := by
  have hmem : P.map (algebraMap ℚ ℂ) ∈ lifts (algebraMap (integralClosure ℤ ℂ) ℂ) := by
    rw [hP]
    exact prod_mem fun i hi => (mem_lifts _).2 ⟨X - C ⟨v i, hv i hi⟩, by
      rw [Polynomial.map_sub, map_X, map_C]
      rfl⟩
  rw [← hP, ← mem_lifts, lifts_iff_coeff_lifts]
  intro j
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 hmem j
  rw [coeff_map] at hx ⊢
  have hint : IsIntegral ℤ (P.coeff j) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 (hx ▸ x.2)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨y, by rw [← hy]; simp⟩

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- The members of the list of conjugates of `χ` are the powers with exponent prime to its order. -/
theorem mem_galoisConjugates {ψ : DirichletCharacter ℂ N} :
    ψ ∈ χ.galoisConjugates ↔ ∃ a : ℕ, a.Coprime (orderOf χ) ∧ χ ^ a = ψ := by
  classical
  rw [DirichletCharacter.galoisConjugates, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a % orderOf χ, Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.mod_lt _ (orderOf_pos χ)), ?_⟩, pow_mod_orderOf χ a⟩
    rwa [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The power map with an exponent prime to the order of `χ` permutes the conjugates of `χ`. -/
theorem prod_galoisConjugates_pow {M : Type*} [CommMonoid M] {c : ℕ} (hc : c.Coprime (orderOf χ))
    (f : DirichletCharacter ℂ N → M) :
    ∏ ψ ∈ χ.galoisConjugates, f (ψ ^ c) = ∏ ψ ∈ χ.galoisConjugates, f ψ := by
  obtain ⟨d, hd⟩ := exists_pow_eq_self_of_coprime hc
  have hinv : ∀ ψ ∈ χ.galoisConjugates, (ψ ^ c) ^ d = ψ := fun ψ hψ => by
    obtain ⟨a, -, rfl⟩ := mem_galoisConjugates.1 hψ
    rw [pow_right_comm χ, pow_right_comm (χ ^ c), hd]
  have hmaps : Set.MapsTo (· ^ c) (χ.galoisConjugates : Set (DirichletCharacter ℂ N))
      χ.galoisConjugates := fun ψ hψ => by
    obtain ⟨a, ha, rfl⟩ := mem_galoisConjugates.1 hψ
    exact mem_galoisConjugates.2 ⟨a * c, ha.mul_left hc, pow_mul χ a c⟩
  have hinj : Set.InjOn (· ^ c) (χ.galoisConjugates : Set (DirichletCharacter ℂ N)) :=
    fun ψ hψ φ hφ h => by
      have h' : (ψ ^ c) ^ d = (φ ^ c) ^ d := congrArg (· ^ d) h
      rwa [hinv ψ hψ, hinv φ hφ] at h'
  exact Finset.prod_nbij (· ^ c) hmaps hinj
    (Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl) fun _ _ => rfl

variable [NeZero N] {n : ℕ} {k : Type*} [Field k] [Algebra k ℂ]

variable (k) in
/-- The value of a character at a class, as an algebraic number. -/
noncomputable def charValue (χ : DirichletCharacter ℂ N) (j : ZMod N) : algNum k :=
  ⟨χ j, mem_algebraicClosure_iff'.2 (isIntegral_apply χ j).tower_top⟩

/-- The values of a power of a character. -/
theorem charValue_pow {c m : ℕ} {ψ : DirichletCharacter ℂ N} (hψ : ψ ^ m = 1)
    {s : algNum k ≃ₐ[k] algNum k} (hs : ∀ z : algNum k, z ^ m = 1 → s z = z ^ c) (j : ZMod N) :
    s (charValue k ψ j) = charValue k (ψ ^ c) j := by
  by_cases hj : IsUnit j
  · obtain ⟨u, rfl⟩ := hj
    have h1 : charValue k ψ u ^ m = 1 := Subtype.ext (by
      have := congrArg (fun φ => φ (u : ZMod N)) hψ
      simpa [charValue, MulChar.pow_apply_coe] using this)
    rw [hs _ h1]
    exact Subtype.ext (by simp [charValue, MulChar.pow_apply_coe])
  · have h0 : ∀ φ : DirichletCharacter ℂ N, charValue k φ j = 0 := fun φ =>
      Subtype.ext (φ.map_nonunit hj)
    rw [h0, h0, map_zero]

variable (k) in
/-- The product of the `X - d B_{n,ψ} / n` over the conjugates `ψ` of `χ` has its coefficients in
every subfield of the complex numbers. -/
theorem exists_map_eq_prod_of_field [CharZero k] (h : IsPrimitiveOfParity χ n) :
    ∃ Q : k[X], Q.map (algebraMap k ℂ) = ∏ ψ ∈ χ.galoisConjugates,
      (X - C (ψ.carlitzDenominator n / n * ψ.bernoulli n)) := by
  have hN1 : N ≠ 1 := by
    rintro rfl
    exact h.ne_one (DirichletCharacter.level_one χ)
  obtain ⟨a, b, hab⟩ := exists_carlitzDenominator_eq N n hN1
  obtain ⟨q, hq⟩ := exists_bernoulli_eq_sum (NeZero.ne N) n
  set v : DirichletCharacter ℂ N → algNum k := fun ψ =>
    ((a : algNum k) + b * charValue k ψ (1 + N.minFac)) / n *
      ∑ i ∈ Finset.range N, charValue k ψ ((i + 1 : ℕ) : ZMod N) * q i with hv
  have hval : ∀ ψ ∈ χ.galoisConjugates,
      (v ψ : ℂ) = ψ.carlitzDenominator n / n * ψ.bernoulli n := fun ψ hψ => by
    rw [hab ψ (h.of_mem_galoisConjugates hψ).isPrimitive, hq]
    simp [hv, charValue]
  have hprod : ∏ ψ ∈ χ.galoisConjugates, (X - C (ψ.carlitzDenominator n / n * ψ.bernoulli n)) =
      ∏ ψ ∈ χ.galoisConjugates, (X - C (v ψ : ℂ)) :=
    Finset.prod_congr rfl fun ψ hψ => by rw [hval ψ hψ]
  rw [hprod]
  refine exists_map_eq_prod _ v fun s => ?_
  obtain ⟨c, hc, hs⟩ := exists_pow_eq s (orderOf_pos χ).ne'
  rw [← prod_galoisConjugates_pow hc fun ψ => X - C (v ψ)]
  refine Finset.prod_congr rfl fun ψ hψ => ?_
  have hψ1 : ψ ^ orderOf χ = 1 := by
    obtain ⟨i, -, rfl⟩ := mem_galoisConjugates.1 hψ
    rw [pow_right_comm, pow_orderOf_eq_one, one_pow]
  congr 2
  simp only [hv, map_mul, map_div₀, map_add, map_sum, map_ratCast, map_natCast,
    charValue_pow hψ1 hs]

/-- **The characteristic polynomial of `d B_{n,χ} / n`**: the product of the `X - d B_{n,ψ} / n`
over the conjugates `ψ` of `χ` has integral coefficients. -/
theorem exists_map_eq_prod_galoisConjugates (h : IsPrimitiveOfParity χ n) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom ℂ) = ∏ ψ ∈ χ.galoisConjugates,
      (X - C (ψ.carlitzDenominator n / n * ψ.bernoulli n)) := by
  obtain ⟨P, hP⟩ := exists_map_eq_prod_of_field ℚ h
  exact exists_int_map_eq_prod _ _ (fun ψ hψ =>
    isIntegral_carlitzDenominator_div_mul (h.of_mem_galoisConjugates hψ)) hP

end ComplementaryLemmas.GeneralizedBernoulli
