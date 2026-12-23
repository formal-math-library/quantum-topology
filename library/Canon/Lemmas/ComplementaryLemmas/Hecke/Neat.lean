import Canon.Lemmas.ComplementaryLemmas.Hecke.Level
import Mathlib.GroupTheory.OrderOfElement

/-!
# The level `K(6)` contains no torsion of `GL_n(F)`

Let `F` be a number field.  A matrix `γ ≠ 1` of `GL_n(F)` of finite order has no conjugate in the
principal congruence subgroup `K(6)` of `GL_n(𝔸_{F,f})`.
-/

open IsDedekindDomain HeightOneSpectrum NumberField

namespace ComplementaryLemmas.Level

/-- Let `A` be a local ring and `p` a prime that is a unit in `A`. A matrix over `A` that is
congruent to `1` modulo the maximal ideal and has the `p`-th power `1` is the identity. -/
theorem eq_one_of_pow_eq_one_of_isUnit {A : Type*} [CommRing A] [IsLocalRing A] {n p : ℕ}
    (hp : IsUnit (p : A)) {M : Matrix (Fin n) (Fin n) A}
    (hM : M.map (IsLocalRing.residue A) = 1) (h : M ^ p = 1) : M = 1 := by
  have h1 : (M - 1) * ∑ k ∈ Finset.range p, M ^ k = 0 := by
    rw [mul_geom_sum, h, sub_self]
  have h2 : IsUnit (∑ k ∈ Finset.range p, M ^ k) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_of_map_unit (IsLocalRing.residue A) _ ?_
    rw [RingHom.map_det, map_sum]
    simp only [map_pow, RingHom.mapMatrix_apply, hM, one_pow, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul (IsLocalRing.ResidueField A), Matrix.det_smul, Matrix.det_one,
      mul_one, ← map_natCast (IsLocalRing.residue A)]
    exact (hp.map _).pow _
  exact sub_eq_zero.1 (h2.mul_left_eq_zero.1 h1)

variable {F : Type*} [Field F] [NumberField F]

/-- Every prime number `ℓ` lies in the maximal ideal of some finite place. -/
theorem exists_natCast_mem {l : ℕ} (hl : l.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal := by
  have := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hl).irreducible
  obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F)
    (Ideal.span {(l : ℤ)})
  have hl' : (l : 𝓞 F) ∈ P := by
    have := (Ideal.mem_of_liesOver P (Ideal.span {(l : ℤ)}) l).1 (Ideal.mem_span_singleton_self _)
    rwa [map_natCast] at this
  refine ⟨⟨P, hP.isPrime, fun h0 => ?_⟩, hl'⟩
  rw [h0, Ideal.mem_bot, Nat.cast_eq_zero] at hl'
  exact hl.ne_zero hl'

/-- A natural number in the maximal ideal of a finite place is no unit at this place. -/
theorem not_isUnit_natCast {v : HeightOneSpectrum (𝓞 F)} {l : ℕ} (hv : (l : 𝓞 F) ∈ v.asIdeal) :
    ¬ IsUnit (l : v.adicCompletionIntegers F) := fun hu => by
  have e : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F l)) =
      v.valuation F (algebraMap (𝓞 F) F l) := v.valuedAdicCompletion_eq_valuation' _
  have e₁ : v.valuation F (algebraMap (𝓞 F) F l) < 1 := (v.valuation_lt_one_iff_mem l).2 hv
  have e₂ : Valued.v ((l : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 :=
    adicCompletionIntegers.isUnit_iff_valued_eq_one.1 hu
  rw [← e, map_natCast, map_natCast] at e₁
  exact e₁.ne e₂

/-- A natural number prime to one in the maximal ideal of a finite place is a unit there. -/
theorem isUnit_natCast {v : HeightOneSpectrum (𝓞 F)} {l p : ℕ} (hv : (l : 𝓞 F) ∈ v.asIdeal)
    (h : l.Coprime p) : IsUnit (p : v.adicCompletionIntegers F) := by
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 h
  have e := congrArg (Int.cast : ℤ → v.adicCompletionIntegers F) hxy
  push_cast at e
  obtain hu | hu := IsLocalRing.isUnit_or_isUnit_of_add_one e
  · exact (not_isUnit_natCast hv (isUnit_of_mul_isUnit_right hu)).elim
  · exact isUnit_of_mul_isUnit_right hu

/-- Let the number `l`, in the maximal ideal of the place `v`, divide `N` and be prime to `p`. A
matrix `g` in `K(N)` with `g ^ p = 1` is `1` at the place `v`. -/
theorem map_component_eq_one {n N p l : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (hv : (l : 𝓞 F) ∈ v.asIdeal) (hlN : l ∣ N) (hlp : l.Coprime p)
    {g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hg : g ∈ principalLevel F n N) (h : g ^ p = 1) :
    Matrix.GeneralLinearGroup.map (component v) g = 1 := by
  obtain ⟨⟨B, hB, hBg⟩, -⟩ := hg
  let C : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun i j => ⟨B i j v, hB i j v⟩
  let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
    1 + (N : v.adicCompletionIntegers F) • C
  let φ := (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).mapMatrix (m := Fin n)
  have hC : φ C = (component v).mapMatrix B := rfl
  have h1 : φ M = (Matrix.GeneralLinearGroup.map (component v) g).1 := by
    refine Eq.trans ?_ (congrArg (component v).mapMatrix hBg)
    rw [map_add, map_add, map_one, map_one, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_nsmul, hC]
  have hφ : Function.Injective φ := Matrix.map_injective Subtype.val_injective
  have h2 : M = 1 := by
    refine eq_one_of_pow_eq_one_of_isUnit (isUnit_natCast hv hlp) ?_ (hφ ?_)
    · have hN0 : IsLocalRing.residue (v.adicCompletionIntegers F) N = 0 := by
        obtain ⟨k, rfl⟩ := hlN
        rw [Nat.cast_mul, map_mul, (IsLocalRing.residue_eq_zero_iff _).2
          ((IsLocalRing.mem_maximalIdeal _).2 (not_isUnit_natCast hv)), zero_mul]
      change (IsLocalRing.residue (v.adicCompletionIntegers F)).mapMatrix M = 1
      rw [map_add, map_one, Nat.cast_smul_eq_nsmul, map_nsmul,
        ← Nat.cast_smul_eq_nsmul (IsLocalRing.ResidueField (v.adicCompletionIntegers F)),
        ← map_natCast (IsLocalRing.residue (v.adicCompletionIntegers F)), hN0, zero_smul, add_zero]
    · rw [map_pow, h1, map_one, ← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one]
  exact Units.ext (by rw [← h1, h2, map_one, Units.val_one])

/-- A matrix of `GL_n(F)` of finite order has no conjugate in `K(N)` if `6` divides `N`, unless it
is the identity. -/
theorem eq_one_of_isOfFinOrder {n N : ℕ} (hN : 6 ∣ N) {γ : GL (Fin n) F}
    {b : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hγ : b⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F _) γ * b ∈ principalLevel F n N)
    (h : IsOfFinOrder γ) : γ = 1 := by
  by_contra h1
  obtain ⟨p, hp, hpγ⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 h1)
  obtain ⟨l, hl, hlN, hlp⟩ : ∃ l : ℕ, l.Prime ∧ l ∣ N ∧ l.Coprime p := by
    obtain rfl | h2 := eq_or_ne p 2
    · exact ⟨3, Nat.prime_three, (by norm_num : 3 ∣ 6).trans hN, by norm_num⟩
    · exact ⟨2, Nat.prime_two, (by norm_num : 2 ∣ 6).trans hN,
        (Nat.coprime_primes Nat.prime_two hp).2 h2.symm⟩
  obtain ⟨v, hv⟩ := exists_natCast_mem (F := F) hl
  have hord : orderOf (γ ^ (orderOf γ / p)) = p := orderOf_pow_orderOf_div h.orderOf_pos.ne' hpγ
  have hc : ∀ (x : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) (k : ℕ), (b⁻¹ * x * b) ^ k =
      b⁻¹ * x ^ k * b := fun x k => by
    simpa using conj_pow (i := k) (a := b⁻¹) (b := x)
  have h2 := pow_mem hγ (orderOf γ / p)
  rw [hc, ← map_pow] at h2
  generalize γ ^ (orderOf γ / p) = δ at hord h2
  have hδ : δ ^ p = 1 := hord ▸ pow_orderOf_eq_one δ
  have h3 := map_component_eq_one hv hlN hlp h2 (by
    rw [hc, ← map_pow, hδ, map_one, mul_one, inv_mul_cancel])
  rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h3
  have h4 : δ = 1 := Units.ext (Matrix.ext fun i j =>
    (algebraMap F (v.adicCompletion F)).injective (by
      have h5 := congrArg (fun g => g.1 i j) h3
      refine h5.trans ?_
      simp [Matrix.one_apply, apply_ite]))
  rw [h4, orderOf_one] at hord
  exact hp.one_lt.ne hord

end ComplementaryLemmas.Level
