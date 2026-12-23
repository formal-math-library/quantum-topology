import Canon.RingTheory.FormalGroup.FormalAModule.RingOfCurves
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

/-!
# The functional equations of a product of local logarithms

Let places of `A` with the same residue characteristic have residue fields with the same number of
elements, as in the ring of integers of a Galois extension of `ℚ`. Then
`f = Σ aₙXⁿ`, `aₙ = ∏_v π_v^{-r_v(n)}`, satisfies a functional equation at every place.
-/

noncomputable section

open IsDedekindDomain NumberField

namespace ComplementaryLemmas

/-- The multiplicity of `q` in `q m` is one more than in `m`. -/
theorem multiplicity_self_mul {q m : ℕ} (hq : 1 < q) (hm : m ≠ 0) :
    multiplicity q (q * m) = multiplicity q m + 1 := by
  have hf : FiniteMultiplicity q m := Nat.finiteMultiplicity_iff.2 ⟨hq.ne', Nat.pos_of_ne_zero hm⟩
  refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
  · rw [pow_succ']
    exact mul_dvd_mul_left q (pow_multiplicity_dvd q m)
  · rw [pow_succ', Nat.mul_dvd_mul_iff_left (by omega)]
    exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

/-- A factor prime to `r` does not change the multiplicity of `r`. -/
theorem multiplicity_mul_of_coprime {q r m : ℕ} (h : r.Coprime q) (hr : 1 < r) (hm : m ≠ 0) :
    multiplicity r (q * m) = multiplicity r m := by
  have hf : FiniteMultiplicity r m := Nat.finiteMultiplicity_iff.2 ⟨hr.ne', Nat.pos_of_ne_zero hm⟩
  refine multiplicity_eq_of_dvd_of_not_dvd ((pow_multiplicity_dvd r m).mul_left q) ?_
  rw [Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_left _ h)]
  exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

section Dedekind

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- The valuation at `v` of a generator of `P_v`, and of a generator of another `P_w`. -/
theorem valuation_gen {π : HeightOneSpectrum A → A} (hπ : ∀ v, Ideal.span {π v} = v.asIdeal)
    (v w : HeightOneSpectrum A) [Decidable (w = v)] :
    v.valuation K (algebraMap A K (π w)) = if w = v then WithZero.exp (-1) else 1 := by
  split_ifs with h
  · subst h
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    refine w.intValuation_singleton (fun h0 ↦ w.ne_bot ?_) (hπ w).symm
    rw [← hπ w, h0, Ideal.span_singleton_eq_bot]
  · refine (v.valuation_eq_one_iff_notMem (K := K)).2 fun hm ↦ h ?_
    have hle : w.asIdeal ≤ v.asIdeal := by
      rw [← hπ w]
      exact (Ideal.span_singleton_le_iff_mem _).2 hm
    exact HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hle)

variable [Ring.HasFiniteQuotients A]

/-- If places whose residue fields have the same characteristic have residue fields with the same
number of elements, then every choice of generators satisfies the functional equations: at `v` with
`s = ∏_w π_w⁻¹` over the places `w` with `q_w = q_v`. -/
theorem exists_functionalEquation_of_card_eq {π : HeightOneSpectrum A → A}
    (hπ : ∀ v, Ideal.span {π v} = v.asIdeal)
    (hcard : ∀ v w : HeightOneSpectrum A,
      (Nat.card (A ⧸ v.asIdeal)).Coprime (Nat.card (A ⧸ w.asIdeal)) ∨
        Nat.card (A ⧸ v.asIdeal) = Nat.card (A ⧸ w.asIdeal)) (v : HeightOneSpectrum A) :
    ∃ s : K, v.valuation K s = WithZero.exp 1 ∧ ∀ n, v.valuation K
      (PowerSeries.coeff n (placeProductSeries K π) - s * if Nat.card (A ⧸ v.asIdeal) ∣ n then
        PowerSeries.coeff (n / Nat.card (A ⧸ v.asIdeal)) (placeProductSeries K π) else 0) ≤ 1 := by
  classical
  have hplaces (n : ℕ) : {v : HeightOneSpectrum A | Nat.card (A ⧸ v.asIdeal) = n}.Finite :=
    (Ring.HasFiniteQuotients.finite_cardQuot_heightOneSpectrum_le n).subset fun v hv ↦
      (Submodule.cardQuot_apply v.asIdeal).trans_le hv.le
  have hq (w : HeightOneSpectrum A) : 1 < Nat.card (A ⧸ w.asIdeal) := by
    have : Nontrivial (A ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
    have := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    exact Finite.one_lt_card
  set q := Nat.card (A ⧸ v.asIdeal) with hqv
  have hval (w : HeightOneSpectrum A) (h : w ≠ v) : v.valuation K (algebraMap A K (π w))⁻¹ = 1 := by
    rw [map_inv₀, valuation_gen K hπ v w, if_neg h, inv_one]
  refine ⟨∏ w ∈ (hplaces q).toFinset, (algebraMap A K (π w))⁻¹, ?_, fun n ↦ ?_⟩
  · rw [map_prod, Finset.prod_eq_single v (fun w _ h ↦ hval w h)
      (fun h ↦ absurd ((hplaces q).mem_toFinset.2 hqv.symm) h), map_inv₀, valuation_gen K hπ v v,
      if_pos rfl, ← WithZero.exp_neg, neg_neg]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [placeProductSeries]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hn
    have hsupp (k : ℕ) (hk : k ≠ 0) : (Function.mulSupport fun w : HeightOneSpectrum A ↦
        (algebraMap A K (π w))⁻¹ ^ multiplicity (Nat.card (A ⧸ w.asIdeal)) k).Finite := by
      refine ((k.divisors.finite_toSet.biUnion fun d _ ↦ hplaces d)).subset fun w hw ↦ ?_
      have hdvd : Nat.card (A ⧸ w.asIdeal) ∣ k := by
        by_contra h
        exact hw (by simp only [multiplicity_eq_zero.2 h, pow_zero])
      exact Set.mem_biUnion (Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨hdvd, hk⟩)) rfl
    have key : PowerSeries.coeff (q * m) (placeProductSeries K π) =
        (∏ w ∈ (hplaces q).toFinset, (algebraMap A K (π w))⁻¹) *
          PowerSeries.coeff m (placeProductSeries K π) := by
      simp only [placeProductSeries, PowerSeries.coeff_mk, if_neg hn, if_neg hm]
      have hS : (Function.mulSupport fun w : HeightOneSpectrum A ↦
          if Nat.card (A ⧸ w.asIdeal) = q then (algebraMap A K (π w))⁻¹ else 1) ⊆
          (hplaces q).toFinset := fun w hw ↦ by
        rw [Set.Finite.coe_toFinset]
        by_contra h
        exact hw (if_neg h)
      have hprod : ∏ w ∈ (hplaces q).toFinset, (algebraMap A K (π w))⁻¹ =
          ∏ᶠ w : HeightOneSpectrum A,
            if Nat.card (A ⧸ w.asIdeal) = q then (algebraMap A K (π w))⁻¹ else 1 := by
        rw [finprod_eq_prod_of_mulSupport_subset _ hS]
        exact Finset.prod_congr rfl fun w hw ↦ (if_pos ((hplaces q).mem_toFinset.1 hw)).symm
      rw [hprod, ← finprod_mul_distrib (((hplaces q).toFinset.finite_toSet).subset hS) (hsupp m hm)]
      refine finprod_congr fun w ↦ ?_
      split_ifs with hw
      · rw [hw, multiplicity_self_mul (hq v) hm, pow_succ']
      · rw [one_mul, multiplicity_mul_of_coprime ((hcard w v).resolve_right hw) (hq w) hm]
    rw [Nat.mul_div_cancel_left _ (by have := hq v; omega), key, sub_self, map_zero]
    exact zero_le_one
  · rw [mul_zero, sub_zero, placeProductSeries, PowerSeries.coeff_mk, if_neg hn]
    refine finprod_induction (fun x ↦ v.valuation K x ≤ 1) (by rw [map_one]) (fun x y hx hy ↦ ?_)
      fun w ↦ ?_
    · rw [map_mul]
      exact mul_le_one' hx hy
    · rcases eq_or_ne w v with rfl | h
      · rw [multiplicity_eq_zero.2 hd, pow_zero, map_one]
      · rw [map_pow, hval w h, one_pow]

end Dedekind

/-- A prime that divides the number of elements of `A/P_v` lies in `P_v`. -/
theorem natCast_mem_of_dvd_card {A : Type*} [CommRing A] (v : HeightOneSpectrum A)
    [Finite (A ⧸ v.asIdeal)] {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ Nat.card (A ⧸ v.asIdeal)) :
    (ℓ : A) ∈ v.asIdeal := by
  have := Fact.mk hℓ
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' ℓ h
  have hx0 : x ≠ 0 := fun h0 ↦ hℓ.ne_one (by rw [← hx, h0, addOrderOf_zero])
  have hmul : ((ℓ : A ⧸ v.asIdeal)) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have := (mul_eq_zero.1 hmul).resolve_right hx0
  rwa [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem] at this

/-- In the ring of integers of a Galois extension of `ℚ` residue fields of the same characteristic
have the same number of elements. -/
theorem coprime_or_card_eq_of_isGalois (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (v w : HeightOneSpectrum (𝓞 K)) :
    (Nat.card (𝓞 K ⧸ v.asIdeal)).Coprime (Nat.card (𝓞 K ⧸ w.asIdeal)) ∨
      Nat.card (𝓞 K ⧸ v.asIdeal) = Nat.card (𝓞 K ⧸ w.asIdeal) := by
  have hfin (v : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨ℓ, hℓ, hv, hw⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
  have hunder (u : HeightOneSpectrum (𝓞 K)) (hu : ℓ ∣ Nat.card (𝓞 K ⧸ u.asIdeal)) :
      u.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := by
    have hmax : (Ideal.span {(ℓ : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hℓ.ne_zero)).2
        (Nat.prime_iff_prime_int.1 hℓ)).isMaximal
        (by simpa using hℓ.ne_zero)
    refine ⟨hmax.eq_of_le (Ideal.IsPrime.under ℤ u.asIdeal).ne_top ?_⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact natCast_mem_of_dvd_card u hℓ hu
  have := hunder v hv
  have := hunder w hw
  obtain ⟨σ, hσ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(ℓ : ℤ)}) v.asIdeal w.asIdeal Gal(K/ℚ)
  exact Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal
    (MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ) (by rw [← hσ]; rfl)).toEquiv

end ComplementaryLemmas
