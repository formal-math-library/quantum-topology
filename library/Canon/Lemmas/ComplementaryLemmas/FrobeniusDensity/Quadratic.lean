import Canon.Lemmas.ComplementaryLemmas.FrobeniusDensity.Decomposition
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Places over primes that do not split in a quadratic field

Let `K` be a quadratic field inside a number field `F`. The sum of `1 / N(v)` over the places `v` of
`F` over the prime numbers that do not split in `K` converges, since `N(v)` is at least the square
of the prime number, up to finitely many `v`.
-/

open IsDedekindDomain NumberField

namespace ComplementaryLemmas.FrobeniusDensity

section Places

variable (F : Type*) [Field F] [NumberField F]

/-- There are at most as many places over a prime number as the degree of the field. -/
theorem ncard_primesOver_le_finrank (p : Ideal ℤ) [p.IsPrime] :
    (p.primesOver (𝓞 F)).Finite ∧ (p.primesOver (𝓞 F)).ncard ≤ Module.finrank ℤ (𝓞 F) := by
  have hfin : Finite (p.primesOver (𝓞 F)) := Algebra.QuasiFinite.finite_primesOver p
  have := Fintype.ofFinite (p.primesOver (𝓞 F))
  refine ⟨hfin, ?_⟩
  rw [← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 F), ← Set.fintypeCard_eq_ncard,
    ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun q _ => ?_
  have := q.2.1
  exact Nat.mul_pos (Ideal.ramificationIdx_pos q.1 ℤ) (Ideal.inertiaDeg_pos q.1 ℤ)

/-- The sum over the places of the inverse squares of the prime numbers below converges. -/
theorem summable_under_sq :
    Summable fun v : HeightOneSpectrum (𝓞 F) =>
      ((Ideal.absNorm (v.asIdeal.under ℤ) : ℝ) ^ 2)⁻¹ := by
  classical
  have hs : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 one_lt_two
  refine summable_of_sum_le (c := Module.finrank ℤ (𝓞 F) * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹)
    (fun v => by positivity) fun T => ?_
  rw [Finset.sum_comp (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)
    fun v : HeightOneSpectrum (𝓞 F) => Ideal.absNorm (v.asIdeal.under ℤ)]
  refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => Module.finrank ℤ (𝓞 F) * ((n : ℝ) ^ 2)⁻¹)
    fun n hn => ?_) ?_
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hn
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
    obtain ⟨hfin, hle⟩ := ncard_primesOver_le_finrank F (v.asIdeal.under ℤ)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun w => w.asIdeal) (fun w hw => ⟨w.isPrime, ⟨?_⟩⟩)
      (fun w _ w' _ h => HeightOneSpectrum.ext h) hfin
    have h := (Finset.mem_filter.1 hw).2
    rw [← Int.ideal_span_absNorm_eq_self (v.asIdeal.under ℤ), ← h,
      Int.ideal_span_absNorm_eq_self]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun n _ => by positivity) (by positivity)

end Places

section Quadratic

variable {K : Type*} [Field K] [NumberField K]

/-- Let the inertia of the place `w` of the quadratic field `K` be trivial and let the prime number
below not split. Then the norm of `w` is its square. -/
theorem absNorm_eq_sq [Algebra.IsQuadraticExtension ℚ K] (w : HeightOneSpectrum (𝓞 K))
    (hw : w.asIdeal.inertia Gal(K/ℚ) = ⊥)
    (h : ((w.asIdeal.under ℤ).primesOver (𝓞 K)).ncard ≠ 2) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.asIdeal.under ℤ) ^ 2 := by
  have h1 := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(K/ℚ))
    (w.asIdeal.under ℤ) w.asIdeal
  rw [hw, Subgroup.card_bot, mul_one, IsGalois.card_aut_eq_finrank,
    Algebra.IsQuadraticExtension.finrank_eq_two] at h1
  have h2 : w.asIdeal.inertiaDeg ℤ = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro _ h1) with h3 | h3
    · rwa [h3, one_mul] at h1
    · exact absurd h3 h
  rw [← Ideal.absNorm_pow_inertiaDeg (w.asIdeal.under ℤ) w.asIdeal, h2]

variable (K) in
/-- **Places over primes that do not split in a quadratic field.** Let `K` be a quadratic field
inside the number field `F`, and `s` a set of places of `F` over prime numbers that do not split in
`K`. The sum of `1 / N(v)` over the places `v` in `s` converges. -/
theorem summable_inv_absNorm_of_quadratic [Algebra.IsQuadraticExtension ℚ K] {F : Type*} [Field F]
    [NumberField F] [Algebra K F] {s : Set (HeightOneSpectrum (𝓞 F))}
    (hs : ∀ v ∈ s, ((v.asIdeal.under ℤ).primesOver (𝓞 K)).ncard ≠ 2) :
    Summable fun v : s => (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹ := by
  classical
  have hfaith : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  have hbad : {v : HeightOneSpectrum (𝓞 F) |
      (v.under (𝓞 K)).asIdeal.inertia Gal(K/ℚ) ≠ ⊥}.Finite := by
    refine (finite_inertia_ne_bot (B := 𝓞 K) (G := Gal(K/ℚ))).preimage' fun w _ => ?_
    have hfin : (w.asIdeal.primesOver (𝓞 F)).Finite := Algebra.QuasiFinite.finite_primesOver _
    exact (hfin.preimage fun v _ v' _ h => HeightOneSpectrum.ext h).subset fun v hv =>
      ⟨v.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal hv.symm⟩⟩
  have hsum : Summable fun v : HeightOneSpectrum (𝓞 F) =>
      (if (v.under (𝓞 K)).asIdeal.inertia Gal(K/ℚ) ≠ ⊥ then (1 : ℝ) else 0) +
        ((Ideal.absNorm (v.asIdeal.under ℤ) : ℝ) ^ 2)⁻¹ :=
    (summable_of_hasFiniteSupport (hbad.subset fun v hv => by
      by_contra h
      exact hv (if_neg h))).add (summable_under_sq F)
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (hsum.subtype _)
  obtain ⟨v, hv⟩ := v
  replace hv := hs v hv
  simp only [Function.comp_apply]
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)
    have h2 := inv_le_one_of_one_le₀ h1
    have h3 : 0 ≤ ((Ideal.absNorm (v.asIdeal.under ℤ) : ℝ) ^ 2)⁻¹ := by positivity
    linarith
  · have h1 : (v.under (𝓞 K)).asIdeal.under ℤ = v.asIdeal.under ℤ := Ideal.under_under _
    have h2 := absNorm_eq_sq (v.under (𝓞 K)) (not_not.1 h) (h1 ▸ hv)
    rw [h1] at h2
    have h3 : Ideal.absNorm (v.asIdeal.under ℤ) ^ 2 ≤ Ideal.absNorm v.asIdeal := by
      have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
      rw [← h2, ← Ideal.absNorm_pow_inertiaDeg (v.under (𝓞 K)).asIdeal v.asIdeal]
      exact Nat.le_self_pow (Ideal.inertiaDeg_pos v.asIdeal (𝓞 K)).ne' _
    have h4 : 0 < Ideal.absNorm (v.asIdeal.under ℤ) ^ 2 :=
      h2 ▸ Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 (v.under (𝓞 K)).ne_bot)
    rw [zero_add]
    exact inv_anti₀ (by exact_mod_cast h4) (by exact_mod_cast h3)

/-- The same for a quadratic subfield, with the prime numbers named: the places of `F` over the
prime numbers `q` that have not two primes of `K` above them. -/
theorem summable_inv_absNorm_of_intermediateField {F : Type*} [Field F] [NumberField F]
    (K : IntermediateField ℚ F) (hK : Module.finrank ℚ K = 2) :
    Summable fun v : {v : HeightOneSpectrum (𝓞 F) | ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ v.asIdeal ∧
        ((Ideal.span {(q : ℤ)}).primesOver (𝓞 K)).ncard ≠ 2} =>
      (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  refine summable_inv_absNorm_of_quadratic K fun v => ?_
  rintro ⟨q, hq, hqv, hc⟩
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hq).irreducible
  have hle : Ideal.span {(q : ℤ)} ≤ v.asIdeal.under ℤ :=
    (Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.under, Ideal.mem_comap] using hqv)
  rwa [← hmax.eq_of_le Ideal.IsPrime.ne_top' hle]

end Quadratic

end ComplementaryLemmas.FrobeniusDensity
