import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelLog
import Canon.RingTheory.FormalGroup.UniversalStrictIsomorphism

/-!
# The functional equations of Hazewinkel's matrices `A_n(U)`

Hazewinkel's Lemma (19.1.4), on coefficients: for every prime `p` the matrix
`A_n(U) - Σ_{i ≥ 1} p⁻¹ U_{pⁱ} A_{n / pⁱ}(U)^{(pⁱ)}` has its entries in `ℤ_(p)[U]`.
-/

noncomputable section

open Finset

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {p : ℕ} {m : ℕ} (χ : HazewinkelChoice)

/-- `a ↦ â` commutes with `U ↦ U ^ q`. -/
theorem hazewinkelHat_expand {R : Type*} [CommRing R] {q : ℕ} (hq : q ≠ 0)
    (f : MvPolynomial (HazewinkelIndex m) R) :
    hazewinkelHat R m (MvPolynomial.expand q f) = MvPolynomial.expand q (hazewinkelHat R m f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.expand_X, map_pow, hazewinkelHat,
    MvPolynomial.aeval_X]
  split_ifs
  · rw [map_zero, zero_pow hq]
  · rw [MvPolynomial.expand_X]

/-- `a ↦ â` commutes with base change. -/
theorem map_hazewinkelHat {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (f : MvPolynomial (HazewinkelIndex m) R) :
    MvPolynomial.map φ (hazewinkelHat R m f) = hazewinkelHat R' m (MvPolynomial.map φ f) := by
  have : (MvPolynomial.map φ).comp (hazewinkelHat R m).toRingHom =
      (hazewinkelHat R' m).toRingHom.comp (MvPolynomial.map φ) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun x ↦ ?_
    · simp [hazewinkelHat]
    · simp only [hazewinkelHat, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.map_X]
      split_ifs
      · exact map_zero _
      · exact MvPolynomial.map_X φ x
  exact RingHom.congr_fun this f

/-- `a ↦ â` fixes the entries of `U_q` for a prime power `q`. -/
theorem hazewinkelHat_U {R : Type*} [CommRing R] {q : ℕ} (hq : IsPrimePow q) (i k : Fin m) :
    hazewinkelHat R m (hazewinkelU R m i (q • Finsupp.single k 1)) =
      hazewinkelU R m i (q • Finsupp.single k 1) := by
  have hs : q • Finsupp.single k 1 = Finsupp.single k q := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hd : 2 ≤ (q • Finsupp.single k 1 : Fin m →₀ ℕ).degree := by
    rw [hs, Finsupp.degree_single]
    exact hq.two_le
  rw [hazewinkelU, dif_pos hd, hazewinkelHat, MvPolynomial.aeval_X, if_neg]
  exact fun h ↦ h.2 k q hq hs

/-- Hazewinkel's Lemma (19.1.4), on coefficients: the entries of
`A_n(U) - Σ_{i ≥ 1} p⁻¹ U_{pⁱ} A_{n / pⁱ}(U)^{(pⁱ)}` lie in `ℤ_(p)[U]`. -/
theorem hazewinkelA_sub_mem [Fact p.Prime] (n : ℕ) (j l : Fin m) :
    hazewinkelA m χ n j l - ∑ i ∈ (range n).filter fun i ↦ p ^ (i + 1) ∣ n,
        ∑ k, hazewinkelType p m i.succPNat j k *
          MvPolynomial.expand (p ^ (i + 1)) (hazewinkelA m χ (n / p ^ (i + 1)) k l) ∈
      (algebraMap (MvPolynomial (HazewinkelIndex m) (localInt p))
        (MvPolynomial (HazewinkelIndex m) ℚ)).range := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := hazewinkelLogCoeff_sub_mem (p := p) χ (n • Finsupp.single l 1) j
  have hdeg : (n • Finsupp.single l 1 : Fin m →₀ ℕ).degree = n := by
    rw [map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]
  have hdvd (k : ℕ) : (∀ x, k ∣ (n • Finsupp.single l 1 : Fin m →₀ ℕ) x) ↔ k ∣ n := by
    refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
    · simpa using h l
    · rw [Finsupp.smul_apply, smul_eq_mul]
      exact h.mul_right _
  have hquot (k : ℕ) (h : k ∣ n) :
      quot k (n • Finsupp.single l 1 : Fin m →₀ ℕ) = (n / k) • Finsupp.single l 1 := by
    ext x
    rw [quot, Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, Nat.mul_comm, Nat.mul_div_assoc _ h, Nat.mul_comm]
  refine ⟨hazewinkelHat _ m g, ?_⟩
  rw [algebraMap_mvPolynomial, map_hazewinkelHat, ← algebraMap_mvPolynomial, hg, map_sub, map_sum,
    hdeg]
  simp only [hdvd]
  refine congrArg₂ _ rfl (sum_congr rfl fun i hi ↦ ?_)
  rw [map_sum, hquot _ (mem_filter.1 hi).2]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, hazewinkelHat_expand (pow_ne_zero _ hp.ne_zero), hazewinkelType, Matrix.smul_apply,
    map_smul, hazewinkelUMatrix, Matrix.of_apply, hazewinkelHat_U]
  · rfl
  · exact hp.isPrimePow.pow i.succ_ne_zero

end ComplementaryLemmas.FunctionalEquation
