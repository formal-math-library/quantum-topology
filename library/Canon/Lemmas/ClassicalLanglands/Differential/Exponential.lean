import Canon.Lemmas.ClassicalLanglands.Differential.Constants
import Canon.Lemmas.ClassicalLanglands.Exponential.Polynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The exponential of a function is not algebraic

In an extension `L/k` of fields of characteristic zero a differential `df` is logarithmic, that is
`da = a df` for some `a ≠ 0`, only if `f` is algebraic over `k`. So the connection `d - df` on the
functions of a variety has no horizontal section when `f` is not constant.

## Main results

* `KaehlerDifferential.isAlgebraic_of_D_eq_smul_D`: `da = a df` makes `f` algebraic.
* `KaehlerDifferential.exists_algebraMap_eq_of_D_eq_smul_D`: for functions on an integral scheme
  over an algebraically closed field it makes `f` constant.
-/

universe u v

namespace KaehlerDifferential

open MvPolynomial in
/-- No quotient of polynomials solves `y' = n y` with `n ≠ 0`. -/
theorem eq_zero_of_mul_pderiv_sub {k ι : Type*} [Field k] [CharZero k] {i : ι}
    {p q : MvPolynomial ι k} {n : ℕ} (hn : n ≠ 0) (hq : q ≠ 0)
    (h : q * pderiv i p - p * pderiv i q = n * (q * p)) : p = 0 := by
  by_contra hp
  have hC : (C (n : k) : MvPolynomial ι k) ≠ 0 := C_eq_zero.not.2 (Nat.cast_ne_zero.2 hn)
  have hd : (q * pderiv i p - p * pderiv i q).totalDegree = q.totalDegree + p.totalDegree := by
    rw [h, ← map_natCast (C : k →+* MvPolynomial ι k), totalDegree_mul_of_isDomain hC
      (mul_ne_zero hq hp), totalDegree_C, zero_add, totalDegree_mul_of_isDomain hq hp]
  have h0 : q * pderiv i p - p * pderiv i q ≠ 0 := by
    rw [h, ← map_natCast (C : k →+* MvPolynomial ι k)]
    exact mul_ne_zero hC (mul_ne_zero hq hp)
  have hle := totalDegree_sub (q * pderiv i p) (p * pderiv i q)
  have h1 := totalDegree_mul q (pderiv i p)
  have h2 := totalDegree_mul p (pderiv i q)
  by_cases hp' : pderiv i p = 0
  · by_cases hq' : pderiv i q = 0
    · exact h0 (by rw [hp', hq', mul_zero, mul_zero, sub_zero])
    · have := ExponentialOperator.totalDegree_pderiv_lt hq'
      rw [hp', mul_zero, totalDegree_zero] at hle
      rw [hp', mul_zero] at hd
      have := hle.trans (max_le (Nat.zero_le _) le_rfl)
      omega
  · have := ExponentialOperator.totalDegree_pderiv_lt hp'
    by_cases hq' : pderiv i q = 0
    · rw [hq', mul_zero, totalDegree_zero] at hle
      rw [hq', mul_zero] at hd
      have := hle.trans (max_le le_rfl (Nat.zero_le _))
      omega
    · have := ExponentialOperator.totalDegree_pderiv_lt hq'
      omega

variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]

open Polynomial in
/-- A non-zero solution of `y' = y` in a field, algebraic over a domain with a derivation, gives a
solution of `y' = n y` in the fractions of the domain. -/
theorem exists_mul_sub_eq_of_derivation_eq_self {P : Type*} [CommRing P] [IsDomain P] [Algebra k P]
    [Algebra P L] [FaithfulSMul P L] (δ : Derivation k P P) (Δ : Derivation k L L)
    (hΔ : ∀ p, Δ (algebraMap P L p) = algebraMap P L (δ p)) {a : L} (ha : a ≠ 0)
    (halg : IsAlgebraic P a) (hda : Δ a = a) :
    ∃ (n : ℕ) (p q : P), n ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ q * δ p - p * δ q = n * (q * p) := by
  classical
  have hex : ∃ N, ∃ p : P[X], p ≠ 0 ∧ aeval a p = 0 ∧ p.natDegree = N := by
    obtain ⟨p, hp⟩ := halg
    exact ⟨_, p, hp.1, hp.2, rfl⟩
  obtain ⟨p, hp0, hpa, hpN⟩ := Nat.find_spec hex
  have hmin : ∀ q : P[X], aeval a q = 0 → q.natDegree < Nat.find hex → q = 0 := fun q hq hlt =>
    by_contra fun h => Nat.find_min hex hlt ⟨q, h, hq, rfl⟩
  rw [← hpN] at hmin
  clear hpN
  let N := p.natDegree
  have hN : N ≠ 0 := fun h => by
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h
    rw [aeval_C, FaithfulSMul.algebraMap_eq_zero_iff] at hpa
    exact hp0 (by rw [hpa, map_zero])
  have hc0 : p.coeff 0 ≠ 0 := fun h => by
    obtain ⟨s, rfl⟩ := X_dvd_iff.2 h
    have hs : s ≠ 0 := right_ne_zero_of_mul hp0
    rw [map_mul, aeval_X, mul_eq_zero, or_iff_right ha] at hpa
    exact hs (hmin s hpa (by rw [natDegree_X_mul hs]; exact Nat.lt_succ_self _))
  have hpow : ∀ i : ℕ, Δ (a ^ i) = i * a ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Δ.leibniz, ih, hda, smul_eq_mul, smul_eq_mul]; push_cast; ring
  -- the differentiated equation
  let q : P[X] := ∑ i ∈ Finset.range (N + 1), monomial i (δ (p.coeff i) + i * p.coeff i)
  have hqc : ∀ i ≤ N, q.coeff i = δ (p.coeff i) + i * p.coeff i := fun i hi => by
    simp only [q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hi))]
  have hqN : q.natDegree ≤ N := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  have hqa : aeval a q = 0 := by
    have h := congrArg Δ hpa
    rw [aeval_eq_sum_range, map_sum, map_zero] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_monomial, Algebra.smul_def, Δ.leibniz, hpow, hΔ, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_natCast]
    ring
  let r := C p.leadingCoeff * q - C (q.coeff N) * p
  have hr : r = 0 := by
    refine hmin r (by rw [map_sub, map_mul, map_mul, hqa, hpa, mul_zero, mul_zero, sub_zero]) ?_
    have hle : r.natDegree ≤ N := (natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hqN) (natDegree_C_mul_le _ _))
    refine hle.lt_of_ne fun h => ?_
    have hl : r.leadingCoeff = 0 := by
      rw [leadingCoeff, h, coeff_sub, coeff_C_mul, coeff_C_mul]
      exact sub_eq_zero.2 (mul_comm _ _)
    rw [leadingCoeff_eq_zero.1 hl, natDegree_zero] at h
    exact hN h.symm
  have h0 := congrArg (fun s => coeff s 0) hr
  simp only [r, coeff_sub, coeff_C_mul, coeff_zero] at h0
  rw [hqc 0 (Nat.zero_le _), hqc N le_rfl] at h0
  refine ⟨N, p.coeff 0, p.leadingCoeff, hN, hc0, leadingCoeff_ne_zero.2 hp0, ?_⟩
  rw [← sub_eq_zero, ← h0]
  change _ = p.leadingCoeff * (δ (p.coeff 0) + (0 : ℕ) * p.coeff 0) -
    (δ p.leadingCoeff + N * p.leadingCoeff) * p.coeff 0
  push_cast
  ring

variable [CharZero k]

/-- In characteristic zero, if `da = a df` with `a ≠ 0` then `f` is algebraic. -/
theorem isAlgebraic_of_D_eq_smul_D {a f : L} (ha : a ≠ 0) (h : D k L a = a • D k L f) :
    IsAlgebraic k f := by
  by_contra htr
  have hind : AlgebraicIndepOn k id ({f} : Set L) :=
    algebraicIndependent_unique_type_iff.2 htr
  obtain ⟨s, hfs, hs⟩ := exists_isTranscendenceBasis_superset hind
  let P := MvPolynomial s k
  let φ : P →ₐ[k] L := MvPolynomial.aeval Subtype.val
  let : Algebra P L := φ.toRingHom.toAlgebra
  have : IsScalarTower k P L := IsScalarTower.of_algHom φ
  have : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective P L).2 hs.1
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hPL : Algebra.IsAlgebraic P L := by
    have := hs.isAlgebraic
    refine ⟨fun y => ?_⟩
    exact (this.isAlgebraic y).of_ringHom_of_comp_eq hs.1.aevalEquiv.toRingEquiv.toRingHom
      (RingHom.id L) hs.1.aevalEquiv.surjective Function.injective_id rfl
  let K := FractionRing P
  let : Algebra K L := FractionRing.liftAlgebra P L
  have : IsScalarTower k K L := IsScalarTower.to₁₃₄ k P K L
  have : Algebra.IsAlgebraic K L := (IsFractionRing.comap_isAlgebraic_iff
    (A := P) (K := K) (C := L)).1 inferInstance
  have : CharZero K := charZero_of_injective_algebraMap
    (algebraMap k K).injective
  have : Algebra.FormallyEtale P K := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale K L := .of_isSeparable K L
  have : Algebra.FormallyEtale P L := .comp P K L
  let i : s := ⟨f, hfs rfl⟩
  let ℓ : Ω[L⁄k] →ₗ[L] L := ((mvPolynomialBasis k s).baseChange L).coord i ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale k P L).symm.toLinearMap
  let Δ : Derivation k L L := ℓ.compDer (D k L)
  have hΔ : ∀ p : P, Δ (algebraMap P L p) = algebraMap P L (MvPolynomial.pderiv i p) := fun p => by
    change ((mvPolynomialBasis k s).baseChange L).repr
      ((tensorKaehlerEquivOfFormallyEtale k P L).symm (D k L (algebraMap P L p))) i = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, Module.Basis.baseChange_repr_tmul,
      mvPolynomialBasis_repr_apply, Algebra.smul_def, mul_one]
  have hf : Δ f = 1 := by
    have haev : algebraMap P L (MvPolynomial.X i) = f := MvPolynomial.aeval_X _ _
    rw [← haev, hΔ, MvPolynomial.pderiv_X_self, map_one]
  have hda : Δ a = a := by
    change ℓ (D k L a) = a
    rw [h, map_smul]
    exact (congrArg (a • ·) hf).trans (mul_one a)
  obtain ⟨n, p, q, hn, hp, hq, e⟩ := exists_mul_sub_eq_of_derivation_eq_self
    (MvPolynomial.pderiv i) Δ hΔ ha (hPL.isAlgebraic a) hda
  exact hp (eq_zero_of_mul_pderiv_sub hn hq e)

/-- On an integral algebra over an algebraically closed field of characteristic zero, if
`da = a df` with `a ≠ 0` then `f` is constant. -/
theorem exists_algebraMap_eq_of_D_eq_smul_D {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [IsAlgClosed k] {a f : A} (ha : a ≠ 0) (h : D k A a = a • D k A f) :
    ∃ c : k, algebraMap k A c = f := by
  let K := FractionRing A
  have hK : D k K (algebraMap A K a) = algebraMap A K a • D k K (algebraMap A K f) := by
    have h' := congrArg (map k k A K) h
    rwa [map_smul, map_D, map_D, ← algebraMap_smul K a] at h'
  have halg := isAlgebraic_of_D_eq_smul_D
    ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 ha) hK
  have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  obtain ⟨c, hc⟩ := (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k {algebraMap A K f})).le
      (IntermediateField.mem_adjoin_simple_self k _)
  refine ⟨c, IsFractionRing.injective A K ?_⟩
  rw [← IsScalarTower.algebraMap_apply]
  exact hc

end KaehlerDifferential
