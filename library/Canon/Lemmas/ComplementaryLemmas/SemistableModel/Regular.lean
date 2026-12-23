import Canon.Lemmas.ComplementaryLemmas.RegularRing.Quotient
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The local models of semistable reduction are regular

Over a discrete valuation ring `R` with uniformizer `π` the ring
`R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)` is regular.
-/

open IsLocalRing

namespace ComplementaryLemmas

open MvPolynomial in
/-- The partial derivatives of a polynomial that lies in `𝔪²` at a prime `q` lie in `q`. -/
theorem pderiv_mem_of_mem_sq {R : Type*} [CommRing R] {σ : Type*} (q : Ideal (MvPolynomial σ R))
    [q.IsPrime] {F : MvPolynomial σ R} (hF : F ∈ q)
    (hF2 : algebraMap _ (Localization.AtPrime q) F ∈ maximalIdeal (Localization.AtPrime q) ^ 2)
    (i : σ) : pderiv i F ∈ q := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl] at hF2
  obtain ⟨u, hu, huF⟩ := hF2
  have key : ∀ x ∈ q ^ 2, pderiv i x ∈ q := by
    intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) fun a b ha hb ↦ ?_
    · rw [Derivation.leibniz]
      exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb)
    · rw [map_add]
      exact q.add_mem ha hb
  have h := key _ huF
  rw [Derivation.leibniz] at h
  have h2 : u • pderiv i F ∈ q := (q.add_mem_iff_left (q.mul_mem_right _ hF)).1 h
  exact (Ideal.IsPrime.mem_or_mem inferInstance h2).resolve_left hu

open MvPolynomial in
/-- A product of variables other than `tᵢ` has derivative zero with respect to `tᵢ`. -/
theorem pderiv_prod_erase {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (i : σ) : pderiv i (∏ j ∈ s.erase i, (X j : MvPolynomial σ R)) = 0 := by
  refine Finset.prod_induction _ (fun f ↦ pderiv i f = 0) (fun f g hf hg ↦ ?_) (by simp)
    fun j hj ↦ pderiv_X_of_ne (Finset.ne_of_mem_erase hj)
  rw [Derivation.leibniz, hf, hg, smul_zero, smul_zero, add_zero]

open MvPolynomial in
/-- The quotient of a polynomial ring over a discrete valuation ring by a uniformizer is regular,
being a polynomial ring over the residue field. -/
theorem isRegularRing_quotient_C (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (n : ℕ) :
    IsRegularRing (MvPolynomial (Fin n) R ⧸ Ideal.span {(C π : MvPolynomial (Fin n) R)}) := by
  have hmax : (Ideal.span {π}).IsMaximal := by
    rw [← hπ.maximalIdeal_eq]
    infer_instance
  let := Ideal.Quotient.field (Ideal.span {π})
  have h : (Ideal.span {π}).map (C : R →+* MvPolynomial (Fin n) R) = Ideal.span {C π} := by
    rw [Ideal.map_span, Set.image_singleton]
  exact IsRegularRing.of_ringEquiv ((quotientEquivQuotientMvPolynomial (σ := Fin n)
    (Ideal.span {π})).toRingEquiv.trans (Ideal.quotEquivOfEq h))

open MvPolynomial in
/-- The semistable local model `R[t₀, …, t_{n-1}]/(∏_{i ∈ s} t_i - π)` over a discrete valuation
ring `R` with uniformizer `π` is a regular ring. -/
theorem isRegularRing_semistableModel (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (n : ℕ) (s : Finset (Fin n)) :
    IsRegularRing (MvPolynomial (Fin n) R ⧸
      Ideal.span {∏ i ∈ s, (X i : MvPolynomial (Fin n) R) - C π}) := by
  refine isRegularRing_quotient _ fun q hq hF hF2 ↦ ?_
  have hd (i : Fin n) (hi : i ∈ s) : ∃ j ∈ s.erase i, (X j : MvPolynomial (Fin n) R) ∈ q := by
    have h := pderiv_mem_of_mem_sq q hF hF2 i
    rw [map_sub, pderiv_C, sub_zero, ← Finset.mul_prod_erase s _ hi, Derivation.leibniz,
      pderiv_X_self, pderiv_prod_erase s i, smul_zero, zero_add, smul_eq_mul, mul_one] at h
    exact hq.prod_mem_iff.1 h
  have hne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    have hu : IsUnit (1 - π) := isUnit_one_sub_self_of_mem_nonunits π hπ.not_isUnit
    refine hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hF ?_)
    rw [Finset.prod_empty, ← C_1, ← C_sub]
    exact hu.map C
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj, hjq⟩ := hd i hi
  obtain ⟨k, hk, hkq⟩ := hd j (Finset.mem_of_mem_erase hj)
  have hprod : ∏ i ∈ s, (X i : MvPolynomial (Fin n) R) ∈ q ^ 2 := by
    rw [← Finset.mul_prod_erase s _ (Finset.mem_of_mem_erase hj), pow_two]
    exact Ideal.mul_mem_mul hjq (Ideal.prod_mem _ hk hkq)
  have := isRegularRing_quotient_C R hπ n
  refine notMem_sq_of_isRegularRing_quotient (f := (C π : MvPolynomial (Fin n) R))
    ((map_ne_zero_iff _ (C_injective _ _)).2 hπ.ne_zero) q ?_ ?_
  · rw [← sub_sub_cancel (∏ i ∈ s, (X i : MvPolynomial (Fin n) R)) (C π)]
    exact q.sub_mem (Ideal.pow_le_self two_ne_zero hprod) hF
  · rw [← sub_sub_cancel (∏ i ∈ s, (X i : MvPolynomial (Fin n) R)) (C π), map_sub]
    refine Ideal.sub_mem _ ?_ hF2
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hprod

end ComplementaryLemmas
