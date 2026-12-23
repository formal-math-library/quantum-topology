import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Dual
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.Functional
import Canon.Lemmas.ComplementaryLemmas.SlTwoMultiplicity.MonomialCoefficient

/-!
# The spanning elements are linearly independent

The tensor product of the nil affine Hecke algebras of ranks `m` and `n` over the one of rank `i`
contains elements that belong to a permutation of `m` letters, one of `n` letters and a partition.
They are linearly independent, because polynomials dual to the permutations separate them.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {m n i : ℕ}

/-- Monomial symmetric polynomials have integral coefficients. -/
theorem map_msymm (σ : Type*) [Fintype σ] [DecidableEq σ] {d : ℕ} (μ : d.Partition) :
    map (algebraMap ℤ k) (msymm σ ℤ μ) = msymm σ k μ := by
  rw [msymm, msymm, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun j _ => map_X _ j

/-- The element of the tensor product that belongs to two permutations and a partition. -/
def element (hm : i ≤ m) (hn : i ≤ n) (w : Perm (Fin m)) (w' : Perm (Fin n))
    (μ : Σ d, Nat.Partition d) :
    BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n) (shiftPairs k m n i hm hn) :=
  BalancedTensor.tmul k _ (permT k m w)
    (NilAffineHecke.poly k n (shiftedMonomial k n i hn μ) * permT k n w')

/-- The functional of two integral polynomials takes such an element to an integral polynomial. -/
theorem functional_element (hm : i ≤ m) (hn : i ≤ n) (w : Perm (Fin m)) (w' : Perm (Fin n))
    (μ : Σ d, Nat.Partition d) (f : MvPolynomial (Fin m) ℤ) (g : MvPolynomial (Fin n) ℤ) :
    functional hm hn (map (algebraMap ℤ k) f) (map (algebraMap ℤ k) g) (element k hm hn w w' μ) =
      map (algebraMap ℤ k) (top i (last ℤ i m (wordOp m (reducedWord m w).reverse f) *
        (msymm (Fin i) ℤ μ.2 * (∏ a : Fin i, X a ^ (i - 1 - (a : ℕ))) *
          last ℤ i n (wordOp n (reducedWord n w') g)))) := by
  have h : shiftedMonomial k n i hn μ = rename (shift hn) (map (algebraMap ℤ k)
      (msymm (Fin i) ℤ μ.2 * ∏ a : Fin i, X a ^ (i - 1 - (a : ℕ)))) := by
    rw [map_mul, map_msymm, map_prod]
    simp only [map_pow, map_X]
    rfl
  rw [element, functional_tmul, permT, permT, rightRep_prod, map_mul (leftRep k n),
    Module.End.mul_apply, leftRep_prod, leftRep_poly, extend_map, extend_map, last_map,
    map_mul (last k i n), last_map, h, last_rename, ← map_mul, ← map_mul, extend_map]

/-- Functionals that separate the permutations: the one of two permutations takes their elements to
the monomial symmetric polynomials, and those of all other pairs of permutations with at least the
same total length to zero. -/
theorem exists_functional (hm : i ≤ m) (hn : i ≤ n) (v : Perm (Fin m)) (v' : Perm (Fin n)) :
    ∃ φ : BalancedTensor k (NilAffineHecke k m) (NilAffineHecke k n)
      (shiftPairs k m n i hm hn) →ₗ[k] MvPolynomial (Fin i) k, ∀ w w' μ,
        (reducedWord m v).length + (reducedWord n v').length ≤
          (reducedWord m w).length + (reducedWord n w').length →
          φ (element k hm hn w w' μ) = if w = v ∧ w' = v' then msymm (Fin i) k μ.2 else 0 := by
  obtain ⟨f, hf⟩ := exists_dual_reverse v
  obtain ⟨g, hg⟩ := exists_dual v'
  refine ⟨functional hm hn (map (algebraMap ℤ k) f) (map (algebraMap ℤ k) g),
    fun w w' μ h => ?_⟩
  rw [functional_element]
  by_cases hw : (reducedWord m v).length ≤ (reducedWord m w).length
  · rw [hf w hw]
    by_cases hwv : w = v
    · subst hwv
      rw [hg w' (by omega)]
      by_cases hwv' : w' = v'
      · rw [if_pos rfl, if_pos hwv', if_pos ⟨rfl, hwv'⟩, map_one, map_one, one_mul, mul_one,
          top_mul (msymm_isSymmetric _ _ _), top_stair, mul_one, map_msymm]
      · rw [if_neg hwv', if_neg (not_and_of_not_right _ hwv')]
        simp
    · rw [if_neg hwv, if_neg (not_and_of_not_left _ hwv)]
      simp
  · rw [hg w' (by omega), if_neg, if_neg]
    · simp
    · rintro ⟨rfl, -⟩
      exact hw le_rfl
    · rintro rfl
      omega

/-- The elements that belong to a permutation of `m` letters, one of `n` letters and a partition
with at most `i` parts are linearly independent. -/
theorem linearIndependent_element (hm : i ≤ m) (hn : i ≤ n) : LinearIndependent k
    fun x : Perm (Fin m) × Perm (Fin n) × {μ : Σ d, Nat.Partition d // μ.2.parts.card ≤ i} =>
      element k hm hn x.1 x.2.1 x.2.2.1 := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra! hne
  obtain ⟨x₀, hx₀, hcx₀⟩ := hne
  obtain ⟨⟨v, v', μ, hμ⟩, hv, hmin⟩ := Finset.exists_min_image (s.filter fun x => c x ≠ 0)
    (fun x => (reducedWord m x.1).length + (reducedWord n x.2.1).length)
    ⟨x₀, Finset.mem_filter.2 ⟨hx₀, hcx₀⟩⟩
  obtain ⟨φ, hφ⟩ := exists_functional k hm hn v v'
  obtain ⟨e, he⟩ := exists_coeff_msymm k μ hμ
  obtain ⟨hvs, hcv⟩ := Finset.mem_filter.1 hv
  refine hcv ?_
  have h := congrArg (fun t => coeff e (φ t)) hc
  rw [map_sum, coeff_sum, map_zero, coeff_zero, Finset.sum_eq_single ⟨v, v', μ, hμ⟩] at h
  · rwa [map_smul, hφ _ _ _ le_rfl, if_pos ⟨rfl, rfl⟩, coeff_smul, he, if_pos rfl, smul_eq_mul,
      mul_one] at h
  · intro x hx hxv
    by_cases hcx : c x = 0
    · rw [hcx, zero_smul, map_zero, coeff_zero]
    · rw [map_smul, hφ _ _ _ (hmin x (Finset.mem_filter.2 ⟨hx, hcx⟩)), coeff_smul]
      split_ifs with h
      · rw [he, if_neg, smul_zero]
        rintro h'
        exact hxv (Prod.ext h.1 (Prod.ext h.2 (Subtype.ext h')))
      · rw [coeff_zero, smul_zero]
  · exact fun h => (h hvs).elim

end ComplementaryLemmas.SlTwoMultiplicity
