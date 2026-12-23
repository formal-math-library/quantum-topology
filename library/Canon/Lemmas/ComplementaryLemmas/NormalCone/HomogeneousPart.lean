/-
The homogeneous parts of a differential operator on a polynomial ring.
-/
import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous parts of differential operators on polynomials

Give the variables integral weights.  A differential operator on a polynomial ring in finitely many
variables, over any commutative ring, is a finite sum of differential operators that are
homogeneous, that is, change the weights of polynomials by a fixed integer.

## Main results

* `ComplementaryLemmas.eq_zero_of_monomial`: an operator of order less than `n` is determined by its values
  on the monomials of degree less than `n`.
* `ComplementaryLemmas.exists_sum_homogeneousPart`: an operator is the sum of its homogeneous parts.
-/

noncomputable section

open MvPolynomial Algebra

namespace ComplementaryLemmas

variable {k σ : Type*} [CommRing k]

/-- A differential operator of order less than `n` that vanishes on the monomials of degree less
than `n` is zero. -/
theorem eq_zero_of_monomial {n : ℕ} {Q : Module.End k (MvPolynomial σ k)}
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k (MvPolynomial σ k)) n)
    (h : ∀ d : σ →₀ ℕ, d.degree < n → Q (monomial d 1) = 0) : Q = 0 := by
  induction n generalizing Q with
  | zero => rwa [diffOpOrderLT_zero, Submodule.mem_bot] at hQ
  | succ n ih =>
    have hX (s : σ) (f : MvPolynomial σ k) : Q (X s * f) = X s * Q f := by
      refine sub_eq_zero.1 (LinearMap.congr_fun (ih (hQ (X s)) fun d hd => ?_) f)
      change Q (X s * monomial d 1) - X s * Q (monomial d 1) = 0
      rw [h d (by omega), mul_zero, sub_zero, X, monomial_mul, one_mul]
      refine h _ ?_
      rw [map_add, Finsupp.degree_single]
      omega
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.zero_apply]
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h1 := h 0 (by simp)
      rw [C_apply, ← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, h1, smul_zero]
    | add p q hp hq => rw [map_add, hp, hq, add_zero]
    | mul_X p s hp => rw [mul_comm, hX, hp, mul_zero]

/-- Two linear operators on polynomials that agree on the monomials are equal. -/
theorem end_ext_monomial {P Q : Module.End k (MvPolynomial σ k)}
    (h : ∀ d c, P (monomial d c) = Q (monomial d c)) : P = Q :=
  (basisMonomials σ k).ext fun d => h d 1

variable (w : σ → ℤ)

/-- Multiplication with a monomial moves the homogeneous components by its weight. -/
theorem weightedHomogeneousComponent_monomial_mul (m : ℤ) (u : σ →₀ ℕ) (a : k)
    (f : MvPolynomial σ k) :
    weightedHomogeneousComponent w (m + Finsupp.weight w u) (monomial u a * f) =
      monomial u a * weightedHomogeneousComponent w m f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [monomial_mul]
    by_cases h : Finsupp.weight w d = m
    · rw [(isWeightedHomogeneous_monomial w d c h).weightedHomogeneousComponent_same, monomial_mul,
        (isWeightedHomogeneous_monomial w (u + d) (a * c)
          (by rw [map_add, h, add_comm])).weightedHomogeneousComponent_same]
    · rw [(isWeightedHomogeneous_monomial w d c rfl).weightedHomogeneousComponent_ne _ (Ne.symm h),
        mul_zero,
        (isWeightedHomogeneous_monomial w (u + d) (a * c) rfl).weightedHomogeneousComponent_ne]
      rw [map_add, add_comm]
      exact fun h' => h (add_left_cancel h').symm
  | add p q hp hq => rw [mul_add, map_add, map_add, mul_add, hp, hq]

/-- The part of an operator `Q` on polynomials that adds `j` to the weights. -/
def homogeneousPart (j : ℤ) (Q : Module.End k (MvPolynomial σ k)) :
    Module.End k (MvPolynomial σ k) :=
  (basisMonomials σ k).constr k fun d =>
    weightedHomogeneousComponent w (Finsupp.weight w d + j) (Q (monomial d 1))

/-- The homogeneous part of `Q` takes a monomial of weight `m` to the component of weight `m + j` of
its image under `Q`. -/
theorem homogeneousPart_monomial (j : ℤ) (Q : Module.End k (MvPolynomial σ k)) (d : σ →₀ ℕ)
    (c : k) : homogeneousPart w j Q (monomial d c) =
      weightedHomogeneousComponent w (Finsupp.weight w d + j) (Q (monomial d c)) := by
  have h : (monomial d c : MvPolynomial σ k) = c • monomial d 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, map_smul, homogeneousPart]
  congr 1
  exact (basisMonomials σ k).constr_basis k _ d

/-- The commutator of a homogeneous part with a monomial is a homogeneous part of the commutator. -/
theorem diffOpCommutator_homogeneousPart (j : ℤ) (Q : Module.End k (MvPolynomial σ k))
    (u : σ →₀ ℕ) (a : k) :
    diffOpCommutator (AlgHom.id k _) (homogeneousPart w j Q) (monomial u a) =
      homogeneousPart w (j + Finsupp.weight w u)
        (diffOpCommutator (AlgHom.id k _) Q (monomial u a)) := by
  refine end_ext_monomial fun d c => ?_
  change homogeneousPart w j Q (monomial u a * monomial d c) -
    monomial u a * homogeneousPart w j Q (monomial d c) = homogeneousPart w _ _ (monomial d c)
  rw [homogeneousPart_monomial, homogeneousPart_monomial,
    ← weightedHomogeneousComponent_monomial_mul, monomial_mul, homogeneousPart_monomial]
  change _ = weightedHomogeneousComponent w _
    (Q (monomial u a * monomial d c) - monomial u a * Q (monomial d c))
  rw [map_sub, monomial_mul, map_add]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

/-- The homogeneous parts of an operator have its order. -/
theorem homogeneousPart_mem {n : ℕ} (j : ℤ) {Q : Module.End k (MvPolynomial σ k)}
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k (MvPolynomial σ k)) n) :
    homogeneousPart w j Q ∈ diffOpOrderLT (AlgHom.id k (MvPolynomial σ k)) n := by
  induction n generalizing j Q with
  | zero =>
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at hQ ⊢
    refine end_ext_monomial fun d c => ?_
    exact (homogeneousPart_monomial w j Q d c).trans (by rw [hQ, LinearMap.zero_apply, map_zero])
  | succ n ih =>
    intro b
    induction b using MvPolynomial.induction_on' with
    | monomial u a =>
      rw [diffOpCommutator_homogeneousPart]
      exact ih _ (hQ _)
    | add p q hp hq =>
      convert add_mem hp hq
      refine LinearMap.ext fun f => ?_
      change homogeneousPart w j Q ((p + q) * f) - (p + q) * homogeneousPart w j Q f =
        homogeneousPart w j Q (p * f) - p * homogeneousPart w j Q f +
          (homogeneousPart w j Q (q * f) - q * homogeneousPart w j Q f)
      rw [add_mul, add_mul, map_add]
      abel

/-- **A differential operator on polynomials is the sum of its homogeneous parts**, finitely many of
which are nonzero. -/
theorem exists_sum_homogeneousPart [Finite σ] {n : ℕ} {Q : Module.End k (MvPolynomial σ k)}
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k (MvPolynomial σ k)) n) :
    ∃ s : Finset ℤ, Q = ∑ j ∈ s, homogeneousPart w j Q := by
  have hfin : (⋃ d ∈ {d : σ →₀ ℕ | d.degree ≤ n}, {j : ℤ |
      weightedHomogeneousComponent w (Finsupp.weight w d + j) (Q (monomial d 1)) ≠ 0}).Finite :=
    (Finsupp.finite_of_degree_le n).biUnion fun d _ =>
      (weightedHomogeneousComponent_finsupp (Q (monomial d 1))).preimage
        (add_right_injective (Finsupp.weight w d)).injOn
  refine ⟨hfin.toFinset, end_ext_monomial fun d c => ?_⟩
  have h0 (j : ℤ) (hj : j ∉ hfin.toFinset) : homogeneousPart w j Q = 0 := by
    refine eq_zero_of_monomial (homogeneousPart_mem w j hQ) fun d hd => ?_
    rw [homogeneousPart_monomial]
    by_contra h
    exact hj (hfin.mem_toFinset.2 (Set.mem_biUnion (Set.mem_ofPred_eq ▸ hd.le) h))
  rw [LinearMap.sum_apply, ← finsum_weightedHomogeneousComponent w (Q (monomial d c)),
    ← finsum_comp_equiv (Equiv.addLeft (Finsupp.weight w d))]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
  · exact Finset.sum_congr rfl fun j _ => (homogeneousPart_monomial w j Q d c).symm
  · intro j hj
    by_contra h
    refine hj ((homogeneousPart_monomial w j Q d c).symm.trans ?_)
    rw [h0 j h, LinearMap.zero_apply]

end ComplementaryLemmas
