/-
Evaluation of polynomial cohomology rings at nilpotent elements.
-/
import Canon.Lemmas.ComplementaryLemmas.PeriodicCohomology.AdditiveMap
import Canon.Lemmas.ComplementaryLemmas.PeriodicCohomology.RingWeights
import Canon.Lemmas.SingularCohomology.GysinPolynomial

/-!
# Evaluation of polynomial cohomology rings

Let the cohomology ring of a space be the polynomial ring over `R` on integral classes of degree
two.  Evaluation at nilpotent elements of weight `-1` is a homomorphism that vanishes in high
degrees.  It sends the part of weight `k` of a class of degree `2k` to the part of weight zero of
its value.

## Main results

* `ComplementaryLemmas.PeriodicCohomology.exists_evaluation`.
-/

open DirectSum AlgebraicTopology MvPolynomial

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {σ : Type} {wt : σ → ℕ}
  (hwt : ∀ i, Even (wt i)) (v : ∀ i, singularCohomologyB ℤ X ℤ (wt i))

/-- The value of a monomial with coefficient `1` is integral. -/
theorem evenEval_monomial (d : σ →₀ ℕ) (r : R) :
    evenEval R wt hwt (fun i => coefficientClassMap (Int.castRingHom R) (wt i) (v i))
        (monomial d r) =
      r • coefficientMap (Int.castRingHom R) (evenEval ℤ wt hwt v (monomial d 1)) := by
  have h : ((evenEval R wt hwt fun i => coefficientClassMap (Int.castRingHom R) (wt i) (v i)) :
      MvPolynomial σ R →+* ⨁ n, singularCohomologyB R X R n).comp
        (MvPolynomial.map (Int.castRingHom R)) =
      (coefficientMap (Int.castRingHom R)).comp
        ((evenEval ℤ wt hwt v : MvPolynomial σ ℤ →+* ⨁ n, singularCohomologyB ℤ X ℤ n)) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    simp only [RingHom.comp_apply, map_X, RingHom.coe_coe, evenEval_X, coefficientMap_of]
  have h' := DFunLike.congr_fun h (monomial d 1)
  simp only [RingHom.comp_apply, map_monomial, RingHom.coe_coe, map_one] at h'
  rw [← h', ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- The action of an additive map on the value of a monomial. -/
theorem additiveMap_evenEval_monomial (f : R →+ R) (d : σ →₀ ℕ) (r : R) :
    additiveMap f (evenEval R wt hwt
        (fun i => coefficientClassMap (Int.castRingHom R) (wt i) (v i)) (monomial d r)) =
      evenEval R wt hwt (fun i => coefficientClassMap (Int.castRingHom R) (wt i) (v i))
        (monomial d (f r)) := by
  rw [evenEval_monomial, evenEval_monomial, additiveMap_smul_coefficientMap]

variable {C : Type} [CommRing C] (p : RingWeights R) (q : RingWeights C) {ι : R →+* C}
  (hι : ∀ j r, q.part j (ι r) = ι (p.part j r)) {θ : σ → C} (hθ : ∀ i, q.part (-1) (θ i) = θ i)

include hθ in
/-- The weight of a monomial in elements of weight `-1`. -/
theorem part_prod (d : σ →₀ ℕ) (s : Finset σ) :
    q.part (-∑ i ∈ s, (d i : ℤ)) (∏ i ∈ s, θ i ^ d i) = ∏ i ∈ s, θ i ^ d i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, neg_zero, q.part_one]
  | insert i s hi h =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      q.part_mul_of (i := d i * -1) (j := -∑ i ∈ s, (d i : ℤ)) (by ring) (q.part_pow (hθ i) _), h]

include hι hθ in
/-- **Evaluation.**  Let the cohomology ring be polynomial on integral classes of degree two.
There is a homomorphism with given nilpotent values of weight `-1` at these classes.  It vanishes in
high degrees, and it sends the part of weight `k` of a class of degree `2k` to the part of weight
zero of its value. -/
theorem exists_evaluation [Fintype σ] (h₂ : ∀ i, wt i = 2)
    (hb : Function.Bijective (evenEval R wt hwt fun i =>
      coefficientClassMap (Int.castRingHom R) (wt i) (v i)))
    (hn : ∀ i, IsNilpotent (θ i)) :
    ∃ E : (⨁ n, singularCohomologyB R X R n) →+* C,
      (∀ (r : R) x, E (r • x) = ι r * E x) ∧
      (∀ i, E (DirectSum.of (fun n => singularCohomologyB R X R n) (wt i)
        (coefficientClassMap (Int.castRingHom R) (wt i) (v i))) = θ i) ∧
      (∃ N, ∀ n ≥ N, ∀ a, E (DirectSum.of (fun n => singularCohomologyB R X R n) n a) = 0) ∧
      ∀ (k : ℕ) a, q.part 0 (E (DirectSum.of (fun n => singularCohomologyB R X R n) (2 * k) a)) =
        E (DirectSum.of (fun n => singularCohomologyB R X R n) (2 * k)
          (additiveClassMap (p.part k) (2 * k) a)) := by
  let Ψ := AlgEquiv.ofBijective _ hb
  let E : (⨁ n, singularCohomologyB R X R n) →+* C :=
    (eval₂Hom ι θ).comp (Ψ.symm : (⨁ n, singularCohomologyB R X R n) →+* MvPolynomial σ R)
  have hE (Q : MvPolynomial σ R) : E (evenEval R wt hwt
      (fun i => coefficientClassMap (Int.castRingHom R) (wt i) (v i)) Q) = eval₂ ι θ Q :=
    congrArg (eval₂Hom ι θ) (Ψ.symm_apply_apply Q)
  have hw (d : σ →₀ ℕ) : Finsupp.weight wt d = 2 * ∑ i, d i := by
    rw [Finsupp.weight_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h₂, smul_eq_mul, mul_comm]
  have hQ (n : ℕ) (a : singularCohomologyB R X R n) : ∃ Q : MvPolynomial σ R,
      Q.IsWeightedHomogeneous wt n ∧ evenEval R wt hwt
        (fun i => coefficientClassMap (Int.castRingHom R) (wt i) (v i)) Q =
          DirectSum.of (fun n => singularCohomologyB R X R n) n a := by
    obtain ⟨Q, hQ⟩ := hb.2 (DirectSum.of (fun n => singularCohomologyB R X R n) n a)
    refine ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous n Q, ?_⟩
    rw [← of_evenEval_apply, hQ, DirectSum.of_eq_same]
  refine ⟨E, fun r x => ?_, fun i => ?_, ?_, fun k a => ?_⟩
  · obtain ⟨Q, rfl⟩ := hb.2 x
    rw [← map_smul, hE, hE, smul_eq_C_mul, eval₂_mul, eval₂_C]
  · have e := hE (MvPolynomial.X i)
    rwa [evenEval_X, eval₂_X] at e
  · choose M hM using hn
    refine ⟨2 * (∑ i, M i) + 1, fun n hN a => ?_⟩
    obtain ⟨Q, h, e⟩ := hQ n a
    rw [← e, hE, eval₂_eq']
    refine Finset.sum_eq_zero fun d hd => ?_
    have h' := h (mem_support_iff.1 hd)
    rw [hw] at h'
    obtain ⟨i, hi⟩ : ∃ i, M i ≤ d i := by
      by_contra hlt
      push Not at hlt
      have : ∑ i, d i ≤ ∑ i, M i := Finset.sum_le_sum fun i _ => (hlt i).le
      omega
    have h₀ : θ i ^ d i = 0 := pow_eq_zero_of_le hi (hM i)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h₀, mul_zero]
  · obtain ⟨Q, h, e⟩ := hQ (2 * k) a
    rw [← additiveMap_of, ← e, hE, Q.as_sum]
    simp only [map_sum, additiveMap_evenEval_monomial, hE, eval₂_sum, eval₂_monomial]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h' := h (mem_support_iff.1 hd)
    rw [hw] at h'
    have hk : -∑ i, (d i : ℤ) + k = 0 := by
      have : ∑ i, d i = k := by omega
      rw [← this]
      push_cast
      ring
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, mul_comm,
      q.part_mul_of hk (part_prod q hθ d Finset.univ), hι, mul_comm]

end ComplementaryLemmas.PeriodicCohomology
