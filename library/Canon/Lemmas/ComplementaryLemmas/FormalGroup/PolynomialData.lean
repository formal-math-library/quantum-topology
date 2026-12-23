import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalEquation
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Functional equation ingredients over polynomial rings

Functional equation ingredients `(A, K, σ, 𝔞, q)` extend to the polynomial rings `A[V] ⊂ K[V]`, by
`σ(V) = V ^ q` and the ideal `𝔞 A[V]`.
-/

noncomputable section

open Finset

namespace ComplementaryLemmas.FunctionalEquation

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (D : FunctionalEquationData A K)
variable (I : Type*)

/-- The algebra map `A[V] → K[V]` acts on coefficients. -/
theorem algebraMap_mvPolynomial (f : MvPolynomial I A) :
    algebraMap (MvPolynomial I A) (MvPolynomial I K) f = MvPolynomial.map (algebraMap A K) f := rfl

variable {I} in
/-- A polynomial over `K` comes from `A[V]` exactly when its coefficients come from `A`. -/
theorem mem_range_algebraMap_iff {f : MvPolynomial I K} :
    f ∈ (algebraMap (MvPolynomial I A) (MvPolynomial I K)).range ↔
      ∀ n, MvPolynomial.coeff n f ∈ (algebraMap A K).range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩ n
    exact ⟨MvPolynomial.coeff n g, (MvPolynomial.coeff_map _ _ _).symm⟩
  · rw [← MvPolynomial.support_sum_monomial_coeff f]
    refine sum_mem fun n _ ↦ ?_
    obtain ⟨a, ha⟩ := h n
    exact ⟨MvPolynomial.monomial n a, by
      rw [algebraMap_mvPolynomial, MvPolynomial.map_monomial, ha]⟩

/-- The power of the ideal `𝔞 A[V]` consists of the polynomials with coefficients in that of `𝔞`. -/
theorem mem_map_C_pow_iff {𝔞 : Ideal A} {r : ℕ} {f : MvPolynomial I A} :
    f ∈ (𝔞.map (MvPolynomial.C (σ := I))) ^ r ↔ ∀ n, MvPolynomial.coeff n f ∈ 𝔞 ^ r := by
  rw [← Ideal.map_pow, MvPolynomial.mem_map_C_iff]

/-- An endomorphism `φ` of `A` with `φ(a) ≡ a ^ q` modulo `𝔞`, `p ∈ 𝔞`, `q` a power of `p`, extended
by `V ↦ V ^ q`, is congruent to the `q`-th power map modulo `𝔞 A[V]`. -/
theorem map_expand_sub_pow_mem_map_C {𝔞 : Ideal A} {p : ℕ} (hp : p.Prime) (hp𝔞 : (p : A) ∈ 𝔞)
    {q s : ℕ} (hq : q = p ^ s) {φ : A →+* A} (hφ : ∀ a, φ a - a ^ q ∈ 𝔞) (f : MvPolynomial I A) :
    MvPolynomial.map φ (MvPolynomial.expand q f) - f ^ q ∈ 𝔞.map MvPolynomial.C := by
  subst hq
  have hker : 𝔞.map (MvPolynomial.C (σ := I)) =
      RingHom.ker (MvPolynomial.map (σ := I) (Ideal.Quotient.mk 𝔞)) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]
  rw [hker, RingHom.mem_ker, map_sub, sub_eq_zero]
  rcases subsingleton_or_nontrivial (A ⧸ 𝔞) with h | h
  · exact MvPolynomial.ext _ _ fun n ↦ Subsingleton.elim _ _
  have : CharP (A ⧸ 𝔞) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔞)]; exact Ideal.Quotient.eq_zero_iff_mem.2 hp𝔞
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar (A ⧸ 𝔞) p := ExpChar.prime hp
  have hcomp : (Ideal.Quotient.mk 𝔞).comp φ =
      (iterateFrobenius (A ⧸ 𝔞) p s).comp (Ideal.Quotient.mk 𝔞) := by
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, ← map_pow]
    exact Ideal.Quotient.eq.2 (hφ a)
  rw [map_pow, ← MvPolynomial.map_iterateFrobenius_expand, ← MvPolynomial.map_expand,
    MvPolynomial.map_map, MvPolynomial.map_map, hcomp]

/-- Functional equation ingredients over `A[V] ⊂ K[V]`: `σ` on `K` is extended by `σ(V) = V ^ q`,
the ideal is `𝔞 A[V]`. -/
def mvPolynomialData : FunctionalEquationData (MvPolynomial I A) (MvPolynomial I K) where
  injective := MvPolynomial.map_injective _ D.injective
  σ := (MvPolynomial.map D.σ).comp (MvPolynomial.expand D.q).toRingHom
  p := D.p
  p_prime := D.p_prime
  q := D.q
  exists_q_eq := D.exists_q_eq
  𝔞 := D.𝔞.map MvPolynomial.C
  s := fun i ↦ MvPolynomial.C (D.s i)
  frobenius f := by
    obtain ⟨r, -, hq⟩ := D.exists_q_eq
    refine ⟨_, map_expand_sub_pow_mem_map_C I D.p_prime D.p_mem hq
      (fun a ↦ by simpa using restrict_pow_sub_mem D 1 a) f, ?_⟩
    rw [add_sub_cancel, algebraMap_mvPolynomial, algebraMap_mvPolynomial, MvPolynomial.map_map]
    change MvPolynomial.map D.σ (MvPolynomial.expand D.q (MvPolynomial.map (algebraMap A K) f)) = _
    rw [← MvPolynomial.map_expand, MvPolynomial.map_map]
    congr 2
    ext a
    exact (algebraMap_restrict D a).symm
  p_mem := by
    rw [← map_natCast (MvPolynomial.C (σ := I) (R := A))]
    exact Ideal.mem_map_of_mem _ D.p_mem
  s_mul_mem i f hf := by
    rw [mem_range_algebraMap_iff]
    intro n
    rw [MvPolynomial.coeff_C_mul, algebraMap_mvPolynomial, MvPolynomial.coeff_map]
    exact D.s_mul_mem i _ (MvPolynomial.mem_map_C_iff.1 hf n)
  σ_mul_mem r b hb f hf := by
    have hb' (a : A) (ha : a ∈ D.𝔞 ^ r) (n : I →₀ ℕ) :
        algebraMap A K a * MvPolynomial.coeff n b ∈ (algebraMap A K).range := by
      have := mem_range_algebraMap_iff.1 (hb (MvPolynomial.C a) (by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha)) n
      rwa [algebraMap_mvPolynomial, MvPolynomial.map_C, MvPolynomial.coeff_C_mul] at this
    rw [mem_range_algebraMap_iff]
    intro n
    classical
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun x _ ↦ ?_
    rw [algebraMap_mvPolynomial, MvPolynomial.coeff_map]
    change _ * MvPolynomial.coeff x.2 (MvPolynomial.map D.σ (MvPolynomial.expand D.q b)) ∈ _
    rw [MvPolynomial.coeff_map]
    refine D.σ_mul_mem r _ (fun a ha ↦ ?_) _ ((mem_map_C_pow_iff I).1 hf x.1)
    by_cases h : ∀ j, D.q ∣ x.2 j
    · obtain ⟨m, hm⟩ := exists_smul_eq h
      rw [hm, MvPolynomial.coeff_expand_smul _ (q_ne_zero D)]
      exact hb' a ha m
    · obtain ⟨j, hj⟩ := not_forall.1 h
      rw [MvPolynomial.coeff_expand_of_not_dvd _ hj, mul_zero]
      exact zero_mem _

end ComplementaryLemmas.FunctionalEquation
