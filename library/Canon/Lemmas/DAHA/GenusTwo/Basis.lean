/-
The eigenfamily is a basis of the symmetric polynomials.
-/
import Canon.Lemmas.DAHA.GenusTwo.Symmetric
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The eigenbasis of the symmetric polynomials

The three sums `X k + (X k)⁻¹` are algebraically independent: a polynomial relation between them
vanishes at every point whose coordinates are values of `v + v⁻¹`. Hence the eigenfamily, which
comes from a basis of polynomials and spans, is a basis of the symmetric polynomials.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] [CharZero K]

/-- The three symmetric variables are algebraically independent. -/
theorem aeval_symVar_injective :
    Function.Injective (MvPolynomial.aeval (R := K) fun k : Fin 3 => (symVar k : RatFun K)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  set N := p.totalDegree
  have hN : ∀ n ∈ p.support, ∀ i, n i ≤ N := by
    intro n hn i
    refine le_trans ?_ (MvPolynomial.le_totalDegree hn)
    rcases Decidable.em (i ∈ n.support) with hi | hi
    · exact Finset.single_le_sum (f := fun j => n j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  let Q : MvPolynomial (Fin 3) K := ∑ n ∈ p.support, MvPolynomial.C (p.coeff n) *
    ∏ i, (MvPolynomial.X i ^ 2 + 1) ^ n i * MvPolynomial.X i ^ (N - n i)
  have key : ∀ {L : Type _} [Field L] [Algebra K L] (v : Fin 3 → L), (∀ i, v i ≠ 0) →
      MvPolynomial.aeval v Q =
        MvPolynomial.aeval (fun i => v i + (v i)⁻¹) p * ∏ i, v i ^ N := by
    intro L _ _ v hv
    rw [MvPolynomial.aeval_def (fun i => v i + (v i)⁻¹), MvPolynomial.eval₂_eq', Finset.sum_mul]
    simp only [Q, map_sum, map_mul, MvPolynomial.aeval_C, map_prod, map_pow, map_add, map_one,
      MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_sub_mul_pow _ (hN n hn i), pow_sub_mul_pow _ (hN n hn i),
      show v i ^ 2 + 1 = (v i + (v i)⁻¹) * v i by field_simp [hv i], mul_pow, mul_assoc,
      ← pow_add, Nat.add_sub_cancel' (hN n hn i)]
  have hQ : Q = 0 := by
    refine IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K) ?_
    have := key (fun i => (X i : RatFun K)) X_ne_zero
    rw [show MvPolynomial.aeval (fun i => (X i : RatFun K) + (X i)⁻¹) p = 0 from hp, zero_mul]
      at this
    rw [map_zero, ← this]
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := IsScalarTower.toAlgHom K (MvPolynomial (Fin 3) K) (RatFun K))
      (g := MvPolynomial.aeval fun i => (X i : RatFun K)) fun i => by simp [X]) Q
  refine MvPolynomial.funext_set
    (fun _ => Set.range fun n : ℕ => ((n : K) + 1) + ((n : K) + 1)⁻¹) (fun _ => ?_) fun v hv => ?_
  · refine Set.infinite_range_of_injective fun a b hab => ?_
    have ha : (a : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero a
    have hb : (b : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero b
    have h : ((a : K) - b) * (((a : K) + 1) * ((b : K) + 1) - 1) = 0 := by
      field_simp at hab; linear_combination hab
    rcases mul_eq_zero.mp h with h | h
    · exact_mod_cast sub_eq_zero.mp h
    · have : (a + 1) * (b + 1) = 1 := by exact_mod_cast sub_eq_zero.mp h
      obtain ⟨h₁, h₂⟩ := mul_eq_one.mp this
      omega
  · choose n hn using fun i => hv i (Set.mem_univ i)
    have h := key (fun i => (n i : K) + 1) fun i => Nat.cast_add_one_ne_zero (n i)
    simp only [hQ, map_zero] at h
    have hne : ∏ i : Fin 3, ((n i : K) + 1) ^ N ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Nat.cast_add_one_ne_zero (n i))
    rw [map_zero, show v = fun i => ((n i : K) + 1) + ((n i : K) + 1)⁻¹ from
      funext fun i => (hn i).symm]
    exact (mul_eq_zero.mp h.symm).resolve_right hne

/-- A member of the eigenfamily, as a symmetric polynomial. -/
def eigenElement (u w : Kˣ) (a b c : ℤ) : symmetricPolynomials K :=
  ⟨eigenVector u w a b c, eigenVector_mem u w a b c⟩

/-- The eigenfamily is linearly independent. -/
theorem linearIndependent_eigenElement {u w : Kˣ} (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    LinearIndependent K fun d : ℕ × ℕ × ℕ => eigenElement u w d.1 d.2.1 d.2.2 := by
  refine LinearIndependent.of_comp (symmetricPolynomials K).subtype ?_
  have := (linearIndependent_eigenPoly h).map' (MvPolynomial.aeval (R := K)
    fun k : Fin 3 => (symVar k : RatFun K)).toLinearMap
    (LinearMap.ker_eq_bot.mpr aeval_symVar_injective)
  exact this

/-- The eigenfamily spans the symmetric polynomials. -/
theorem span_eigenElement {u w : Kˣ} (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    Submodule.span K (Set.range fun d : ℕ × ℕ × ℕ => eigenElement u w d.1 d.2.1 d.2.2) = ⊤ := by
  refine Submodule.map_injective_of_injective (symmetricPolynomials K).injective_subtype ?_
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (symmetricPolynomials_le_span h)
  rintro _ ⟨d, rfl⟩
  exact eigenVector_mem u w _ _ _

/-- The basis of eigenvectors, by excesses. -/
def eigenBasis {u w : Kˣ} (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) :
    Module.Basis (ℕ × ℕ × ℕ) K (symmetricPolynomials K) :=
  Module.Basis.mk (linearIndependent_eigenElement h) (span_eigenElement h).ge

/-- A vector of the basis is the eigenvector of its excesses. -/
theorem eigenBasis_apply {u w : Kˣ} (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (d : ℕ × ℕ × ℕ) :
    eigenBasis h d = eigenElement u w d.1 d.2.1 d.2.2 :=
  Module.Basis.mk_apply _ _ d

end GenusTwoDAHA
