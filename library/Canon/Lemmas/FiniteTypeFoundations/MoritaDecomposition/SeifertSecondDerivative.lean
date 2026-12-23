import Canon.Algebra.LaurentDerivative
import Canon.Lemmas.LaurentPolynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The second derivative of a Seifert determinant

For an integral matrix `M` of size `2h` the Laurent polynomial `T ^ (-h) det (1 + (1 - T) M)` has
second derivative `h (h + 1) + 2 h tr M + (tr M)² - tr (M²)` at `1`.  With `M = J⁻¹ Vᵀ`, where
`V - Vᵀ = J` is symplectic, this is the Alexander polynomial of the knot with Seifert matrix `V`.

## Main results

* `FiniteTypeFoundations.two_mul_coeff_two_det_one_add_X_smul`: the second elementary function.
* `FiniteTypeFoundations.eval₂_one_derivative_derivative_T_mul_det`: the second derivative.
-/

open LaurentPolynomial Polynomial Finset
open scoped LaurentPolynomial

noncomputable section

namespace FiniteTypeFoundations

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Twice the coefficient of `X²` in `det (1 + X M)` is `(tr M)² - tr (M²)`. -/
theorem two_mul_coeff_two_det_one_add_X_smul {R : Type*} [CommRing R] (M : Matrix n n R) :
    2 * (Matrix.det (1 + (Polynomial.X : R[X]) • M.map Polynomial.C)).coeff 2 =
      M.trace ^ 2 - (M * M).trace := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  set F : n → n → R := fun i j => M i i * M j j - M i j * M j i with hF
  have hfib : ∀ s ∈ (Finset.univ : Finset n).powersetCard 2,
      2 * (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det =
        ∑ p ∈ s.offDiag, F p.1 p.2 := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
    have hdet : (M.submatrix (Subtype.val : ({a, b} : Finset n) → n) Subtype.val).det = F a b := by
      have hbij : Function.Bijective
          (![⟨a, by simp⟩, ⟨b, by simp⟩] : Fin 2 → ({a, b} : Finset n)) := by
        constructor
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        · rintro ⟨x, hx⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact ⟨0, rfl⟩
          · exact ⟨1, Subtype.ext (Finset.mem_singleton.1 hx).symm⟩
      rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hbij), Matrix.det_fin_two]
      rfl
    have hoff : ({a, b} : Finset n).offDiag = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hx | hx, hy | hy, hxy⟩ <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hab, hab.symm]
    rw [hdet, hoff, Finset.sum_pair (by simp [hab])]
    simp only [hF]
    ring
  have hall : (∑ s ∈ (Finset.univ : Finset n).powersetCard 2, ∑ p ∈ s.offDiag, F p.1 p.2) =
      ∑ p ∈ (Finset.univ : Finset n).offDiag, F p.1 p.2 := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_offDiag, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨s, _, _, _, h⟩ => h, fun h =>
        ⟨{x, y}, ⟨Finset.subset_univ _, Finset.card_pair h⟩, by simp, by simp, h⟩⟩
    · intro s hs t ht hst
      refine Finset.disjoint_left.2 fun p hps hpt => hst ?_
      obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.1 hps
      obtain ⟨hx', hy', -⟩ := Finset.mem_offDiag.1 hpt
      have key : ∀ u : Finset n, u.card = 2 → p.1 ∈ u → p.2 ∈ u → u = {p.1, p.2} :=
        fun u hu h1 h2 =>
          (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, h1, h2])
          (by rw [hu, Finset.card_pair hxy])).symm
      rw [key s (Finset.mem_powersetCard.1 hs).2 hx hy,
        key t (Finset.mem_powersetCard.1 ht).2 hx' hy']
  rw [Finset.mul_sum, Finset.sum_congr rfl hfib, hall]
  have hdiag : ∑ p ∈ (Finset.univ : Finset n).diag, F p.1 p.2 = 0 := by
    simp [Finset.sum_diag, hF]
  have htot := Finset.sum_union (s₁ := (Finset.univ : Finset n).diag)
    (s₂ := (Finset.univ : Finset n).offDiag) (f := fun p => F p.1 p.2)
    (Finset.disjoint_diag_offDiag _)
  rw [Finset.diag_union_offDiag, hdiag, zero_add, Finset.sum_product] at htot
  rw [← htot]
  simp only [hF, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq,
    Finset.sum_mul_sum]

/-- The second derivative at `1` of a product. -/
theorem eval₂_one_derivative_derivative_mul (f g : ℤ[T;T⁻¹]) :
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
        (LaurentPolynomial.derivative (f * g))) =
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
          (LaurentPolynomial.derivative f)) * (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) g +
        2 * (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative f) *
            (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative g) +
        (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) f * (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)
            (LaurentPolynomial.derivative (LaurentPolynomial.derivative g)) := by
  simp only [LaurentPolynomial.derivative_mul, map_add, map_mul]
  ring

/-- The first two derivatives at `1` of `T ^ k`. -/
theorem eval₂_one_derivative_T (k : ℤ) :
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative (LaurentPolynomial.T
        k)) = k ∧
      (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
          (LaurentPolynomial.derivative (LaurentPolynomial.T k))) =
        k * (k - 1) := by
  have h : (LaurentPolynomial.T k : ℤ[T;T⁻¹]).coeff = Finsupp.single k 1 :=
    AddMonoidAlgebra.coeff_single _ _
  constructor
  · rw [LaurentPolynomial.eval₂_one_derivative, h, Finsupp.sum_single_index (by simp)]
    simp
  · rw [LaurentPolynomial.eval₂_one_derivative_derivative, h, Finsupp.sum_single_index (by simp)]
    simp

/-- The first three derivatives at `1` of `(1 - T) ^ m`. -/
theorem eval₂_one_one_sub_T_pow (m : ℕ) :
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) ((1 - LaurentPolynomial.T 1) ^ m) = (if m = 0 then
        1 else 0) ∧
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative ((1 -
        LaurentPolynomial.T 1) ^ m)) =
      (if m = 1 then -1 else 0) ∧
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
        (LaurentPolynomial.derivative
      ((1 - LaurentPolynomial.T 1) ^ m))) = (if m = 2 then 2 else 0) := by
  induction m with
  | zero => simp [LaurentPolynomial.derivative_one]
  | succ m ih =>
    have h0 : (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (1 - LaurentPolynomial.T 1) = 0 := by simp
    have h1 : (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative (1 -
        LaurentPolynomial.T 1)) = -1 := by
      simp [LaurentPolynomial.derivative_one, (eval₂_one_derivative_T 1).1]
    have h2 : (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
        (LaurentPolynomial.derivative
        (1 - LaurentPolynomial.T 1))) = 0 := by
      simp [LaurentPolynomial.derivative_one, (eval₂_one_derivative_T 1).2]
    obtain ⟨i0, i1, i2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp [pow_succ, h0]
    · rw [pow_succ, LaurentPolynomial.derivative_mul, map_add, map_mul, map_mul, h0, h1, i0]
      rcases m with _ | m <;> simp
    · rw [pow_succ, eval₂_one_derivative_derivative_mul, h0, h1, h2, i1]
      rcases m with _ | _ | m <;> simp

/-- The second derivative at `1` of `T ^ k p (1 - T)`. -/
theorem eval₂_one_derivative_derivative_T_mul_aeval (k : ℤ) (p : ℤ[X]) :
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
        (LaurentPolynomial.derivative
      (LaurentPolynomial.T k * Polynomial.aeval (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) p))) =
      k * (k - 1) * p.coeff 0 - 2 * k * p.coeff 1 + 2 * p.coeff 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, Polynomial.coeff_add]
    rw [hp, hq]; ring
  | monomial m a =>
    obtain ⟨i0, i1, i2⟩ := eval₂_one_one_sub_T_pow m
    obtain ⟨hT1, hT2⟩ := eval₂_one_derivative_T k
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]
    simp only [map_zsmul, smul_eq_mul]
    rw [eval₂_one_derivative_derivative_mul, hT1, hT2, i0, i1, i2, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    rcases m with _ | _ | _ | m <;> simp <;> ring

/-- The second derivative at `1` of `T ^ (-h) det (1 + (1 - T) M)`. -/
theorem eval₂_one_derivative_derivative_T_mul_det (h : ℕ) (M : Matrix n n ℤ) :
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) (LaurentPolynomial.derivative
        (LaurentPolynomial.derivative
      (LaurentPolynomial.T (-h : ℤ) *
        Matrix.det (1 + (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • M.map (algebraMap ℤ ℤ[T;T⁻¹]))))) =
      h * (h + 1) + 2 * h * M.trace + M.trace ^ 2 - (M * M).trace := by
  set p : ℤ[X] := Matrix.det (1 + (Polynomial.X : ℤ[X]) • M.map Polynomial.C) with hp
  have hmap : Polynomial.aeval (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) p =
      Matrix.det (1 + (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • M.map (algebraMap ℤ ℤ[T;T⁻¹])) := by
    rw [hp, AlgHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.aeval (1 - LaurentPolynomial.T 1 : ℤ[T;T⁻¹]))]
  have h0 : p.coeff 0 = 1 := by
    rw [hp, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]; simp
  have h1 : p.coeff 1 = M.trace := by
    rw [hp, Matrix.coeff_det_one_add_X_smul_one]
  rw [← hmap, eval₂_one_derivative_derivative_T_mul_aeval, h0, h1]
  linear_combination two_mul_coeff_two_det_one_add_X_smul M

end FiniteTypeFoundations
