import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Burau.Markov
import Canon.Lemmas.Burau.Skein
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.Burau.Values
import Canon.Lemmas.LaurentPolynomial.ConwayVariable
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant

/-!
# A family of polynomials on all braids with the properties of the Conway polynomial

For every braid `β`, on any number `n` of strands, the Alexander polynomial `Δ` of its closure
determines a polynomial `c(β)` with integer coefficients by the change of variable
`z = T - T⁻¹`: `c(β)(T - T⁻¹) = Δ(T²)` when `n - 1 - e` is even for the exponent sum `e` of
`β`, and `c(β)(T - T⁻¹) = -T Δ(T²)` when it is odd.  This file shows that the family `c` has
the two properties by which Conway's polynomial of oriented links is defined, read on closed
braids: it takes the value `1` on the unknot, and it satisfies the skein relation
`c(α σᵢ γ) - c(α σᵢ⁻¹ γ) = z c(α γ)`.  It is an invariant of Markov equivalence.

## Main statements

* `Burau.exists_aeval_eq_ite_mul_mapDomain_alexander`: for every braid there is a polynomial
  that the change of variable turns into the Alexander polynomial of the closed braid.
* `Burau.exists_conwayFamily`: there is a family of polynomials on all braids that satisfies
  the relation with the Alexander polynomial, is invariant under Markov equivalence, takes the
  value `1` on the empty braid and on the braid with one strand, and satisfies Conway's skein
  relation.
-/

open LaurentPolynomial
open Polynomial (aeval X)
open Braid.BraidGroup (σ inclSucc exponentSum)

namespace Burau

/-- For every braid there is a polynomial that satisfies the relation between the Conway
polynomial and the Alexander polynomial of its closure: `C(T - T⁻¹) = Δ(T²)` when the number
of strands minus one has the parity of the exponent sum, and `C(T - T⁻¹) = -T Δ(T²)`
otherwise. -/
theorem exists_aeval_eq_ite_mul_mapDomain_alexander {m : ℕ} (β : Braid.BraidGroup m) :
    ∃ C : Polynomial ℤ, aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
  by_cases he : Even (((m - 1 : ℕ) : ℤ) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))
  · obtain ⟨C, hC⟩ := exists_aeval_eq_mapDomain_of_invert_eq (invert_alexander β he)
    exact ⟨C, by rw [if_pos he, one_mul, hC]⟩
  · obtain ⟨C, hC⟩ := exists_aeval_eq_neg_T_mul_mapDomain_of_invert_eq
      (invert_alexander_of_odd β (Int.not_even_iff_odd.mp he))
    exact ⟨C, by rw [if_neg he, hC]⟩

/-- Two polynomials that the change of variable `z = T - T⁻¹` turns into the Alexander
polynomials of two closed braids are equal, when the Alexander polynomials are equal and the
two numbers of strands minus one minus the exponent sum have the same parity. -/
theorem eq_of_aeval_eq_ite_mul_mapDomain_alexander {m n : ℕ} {β : Braid.BraidGroup m}
    {γ : Braid.BraidGroup n} {C D : Polynomial ℤ}
    (hC : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β))
    (hD : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) D =
      (if Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n γ))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander γ))
    (hpar : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) ↔
      Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n γ)))
    (hΔ : alexander β = alexander γ) : C = D := by
  apply aeval_T_sub_T_neg_injective
  rw [hC, hD, hΔ]
  by_cases he : Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n γ))
  · rw [if_pos he, if_pos (hpar.2 he)]
  · rw [if_neg he, if_neg (fun h => he (hpar.1 h))]

/-- A family of polynomials on all braids that the change of variable `z = T - T⁻¹` turns
into the Alexander polynomials of the closed braids satisfies Conway's skein relation
`c(α σᵢ γ) - c(α σᵢ⁻¹ γ) = z c(α γ)`. -/
theorem skein_of_aeval_eq_ite_mul_mapDomain_alexander
    (c : (Σ n, Braid.BraidGroup n) → Polynomial ℤ)
    (hc : ∀ (n : ℕ) (β : Braid.BraidGroup n),
      aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (c ⟨n, β⟩) =
        (if Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n β))
          then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β))
    (m : ℕ) (α γ : Braid.BraidGroup m) (i : Fin (m - 1)) :
    c ⟨m, α * σ i * γ⟩ - c ⟨m, α * (σ i)⁻¹ * γ⟩ = X * c ⟨m, α * γ⟩ := by
  apply aeval_T_sub_T_neg_injective
  obtain ⟨h1, h2⟩ := toAdd_exponentSum_mul_σ_mul α γ i
  have hT1 : (T 1 : LaurentPolynomial ℤ) * T (-2) = T (-1) := by rw [← T_add]; rfl
  have hT2 : (T 1 : LaurentPolynomial ℤ) * T 1 = T 2 := by rw [← T_add]; rfl
  have hT3 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; exact T_zero
  rw [map_sub, map_mul, Polynomial.aeval_X, hc, hc, hc, h1, h2]
  rcases Int.even_or_odd (((m - 1 : ℕ) : ℤ) -
      Multiplicative.toAdd (exponentSum m (α * γ))) with he | ho
  · have hp : ¬ Even (((m - 1 : ℕ) : ℤ) -
        (Multiplicative.toAdd (exponentSum m (α * γ)) + 1)) := by
      rw [Int.not_even_iff_odd]
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    have hq : ¬ Even (((m - 1 : ℕ) : ℤ) -
        (Multiplicative.toAdd (exponentSum m (α * γ)) - 1)) := by
      rw [Int.not_even_iff_odd]
      obtain ⟨k, hk⟩ := he
      exact ⟨k, by omega⟩
    have key := congrArg (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)))
      (alexander_skein_of_even α γ i he)
    rw [map_sub, map_mul, map_sub, map_one] at key
    simp only [mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T] at key
    rw [show (2 * -1 : ℤ) = -2 from rfl] at key
    rw [if_neg hp, if_neg hq, if_pos he]
    linear_combination (-T 1 : LaurentPolynomial ℤ) * key -
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander (α * γ)) * hT1
  · have hp : Even (((m - 1 : ℕ) : ℤ) -
        (Multiplicative.toAdd (exponentSum m (α * γ)) + 1)) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, by omega⟩
    have hq : Even (((m - 1 : ℕ) : ℤ) -
        (Multiplicative.toAdd (exponentSum m (α * γ)) - 1)) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k + 1, by omega⟩
    have key := congrArg (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ)))
      (alexander_skein_of_odd α γ i ho)
    rw [map_sub, map_mul, map_sub, map_one] at key
    simp only [mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T] at key
    rw [show (2 * 1 : ℤ) = 2 from rfl] at key
    rw [if_pos hp, if_pos hq, if_neg (Int.not_even_iff_odd.mpr ho)]
    linear_combination key +
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander (α * γ)) * hT2 -
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander (α * γ)) * hT3

/-- There is a family of polynomials with integer coefficients on the braids of all numbers
of strands with these properties: the change of variable `z = T - T⁻¹` turns the polynomial
of a braid into the Alexander polynomial of its closure (`C(T - T⁻¹) = Δ(T²)` when the number
of strands minus one has the parity of the exponent sum, `C(T - T⁻¹) = -T Δ(T²)` otherwise);
Markov equivalent braids have the same polynomial; the empty braid and the braid with one
strand, whose closure is the unknot, have the polynomial `1`; and Conway's skein relation
`c(α σᵢ γ) - c(α σᵢ⁻¹ γ) = z c(α γ)` holds. -/
theorem exists_conwayFamily :
    ∃ c : (Σ n, Braid.BraidGroup n) → Polynomial ℤ,
      (∀ (n : ℕ) (β : Braid.BraidGroup n),
        aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (c ⟨n, β⟩) =
          (if Even (((n - 1 : ℕ) : ℤ) -
              Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β))
            then 1 else -T 1) *
            AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) ∧
      (∀ x y, Braid.MarkovEquiv x y → c x = c y) ∧ c ⟨0, 1⟩ = 1 ∧ c ⟨1, 1⟩ = 1 ∧
      ∀ (n : ℕ) (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
        c ⟨n, α * σ i * γ⟩ - c ⟨n, α * (σ i)⁻¹ * γ⟩ = X * c ⟨n, α * γ⟩ := by
  choose f hf using fun x : Σ n, Braid.BraidGroup n =>
    exists_aeval_eq_ite_mul_mapDomain_alexander x.2
  have hc : ∀ (n : ℕ) (β : Braid.BraidGroup n),
      aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (f ⟨n, β⟩) =
        (if Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n β))
          then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) :=
    fun n β => hf ⟨n, β⟩
  have h2 : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (1 : LaurentPolynomial ℤ) = 1 := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_one]
  refine ⟨f, hc, ?_, ?_, ?_, skein_of_aeval_eq_ite_mul_mapDomain_alexander f hc⟩
  · intro x y h
    refine Braid.MarkovEquiv.eq_of_invariant (fun n β => f ⟨n, β⟩) ?_ ?_ ?_ h
    · intro n α γ
      refine eq_of_aeval_eq_ite_mul_mapDomain_alexander (hc n _) (hc n _) ?_ ?_
      · have h1 := Braid.BraidGroup.exponentSum_conj α⁻¹ γ
        rw [inv_inv] at h1
        rw [h1]
      · have h1 := Braid.BraidGroup.exponentSum_conj α⁻¹ γ
        have h2 := alex_conj tUnit 1 α⁻¹ γ
        rw [inv_inv] at h1 h2
        rw [alexander_eq, alexander_eq, h2, h1]
    · intro n γ
      refine eq_of_aeval_eq_ite_mul_mapDomain_alexander (hc _ _) (hc _ _) ?_ ?_
      · rw [Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ]
        have e : (((n + 2 - 1 : ℕ) : ℤ) - (Multiplicative.toAdd (exponentSum (n + 1) γ) + 1)) =
            ((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum (n + 1) γ) := by
          push_cast
          omega
        rw [e]
      · rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ,
          Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ]
        congr 2
        push_cast
        omega
    · intro n γ
      refine eq_of_aeval_eq_ite_mul_mapDomain_alexander (hc _ _) (hc _ _) ?_ ?_
      · rw [Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv]
        have e : (((n + 2 - 1 : ℕ) : ℤ) - (Multiplicative.toAdd (exponentSum (n + 1) γ) - 1)) =
            ((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum (n + 1) γ) + 2 := by
          push_cast
          omega
        rw [e, Int.even_add]
        simp
      · rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ_inv,
          Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv, tUnit_inv_val, inv_one,
          Units.val_one, mul_one, ← mul_assoc, ← T_add]
        congr 2
        push_cast
        omega
  · apply aeval_T_sub_T_neg_injective
    have h : alexander (1 : Braid.BraidGroup 0) = 1 := by
      have : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
      rw [alexander_eq, alex, Matrix.det_isEmpty, map_one]
      simp
    rw [hc, h, h2]
    simp
  · apply aeval_T_sub_T_neg_injective
    have h : alexander (1 : Braid.BraidGroup 1) = 1 := by
      rw [alexander_eq, alex_one_strand, map_one]
      simp
    rw [hc, h, h2]
    simp

end Burau
