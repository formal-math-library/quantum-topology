import Canon.Alexander.ConwayPolynomial
import Canon.Lemmas.Burau.ConwayFamily
import Canon.Lemmas.Burau.Skein
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.Burau.Values
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant

/-!
# The Conway polynomial of a closed braid

The Conway polynomial `Burau.conwayPolynomial β` of the closure of a braid `β` on at least one
strand is defined by Conway's two properties.  In terms of the Alexander polynomial `Δ = Burau.alexander β` it is the
polynomial `C` with `C(T - T⁻¹) = Δ(T²)` when the number of strands minus one has the parity of
the exponent sum; this is the case when the closure is a knot.  Otherwise it is the polynomial
`C` with `C(T - T⁻¹) = -T Δ(T²)`.

## Main statements

* `Burau.conwayPolynomial_spec`: the properties that define the Conway polynomial.
* `Burau.conwayPolynomial_eq_of_aeval`, `Burau.conwayPolynomial_eq_of_even`,
  `Burau.conwayPolynomial_eq_of_odd`: a polynomial that is related to the Alexander polynomial
  as the Conway polynomial is, is the Conway polynomial.
* `Burau.aeval_conwayPolynomial_of_even`: the relation `C(T - T⁻¹) = Δ(T²)` between the Conway
  polynomial and the Alexander polynomial.
* `Burau.aeval_conwayPolynomial`: the relation between the Conway polynomial and the Alexander
  polynomial for every braid.
* `Burau.conwayPolynomial_mul_σ_mul_sub`: Conway's skein relation
  `C(α σᵢ γ) - C(α σᵢ⁻¹ γ) = z C(α γ)` for closed braids.
* `Burau.conwayPolynomial_one_strand`, `Burau.conwayPolynomial_two_σ_pow_three`,
  `Burau.conwayPolynomial_three_figureEight`: the Conway polynomials `1`, `1 + z²` and `1 - z²`
  of the unknot, the trefoil and the figure-eight knot.
* `Burau.conwayPolynomial_two_σ_pow_two`, `Burau.conwayPolynomial_two_one`: the Conway
  polynomials `z` and `0` of the positive Hopf link and of the unlink of two components.
* `Burau.conwayPolynomial_coeff_zero_of_isCycleOn`: the constant term of the Conway polynomial
  of a knot is `1`.
-/

open scoped Manifold

open LaurentPolynomial
open Polynomial (aeval X)
open Braid.BraidGroup (σ)

namespace Burau

variable {m : ℕ}

/-- The Conway polynomial has the properties that define it: it takes the same value on Markov
equivalent braids with at least one strand, it is `1` on the braid on one strand, which closes
to the unknot, and it satisfies Conway's skein relation. -/
theorem conwayPolynomial_spec :
    (∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
        Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → conwayPolynomial α = conwayPolynomial γ) ∧
      conwayPolynomial (1 : Braid.BraidGroup 1) = 1 ∧
      ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
        conwayPolynomial (α * σ i * γ) - conwayPolynomial (α * (σ i)⁻¹ * γ) =
          X * conwayPolynomial (α * γ) :=
  Braid.existsUnique_conwaySkein.choose_spec.1

/-- The Conway polynomial from the Alexander polynomial: a polynomial `C` with
`C(T - T⁻¹) = Δ(T²)`, or with `C(T - T⁻¹) = -T Δ(T²)` when the number of strands minus one and
the exponent sum have different parities, is the Conway polynomial of the closure of a braid
with Alexander polynomial `Δ`. -/
theorem conwayPolynomial_eq_of_aeval [NeZero m] {β : Braid.BraidGroup m} {C : Polynomial ℤ}
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C := by
  obtain ⟨hM, h1, hS⟩ := conwayPolynomial_spec
  exact eq_of_skein_of_markovEquiv_of_aeval (F := fun _ _ β => conwayPolynomial β) hM h1 hS h

/-- A polynomial `C` with `C(T - T⁻¹) = Δ(T²)` is the Conway polynomial of the closure of a
braid with Alexander polynomial `Δ`, when the number of strands minus one has the parity of
the exponent sum. -/
theorem conwayPolynomial_eq_of_even [NeZero m] {β : Braid.BraidGroup m} {C : Polynomial ℤ}
    (he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)))
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C :=
  conwayPolynomial_eq_of_aeval (by rw [if_pos he, one_mul, h])

/-- A polynomial `C` with `C(T - T⁻¹) = -T Δ(T²)` is the Conway polynomial of the closure of a
braid with Alexander polynomial `Δ`, when the number of strands minus one and the exponent sum
have different parities. -/
theorem conwayPolynomial_eq_of_odd [NeZero m] {β : Braid.BraidGroup m} {C : Polynomial ℤ}
    (he : ¬ Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)))
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      -T 1 * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C :=
  conwayPolynomial_eq_of_aeval (by rw [if_neg he, h])

/-- The Conway polynomial `C` and the Alexander polynomial `Δ` of the closure of a braid
satisfy `C(T - T⁻¹) = Δ(T²)`, that is `Δ(x) = C(x^{1/2} - x^{-1/2})`, when the number of
strands minus one has the parity of the exponent sum. -/
theorem aeval_conwayPolynomial_of_even [NeZero m] (β : Braid.BraidGroup m)
    (he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))) :
    aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (conwayPolynomial β) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
  obtain ⟨C, hC⟩ := exists_aeval_eq_mapDomain_of_invert_eq (invert_alexander β he)
  rw [conwayPolynomial_eq_of_even he hC, hC]

/-! ### Every braid: the Alexander polynomial, and Conway's skein relation -/

/-- The Conway polynomial `C` and the Alexander polynomial `Δ` of the closure of a braid satisfy
`C(T - T⁻¹) = Δ(T²)` when the number of strands minus one has the parity of the exponent sum,
and `C(T - T⁻¹) = -T Δ(T²)` otherwise. -/
theorem aeval_conwayPolynomial [NeZero m] (β : Braid.BraidGroup m) :
    aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (conwayPolynomial β) =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
  obtain ⟨C, hC⟩ := exists_aeval_eq_ite_mul_mapDomain_alexander β
  rw [conwayPolynomial_eq_of_aeval hC, hC]

/-- **Conway's skein relation** for closed braids: the Conway polynomials of the closures of
`α σᵢ γ` (a positive crossing), `α σᵢ⁻¹ γ` (a negative crossing) and `α γ` (the crossing
smoothed) satisfy `C(α σᵢ γ) - C(α σᵢ⁻¹ γ) = z C(α γ)`. -/
theorem conwayPolynomial_mul_σ_mul_sub [NeZero m] (α γ : Braid.BraidGroup m)
    (i : Fin (m - 1)) :
    conwayPolynomial (α * σ i * γ) - conwayPolynomial (α * (σ i)⁻¹ * γ) =
      X * conwayPolynomial (α * γ) :=
  conwayPolynomial_spec.2.2 m α γ i

/-! ### Values -/

/-- The Conway polynomial of the unknot, the closure of the braid on one strand, is `1`. -/
theorem conwayPolynomial_one_strand : conwayPolynomial (1 : Braid.BraidGroup 1) = 1 := by
  have h : alexander (1 : Braid.BraidGroup 1) = 1 := by
    rw [alexander_eq, alex_one_strand, map_one]
    simp
  apply conwayPolynomial_eq_of_even
  · rw [map_one]; simp
  · rw [h, map_one, ← mapDomainRingHom_mulLeft_two_apply, map_one]

/-- The Conway polynomial of the trefoil, the closure of the braid `σ 0 ^ 3` on two strands,
is `1 + z²`. -/
theorem conwayPolynomial_two_σ_pow_three :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 3) = 1 + X ^ 2 := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; exact T_zero
  have h : alexander ((σ 0 : Braid.BraidGroup 2) ^ 3) = T 1 + T (-1) - 1 := by
    rw [alexander_eq, alex_two_σ_pow, Braid.BraidGroup.toAdd_exponentSum_σ_pow, tUnit_val,
      Units.val_one, mul_one]
    rw [show (((2 - 1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) / 2 = -1 from by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (T 1 - 1 : LaurentPolynomial ℤ) * h1
  apply conwayPolynomial_eq_of_even
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ_pow]; decide
  · have h3 : (T 1 * T 1 : LaurentPolynomial ℤ) = T 2 := by rw [← T_add]; rfl
    have h4 : (T (-1) * T (-1) : LaurentPolynomial ℤ) = T (-2) := by rw [← T_add]; rfl
    have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        (T 1 + T (-1) - 1 : LaurentPolynomial ℤ) = T 2 + T (-2) - 1 := by
      rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_add, map_one,
        mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply,
        mapDomain_two_mul_T, mapDomain_two_mul_T]
      rfl
    rw [h, hd]
    simp only [map_add, map_one, map_pow, Polynomial.aeval_X]
    linear_combination h3 + h4 - 2 * h1

/-- The Conway polynomial of the figure-eight knot, the closure of the braid
`σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three strands, is `1 - z²`. -/
theorem conwayPolynomial_three_figureEight :
    conwayPolynomial (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) = 1 - X ^ 2 := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 3
      (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3)) = 0 := by
    simp only [Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_σ,
      Braid.BraidGroup.toAdd_exponentSum_σ_inv]
    norm_num
  have h : alexander (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) =
      3 - T 1 - T (-1) := by
    rw [alexander_eq, alex_figureEight, tUnit_inv_val, he]
    rw [show (((3 - 1 : ℕ) : ℤ) - 0) / 2 = 1 from by norm_num]
    linear_combination (3 - T (-1) : LaurentPolynomial ℤ) * h1
  apply conwayPolynomial_eq_of_even
  · rw [he]; decide
  · have h3 : (T 1 * T 1 : LaurentPolynomial ℤ) = T 2 := by rw [← T_add]; rfl
    have h4 : (T (-1) * T (-1) : LaurentPolynomial ℤ) = T (-2) := by rw [← T_add]; rfl
    have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
        (3 - T 1 - T (-1) : LaurentPolynomial ℤ) = 3 - T 2 - T (-2) := by
      rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_sub, map_ofNat,
        mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply,
        mapDomain_two_mul_T, mapDomain_two_mul_T]
      rfl
    rw [h, hd]
    simp only [map_sub, map_one, map_pow, Polynomial.aeval_X]
    linear_combination (-1 : LaurentPolynomial ℤ) * h3 - h4 + 2 * h1

/-- The Conway polynomial of the positive Hopf link, the closure of the braid `σ 0 ^ 2` on two
strands, is `z`. -/
theorem conwayPolynomial_two_σ_pow_two : conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 2) = X := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; exact T_zero
  have h : alexander ((σ 0 : Braid.BraidGroup 2) ^ 2) = T (-1) - 1 := by
    rw [alexander_eq, alex_two_σ_pow, Braid.BraidGroup.toAdd_exponentSum_σ_pow, tUnit_val,
      Units.val_one, mul_one]
    rw [show (((2 - 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) / 2 = -1 from by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (-1 : LaurentPolynomial ℤ) * h1
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (T (-1) - 1 : LaurentPolynomial ℤ) = T (-2) - 1 := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_one,
      mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
    rfl
  have h5 : (T 1 * T (-2) : LaurentPolynomial ℤ) = T (-1) := by rw [← T_add]; rfl
  apply conwayPolynomial_eq_of_odd
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ_pow]; decide
  · rw [h, hd, Polynomial.aeval_X]
    linear_combination h5

/-- The Conway polynomial of the unlink of two components, the closure of the trivial braid on
two strands, is `0`. -/
theorem conwayPolynomial_two_one : conwayPolynomial (1 : Braid.BraidGroup 2) = 0 := by
  have h : alexander (1 : Braid.BraidGroup 2) = 0 := by
    have h1 := alex_two_σ_pow (tUnit : (LaurentPolynomial ℤ)ˣ) 1 0
    rw [pow_zero] at h1
    rw [alexander_eq, h1]
    simp
  apply conwayPolynomial_eq_of_odd
  · rw [map_one]; decide
  · rw [h, map_zero, AddMonoidAlgebra.mapDomain_zero, mul_zero]

/-- The Conway polynomial of the unknot as the closure of the generator on two strands is
`1`. -/
theorem conwayPolynomial_two_σ : conwayPolynomial (σ 0 : Braid.BraidGroup 2) = 1 := by
  have h : alexander (σ 0 : Braid.BraidGroup 2) = 1 := by
    have h1 := alex_two_σ_pow (tUnit : (LaurentPolynomial ℤ)ˣ) 1 1
    rw [pow_one] at h1
    rw [alexander_eq, h1, Braid.BraidGroup.toAdd_exponentSum_σ]
    simp
  apply conwayPolynomial_eq_of_even
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ]; decide
  · rw [h, map_one, ← mapDomainRingHom_mulLeft_two_apply, map_one]

/-- For a braid on `m` strands whose permutation is one cycle through all strands, so that its
closure is a knot, `m - 1` has the parity of the exponent sum. -/
theorem even_sub_toAdd_exponentSum_of_isCycleOn (β : Braid.BraidGroup m)
    (h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ) :
    Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim β 1]
    simp
  obtain ⟨g, rfl⟩ := Braid.BraidGroup.mk_surjective m β
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin (m - 1) × Bool), FreeGroup.mk w = g := Quot.exists_rep g
  have hw : (Braid.strandPerm w).IsCycleOn Set.univ := by
    rw [Braid.strandPerm_eq_toPerm_inv]
    exact h.inv
  have h2 := ColoredJones.even_of_isCycleOn hm w hw
  rw [toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]
  exact h2

/-- The Conway polynomial of the closure of a braid whose permutation is one cycle through all
strands, a knot, has constant term `1`. -/
theorem conwayPolynomial_coeff_zero_of_isCycleOn [NeZero m] (β : Braid.BraidGroup m)
    (h : (Braid.BraidGroup.toPerm m β).IsCycleOn Set.univ) :
    (conwayPolynomial β).coeff 0 = 1 := by
  have hC := congrArg (eval₂ (RingHom.id ℤ) 1)
    (aeval_conwayPolynomial_of_even β (even_sub_toAdd_exponentSum_of_isCycleOn β h))
  have hR : ∀ p : LaurentPolynomial ℤ,
      eval₂ (RingHom.id ℤ) 1 (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
        eval₂ (RingHom.id ℤ) 1 p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
    | C_mul_T n a => rw [mapDomain_two_mul_C_mul_T]; simp
  rw [hR, eval₂_one_alexander_of_isCycleOn β h] at hC
  rw [← hC, Polynomial.aeval_def, Polynomial.hom_eval₂, map_sub, eval₂_T, eval₂_T]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval₂_at_zero]

end Burau
