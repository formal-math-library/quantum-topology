import Canon.KLR.NilIdempotent
import Canon.KLR.Flip
import Canon.Lemmas.KLR.NilIdempotent
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.NilHeckePoints

/-!
# Tests for the idempotent `e_{i,m}`

Tests for `KLRAlgebra.nilIdem`: it is an idempotent of degree `0`; its values for `m ≤ 3`, with
both reduced words of the longest permutation of three strands; the product of crossings
`τ_{w_0}` is killed by every crossing, and so is `e_{i,m}`; the flips of `e_{i,2}` and of
`e_{i,3}`; over `ℚ` the element `e_{i,2}` is neither `0` nor `1`, and neither `τ_{w_0}` nor
`e_{i,m}` vanishes for any `m`.
-/

namespace KLRAlgebra.NilIdempotentSanity

universe u v

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- `e_{i,m}` is an idempotent. -/
theorem nilIdem_idempotent (i : I) (m : ℕ) : nilIdem Q i m * nilIdem Q i m = nilIdem Q i m :=
  nilIdem_mul_self Q i m

/-- `e_{i,m}` has degree `0`. -/
theorem nilIdem_degree (c : I → I → ℤ) (i : I) (m : ℕ) :
    nilIdem Q i m ∈ grading c Q (m • ({i} : Multiset I)) 0 :=
  nilIdem_mem_grading Q c i m

/-- `e_{i,0} = 1` and `e_{i,1} = 1`. -/
theorem nilIdem_small (i : I) : nilIdem Q i 0 = 1 ∧ nilIdem Q i 1 = 1 :=
  ⟨nilIdem_zero Q i, nilIdem_one Q i⟩

/-- `e_{i,2} = x_1 τ_1`. -/
theorem nilIdem_two (i : I) (a : Fin (Multiset.card (2 • ({i} : Multiset I)) - 1)) :
    nilIdem Q i 2 = dotSum Q (lo a) * crossSum Q a := by
  have ha : a.1 = 0 := by
    have h1 := a.2
    have h2 := card_nsmul_singleton i 2
    omega
  have h1 : dotAt Q (2 • ({i} : Multiset I)) 0 = dotSum Q (lo a) := by
    rw [← dotAt_val]
    simp only [lo_val, ha]
  have h2 : crossAt Q (2 • ({i} : Multiset I)) 0 = crossSum Q a := by
    rw [← crossAt_val, ha]
  rw [nilIdem_eq]
  simp only [nilStair_succ, nilStair_zero, nilDots_succ, nilDots_zero, nilLong_succ,
    nilLong_zero, nilCyc_succ, nilCyc_zero, one_mul, mul_one, h1, h2]

/-- `e_{i,3} = x_1² x_2 τ_1 τ_2 τ_1 = x_1² x_2 τ_2 τ_1 τ_2`: the two reduced words of the longest
permutation of three strands give the same element. -/
theorem nilIdem_three (i : I) (a b : Fin (Multiset.card (3 • ({i} : Multiset I)) - 1))
    (ha : a.1 = 0) (hb : b.1 = 1) :
    nilIdem Q i 3 =
        dotSum Q (lo a) ^ 2 * dotSum Q (lo b) * (crossSum Q a * crossSum Q b * crossSum Q a) ∧
      nilIdem Q i 3 =
        dotSum Q (lo a) ^ 2 * dotSum Q (lo b) * (crossSum Q b * crossSum Q a * crossSum Q b) := by
  have h0 : dotAt Q (3 • ({i} : Multiset I)) 0 = dotSum Q (lo a) := by
    rw [← dotAt_val]
    simp only [lo_val, ha]
  have h1 : dotAt Q (3 • ({i} : Multiset I)) 1 = dotSum Q (lo b) := by
    rw [← dotAt_val]
    simp only [lo_val, hb]
  have h2 : crossAt Q (3 • ({i} : Multiset I)) 0 = crossSum Q a := by
    rw [← crossAt_val, ha]
  have h3 : crossAt Q (3 • ({i} : Multiset I)) 1 = crossSum Q b := by
    rw [← crossAt_val, hb]
  have h4 : nilIdem Q i 3 =
      dotSum Q (lo a) ^ 2 * dotSum Q (lo b) * (crossSum Q a * crossSum Q b * crossSum Q a) := by
    rw [nilIdem_eq]
    simp only [nilStair_succ, nilStair_zero, nilDots_succ, nilDots_zero, nilLong_succ,
      nilLong_zero, nilCyc_succ, nilCyc_zero, one_mul, mul_one, h0, h1, h2, h3]
    rw [mul_assoc (dotSum Q (lo a)), dotSum_comm Q (lo b) (lo a)]
    simp only [pow_two, mul_assoc]
  refine ⟨h4, ?_⟩
  rw [h4, crossSum_braid_of_forall_eq Q (forall_eq_nsmul_singleton i 3) (by omega)]

/-- The product of crossings `τ_{w_0}` is killed by every crossing on its right, as it is for
the longest permutation. -/
theorem longCross_mul_cross (i : I) (m : ℕ)
    (a : Fin (Multiset.card (m • ({i} : Multiset I)) - 1)) :
    longCross Q (m • ({i} : Multiset I)) * crossSum Q a = 0 :=
  longCross_mul_crossSum Q (forall_eq_nsmul_singleton i m) a

/-- The flip `ψ(e_{i,2})` of `e_{i,2}` is `τ_1 x_1`. -/
theorem psi_nilIdem_two (i : I) (a : Fin (Multiset.card (2 • ({i} : Multiset I)) - 1)) :
    psi Q _ (nilIdem Q i 2) = crossSum Q a * dotSum Q (lo a) := by
  rw [nilIdem_two Q i a, psi_mul, psi_dotSum, psi_crossSum]

/-- The flip `ψ(e_{i,3})` of `e_{i,3}` is `τ_1 τ_2 τ_1 x_2 x_1²`: the flip reverses the order
of the factors of `x_1² x_2 τ_1 τ_2 τ_1`. -/
theorem psi_nilIdem_three (i : I) (a b : Fin (Multiset.card (3 • ({i} : Multiset I)) - 1))
    (ha : a.1 = 0) (hb : b.1 = 1) :
    psi Q _ (nilIdem Q i 3) =
      crossSum Q a * crossSum Q b * crossSum Q a * (dotSum Q (lo b) * dotSum Q (lo a) ^ 2) := by
  rw [(nilIdem_three Q i a b ha hb).1]
  simp only [pow_two, psi_mul, psi_dotSum, psi_crossSum, mul_assoc]

/-- `e_{i,m}` is killed by every crossing on its right: `e_m ∂_a = 0` in the nilHecke ring. -/
theorem nilIdem_mul_cross (i : I) (m : ℕ)
    (a : Fin (Multiset.card (m • ({i} : Multiset I)) - 1)) :
    nilIdem Q i m * crossSum Q a = 0 := by
  rw [nilIdem, mul_assoc, longCross_mul_cross, mul_zero]

end General

section Examples

/-- Over `ℚ`, the element `e_{i,2}` is an idempotent other than `0` and `1`. -/
theorem nilIdem_two_example :
    ∀ Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) ℚ,
      nilIdem Q 0 2 * nilIdem Q 0 2 = nilIdem Q 0 2 ∧ nilIdem Q 0 2 ≠ 0 ∧ nilIdem Q 0 2 ≠ 1 := by
  intro Q
  have aux : ∀ (ν : Multiset (Fin 1)) (_ : ν = {0, 0}) (a : Fin (Multiset.card ν - 1)),
      ∃ ρ : KLRAlgebra Q ν →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
        ρ (dotSum Q (lo a)) = nilX ∧ ρ (crossSum Q a) = nilT := by
    intro ν hν a
    subst hν
    obtain ⟨s⟩ := Seq.nonempty ({0, 0} : Multiset (Fin 1))
    have h1 : idem Q s = 1 := idem_eq_one_of_forall_eq Q (forall_eq_pair 0) s
    have ha : (lo a : Fin (Multiset.card ({0, 0} : Multiset (Fin 1)))).1 = 0 := by
      have h2 := a.2
      have h3 := card_pair (0 : Fin 1)
      simp only [lo_val]
      omega
    refine ⟨nilRep Q 0, ?_, ?_⟩
    · rw [← mul_one (dotSum Q (lo a)), ← h1, dotSum_mul_idem, nilRep_dot, if_pos ha]
    · rw [← mul_one (crossSum Q a), ← h1, crossSum_mul_idem, nilRep_cross]
  have a : Fin (Multiset.card (2 • ({0} : Multiset (Fin 1))) - 1) := ⟨0, by decide⟩
  obtain ⟨ρ, h1, h2⟩ := aux (2 • {0}) rfl a
  have key : ρ (nilIdem Q 0 2) = nilX * nilT := by
    rw [nilIdem_two Q 0 a, map_mul, h1, h2]
  refine ⟨nilIdem_mul_self Q 0 2, fun h => ?_, fun h => ?_⟩
  · have h3 := congrArg ρ h
    rw [key, map_zero] at h3
    have h4 := congrFun (congrFun h3 1) 1
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] at h4
  · have h3 := congrArg ρ h
    rw [key, map_one] at h3
    have h4 := congrFun (congrFun h3 0) 0
    simp [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] at h4

/-- Over `ℚ`, the product of crossings `τ_{w_0}` of `m` strands of one colour is not zero for
any `m`: the word `(s_1) (s_2 s_1) ⋯ (s_{m-1} ⋯ s_1)` is reduced, whereas a product of crossings
along a word that is not reduced vanishes. It takes the staircase monomial
`x_1^{m-1} x_2^{m-2} ⋯ x_{m-1}` to `1` in the polynomial representation. -/
theorem longCross_ne_zero_rat {I : Type u} (Q : I → I → MvPolynomial (Fin 2) ℚ) (i : I) (m : ℕ) :
    longCross Q (m • ({i} : Multiset I)) ≠ 0 :=
  longCross_ne_zero Q (forall_eq_nsmul_singleton i m)

/-- Over `ℚ`, the idempotent `e_{i,m}` is not zero for any `m`. -/
theorem nilIdem_ne_zero_rat {I : Type u} (Q : I → I → MvPolynomial (Fin 2) ℚ) (i : I) (m : ℕ) :
    nilIdem Q i m ≠ 0 :=
  nilIdem_ne_zero Q i m

end Examples

end KLRAlgebra.NilIdempotentSanity
