/-
Hodge integrals that are known to be the numbers of the recursions.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Character
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Degree
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HasNumbers
import Canon.Lemmas.GromovWitten.ELSV.Geometry
import Canon.Lemmas.GromovWitten.Numbers.GenusLeOne

/-!
# Hodge integrals as the numbers of the recursions

By the formula of Ekedahl, Lando, Shapiro and Vainshtein the integrals of the classes `ψ_i`, alone
or with one class `λ_j`, are the numbers that the recursions of Witten, Kontsevich and Mumford
compute.  In genus zero and one this holds for all polynomials in the `λ_j`, and in higher genus
where the classes of the spaces of stable curves are free in large genus.

## Main results

* `GromovWitten.psiIntegral_eq_psiNumber`: the classes `ψ_i` alone.
* `GromovWitten.hodgeIntegral_X_eq_hodgeNumber`: one class `λ_j`.
* `GromovWitten.hasHodgeNumbers_one`: genus zero and one.
* `GromovWitten.hasHodgeNumbers_of_hasFreeClasses`: all genera.
* `GromovWitten.HasHodgeNumbers.hodgeCharIntegral_eq`: Chern characters.
-/

open Finset FurtherTheory FurtherTheory.DeligneMumford MvPolynomial
  StableMappingClass.Moduli StableMappingClass.Recon StableNodalCurve

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The Chern classes of the Hodge bundle, over the spaces of the intersection data. -/
abbrev hodgeFamily (g n j : ℕ) : evenRing (data.space g n) :=
  hodgeClass g n j

/-- The Hodge integral by the intersection data of the spaces of stable curves. -/
theorem hodgeIntegral_eq_integral_data (P : MvPolynomial ℕ ℂ) (k : Fin n → ℕ) :
    hodgeIntegral g (univ.val.map k) P = data.integral g n
      ((∏ i, evenPsi data i ^ k i) * aeval (hodgeFamily g n) P : evenRing (data.space g n)) := by
  rw [hodgeIntegral_eq_integral, mul_comm (∏ i, _), Subalgebra.coe_mul, coe_prod_evenPsi_pow,
    psiProduct_data]
  rfl

/-- Where there are no stable curves the numbers are zero. -/
theorem hodgeNumber_of_le_two {R : Type*} [CommRing R] [Algebra ℚ R] {d : Multiset ℕ}
    (h : 2 * g + d.card ≤ 2) (P : MvPolynomial ℕ R) : hodgeNumber g d P = 0 :=
  sum_eq_zero fun s _ => by
    rw [hodgeCharNumber_eq_zero_of_unstable g _ d (not_lt.2 h), map_zero, mul_zero]

/-- Where there are no stable curves the integrals are zero. -/
theorem hodgeIntegral_of_le_two {R : Type*} [CommRing R] [Algebra ℚ R] {d : Multiset ℕ}
    (h : 2 * g + d.card ≤ 2) (P : MvPolynomial ℕ R) : hodgeIntegral g d P = 0 :=
  sum_eq_zero fun s _ => by rw [monomialIntegral_of_le_two g _ d h, map_zero, mul_zero]

/-- Integrals and numbers can be compared over the spaces of stable curves. -/
theorem hodgeIntegral_eq_hodgeNumber_of_integral {d : Multiset ℕ} {P : MvPolynomial ℕ ℚ}
    (h : 2 < 2 * g + d.card → ∀ k : Fin d.card → ℕ, data.integral g d.card
      ((∏ i, evenPsi data i ^ k i) * aeval (hodgeFamily g d.card)
        (MvPolynomial.map (algebraMap ℚ ℂ) P) : evenRing (data.space g d.card)) =
      hodgeNumber g (univ.val.map k) (MvPolynomial.map (algebraMap ℚ ℂ) P)) :
    hodgeIntegral g d P = hodgeNumber g d P := by
  obtain hs | hs := le_or_gt (2 * g + d.card) 2
  · rw [hodgeIntegral_of_le_two hs, hodgeNumber_of_le_two hs]
  · obtain ⟨k, hk⟩ := exists_univ_val_map_eq d
    have e := h hs k
    rw [← hodgeIntegral_eq_integral_data, hk, ← map_hodgeIntegral, ← map_hodgeNumber] at e
    exact (algebraMap ℚ ℂ).injective e

section Numbers

variable {R : Type*} [CommRing R] [Algebra ℚ R] (g : ℕ) (d : Multiset ℕ)

/-- **The integral with one class** `λ_j` is the number of the recursions. -/
theorem hodgeIntegral_X_eq_hodgeNumber (j : ℕ) :
    hodgeIntegral g d (X j : MvPolynomial ℕ R) = hodgeNumber g d (X j) := by
  have h : hodgeIntegral g d (X j : MvPolynomial ℕ ℚ) = hodgeNumber g d (X j) :=
    hodgeIntegral_eq_hodgeNumber_of_integral fun h k => by
      rw [map_X, aeval_X]
      exact lambdaIntegral_eq isDeligneMumford_data isHodgeFamily_hodgeClass
        satisfiesElsv_hodgeClass h j k
  rw [← map_X (algebraMap ℚ R), ← map_hodgeIntegral, h, map_hodgeNumber]

/-- **The intersection numbers** are the numbers of Witten and Kontsevich. -/
theorem psiIntegral_eq_psiNumber : psiIntegral g d = psiNumber g d := by
  have h := hodgeIntegral_X_eq_hodgeNumber (R := ℂ) g d 0
  rw [hodgeNumber_X_zero, ← mul_one (X 0), hodgeIntegral_X_zero_mul, hodgeIntegral_one,
    eq_ratCast] at h
  exact_mod_cast h

end Numbers

/-- **Genus zero and one.** -/
theorem hasHodgeNumbers_one : HasHodgeNumbers 1 := fun _ hg _ _ =>
  hodgeIntegral_eq_hodgeNumber_of_integral fun h k => integral_aeval_eq_of_genus_le_one
    isDeligneMumford_data isHodgeFamily_hodgeClass satisfiesElsv_hodgeClass hg h _ k

/-- **All genera**, where the classes are free in large genus. -/
theorem hasHodgeNumbers_of_hasFreeClasses (hfree : HasFreeClasses data) (g : ℕ) :
    HasHodgeNumbers g := fun _ _ _ _ =>
  hodgeIntegral_eq_hodgeNumber_of_integral fun h k => integral_aeval_eq_of_elsv
    isDeligneMumford_data isHodgeFamily_hodgeClass hfree satisfiesElsv_hodgeClass h _ k

/-- The polynomials for the Chern characters undo those for the Chern classes. -/
theorem aeval_chernClassPolynomial_chernCharacterPolynomial (j : ℕ) :
    aeval chernClassPolynomial (chernCharacterPolynomial j) = X j := by
  have hE := isExponentialSequence_chernClassPolynomial (A := ℚ)
  simp only [Algebra.algebraMap_self, MvPolynomial.map_id] at hE
  rw [aeval_chernCharacterPolynomial (p := fun m =>
    if Even m then C ((m + 1).factorial : ℚ) * X (m / 2) else 0) hE.zero fun m => ?_]
  · rw [if_pos (even_two_mul j), Nat.mul_div_cancel_left j two_pos, ← mul_assoc, algebraMap_eq,
      ← map_mul, one_div, inv_mul_cancel₀ (by positivity), map_one, one_mul]
  · have h := hE.recursion (m + 1)
    rw [Nat.cast_add_one] at h
    rw [h, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_of_injOn (2 * ·) (fun _ _ _ _ h => by simpa using h) (fun i hi => ?_)
      (fun i hi h => ?_) fun i hi => ?_
    · have := mem_range.1 hi
      exact mem_coe.2 (mem_range.2 (by simp only; omega))
    · rw [if_neg, zero_mul]
      rintro ⟨k, rfl⟩
      exact h ⟨k, mem_coe.2 (mem_range.2 (by have := mem_range.1 hi; omega)), by simp only; ring⟩
    · simp only
      rw [if_pos (even_two_mul i), Nat.mul_div_cancel_left i two_pos, mul_assoc,
        Nat.add_sub_cancel]

/-- **The integrals of Chern characters** are the numbers of Mumford's recursion. -/
theorem HasHodgeNumbers.hodgeCharIntegral_eq {h : ℕ} (H : HasHodgeNumbers g) (hg : h ≤ g)
    (c d : Multiset ℕ) : hodgeCharIntegral h c d = hodgeCharNumber h c d := by
  have hX : ∀ f : Multiset ℕ → ℚ, evalMonomials f (c.map X).prod = f c := by
    induction c using Multiset.induction_on with
    | empty => simpa using evalMonomials_one
    | cons j c ih =>
      intro f
      rw [Multiset.map_cons, Multiset.prod_cons, evalMonomials_X_mul, ih]
  rw [hodgeCharIntegral, H h hg, hodgeNumber_eq_evalMonomials]
  simp only [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply]
  rw [← algebraMap_eq, ← aeval_def, map_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, aeval_chernClassPolynomial_chernCharacterPolynomial, hX]

end GromovWitten
