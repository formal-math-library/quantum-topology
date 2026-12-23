/-
Vanishing of the Chern classes of the Hodge bundle above the genus, in all Hodge integrals.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.AnyInsertion
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.ChernClass
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.TaylorPart

/-!
# Classes above the genus in products

If `∫ λ_i ∏ ψ^{d}` vanishes in every genus `g < i`, then so does `∫ λ_i P ∏ ψ^{d}` for every
polynomial `P` in the classes: the genera of the two sides of a boundary divisor add up to at most
`g`, and the total Chern class is multiplicative there, so Mumford's formula carries the vanishing
through every insertion.

## Main results

* `GromovWitten.taylorPart_hodgeCharNumber_add_eq_zero`: products with Chern characters.
* `GromovWitten.hodgeNumber_X_mul_eq_zero_of_single`: products with polynomials in the classes.
* `GromovWitten.hodgeNumber_sum_neg_one_pow_mul`: Mumford's relation in Hodge integrals.
-/

noncomputable section

open Finset MvPolynomial SplitProduct
open scoped Nat

namespace GromovWitten

/-- A sum over the ways to split a sum of multisets. -/
theorem sum_map_antidiagonal_add {α M : Type*} [AddCommMonoid M] (s t : Multiset α)
    (f : Multiset α × Multiset α → M) :
    ((s + t).antidiagonal.map f).sum =
      (s.antidiagonal.map fun l =>
        (t.antidiagonal.map fun u => f (l.1 + u.1, l.2 + u.2)).sum).sum := by
  simp [Multiset.antidiagonal_add, Multiset.map_bind, Multiset.map_map, Multiset.sum_bind]

/-- Taylor parts commute with `algebraMap`. -/
theorem algebraMap_taylorPart {A : Type*} [CommRing A] [Algebra ℚ A] (w : ℕ → ℚ) (M : ℕ)
    (f : Multiset ℕ → ℚ) :
    taylorPart (fun p => algebraMap ℚ A (w p)) M (fun c => algebraMap ℚ A (f c)) =
      algebraMap ℚ A (taylorPart w M f) := by
  induction M using Nat.strong_induction_on generalizing f with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · rw [taylorPart_zero, taylorPart_zero]
    refine eq_of_natCast_mul_eq hM ?_
    rw [natCast_mul_taylorPart, ← map_natCast (algebraMap ℚ A) M, ← map_mul,
      natCast_mul_taylorPart, map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, ih _ (by omega)]

/-- **Inserting Chern characters keeps the vanishing above the genus.** -/
theorem taylorPart_hodgeCharNumber_add_eq_zero {w : ℕ → ℚ}
    (h : ∀ g i d, g < i → taylorPart w i (fun c => hodgeCharNumber g c d) = 0)
    (L : Multiset ℕ) {g i : ℕ} (hi : g < i) (d : Multiset ℕ) :
    taylorPart w i (fun c => hodgeCharNumber g (L + c) d) = 0 := by
  induction hk : L.card using Nat.strong_induction_on generalizing L g i d with
  | _ k ih =>
    subst hk
    rcases Multiset.empty_or_exists_mem L with rfl | ⟨p, hp⟩
    · simpa using h g i d hi
    obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem hp
    have hL : L'.card < (p ::ₘ L').card := by simp
    have hsub : ∀ {g' i' : ℕ} (d' : Multiset ℕ) (T : Multiset ℕ), T ≤ L' → g' < i' →
        taylorPart w i' (fun c => hodgeCharNumber g' (T + c) d') = 0 := fun d' T hT hlt =>
      ih T.card ((Multiset.card_le_card hT).trans_lt hL) T hlt d' rfl
    have e : (fun c => hodgeCharNumber g (p ::ₘ L' + c) d) =
        fun c => insertionStep hodgeCharNumber g p (L' + c) d := funext fun c => by
      rw [Multiset.cons_add, hodgeCharNumber_cons_eq]
    rw [e]
    simp only [insertionStep, sub_eq_add_neg, taylorPart_const_mul, taylorPart_add,
      taylorPart_sum, neg_eq_neg_one_mul (Multiset.sum _), taylorPart_multiset_sum]
    rw [hsub _ L' le_rfl hi, Multiset.sum_eq_zero fun x hx => ?_, sum_eq_zero fun a _ => ?_]
    · simp
    swap
    · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hx
      exact hsub _ L' le_rfl hi
    refine mul_eq_zero_of_right _ ?_
    rw [sum_eq_zero fun g' hg' => ?_, add_zero]
    · rcases Nat.eq_zero_or_pos g with rfl | hg
      · simp [taylorPart_zero_fun]
      · simp only [hg, if_true]
        exact hsub _ L' le_rfl (by omega)
    have e2 : (fun c => ((L' + c).antidiagonal.map fun u => (d.antidiagonal.map fun q =>
        hodgeCharNumber g' u.1 (a ::ₘ q.1) *
          hodgeCharNumber (g - g') u.2 ((2 * p - a) ::ₘ q.2)).sum).sum) =
        fun c => (L'.antidiagonal.map fun l => (d.antidiagonal.map fun q =>
          splitMul (fun e => hodgeCharNumber g' (l.1 + e) (a ::ₘ q.1))
            (fun e => hodgeCharNumber (g - g') (l.2 + e) ((2 * p - a) ::ₘ q.2)) c).sum).sum :=
      funext fun c => by
        rw [sum_map_antidiagonal_add]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun l _ => Multiset.sum_map_sum_map _ _)
    rw [e2, taylorPart_multiset_sum]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hx
    rw [taylorPart_multiset_sum]
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hy
    rw [taylorPart_splitMul]
    refine sum_eq_zero fun j _ => ?_
    have hl' := Multiset.mem_antidiagonal.1 hl
    have := Finset.mem_range.1 hg'
    rcases lt_or_ge g' j with hj | hj
    · rw [hsub _ l.1 (hl' ▸ Multiset.le_add_right _ _) hj, zero_mul]
    · rw [hsub _ l.2 (hl' ▸ Multiset.le_add_left _ _) (by omega : g - g' < i - j), mul_zero]

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
/-- A monomial inserts its exponent. -/
theorem evalMonomials_monomial_mul (f : Multiset ℕ → A) (s : ℕ →₀ ℕ) (x : A)
    (P : MvPolynomial ℕ A) :
    evalMonomials f (monomial s x * P) =
      x * evalMonomials (fun c => f (Finsupp.toMultiset s + c)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial t y =>
    rw [monomial_mul, evalMonomials_monomial, evalMonomials_monomial, map_add, mul_assoc]
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ, mul_add]

/-- **Classes above the genus vanish in products** if they vanish alone. -/
theorem hodgeNumber_X_mul_eq_zero_of_single
    (h : ∀ g i d, g < i → hodgeNumber g d (X i : MvPolynomial ℕ ℚ) = 0)
    {g i : ℕ} (hi : g < i) (d : Multiset ℕ) (P : MvPolynomial ℕ A) :
    hodgeNumber g d (X i * P) = 0 := by
  have h' : ∀ g i d, g < i → taylorPart (fun p => (((2 * p + 1)! : ℕ) : ℚ)) i
      (fun c => hodgeCharNumber g c d) = 0 := fun g i d hlt => by
    have e := hodgeNumber_X (A := ℚ) g d i
    rw [h g i d hlt] at e
    simpa using e.symm
  rw [hodgeNumber_eq_evalMonomials, eval₂_mul, eval₂_X]
  generalize eval₂ C (fun j => MvPolynomial.map (algebraMap ℚ A) (chernClassPolynomial j)) P = Q
  rw [mul_comm]
  induction Q using MvPolynomial.induction_on' with
  | monomial s x =>
    rw [evalMonomials_monomial_mul, isExponentialSequence_chernClassPolynomial.evalMonomials_eq,
      show (fun p => (((2 * p + 1)! : ℕ) : A)) =
        fun p => algebraMap ℚ A (((2 * p + 1)! : ℕ) : ℚ) from funext fun p => (map_natCast _ _).symm,
      algebraMap_taylorPart, taylorPart_hodgeCharNumber_add_eq_zero h' _ hi, map_zero, mul_zero]
  | add Q Q' hQ hQ' => rw [add_mul, map_add, hQ, hQ', add_zero]

/-- **Mumford's relation** `c(t) c(-t) = 1` in Hodge integrals. -/
theorem hodgeNumber_sum_neg_one_pow_mul (g : ℕ) (d : Multiset ℕ) {k : ℕ} (hk : k ≠ 0)
    (P : MvPolynomial ℕ A) :
    hodgeNumber g d ((∑ a ∈ range (k + 1), (-1) ^ a * (X a * X (k - a))) * P) = 0 := by
  have h := congrArg (MvPolynomial.map (algebraMap ℚ A)) (sum_neg_one_pow_mul_chernClassPolynomial hk)
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_zero] at h
  rw [hodgeNumber_eq_evalMonomials, ← coe_eval₂Hom, map_mul, map_sum]
  simp only [map_mul, map_pow, map_neg, map_one, eval₂Hom_X', h, zero_mul, map_zero]

end GromovWitten
