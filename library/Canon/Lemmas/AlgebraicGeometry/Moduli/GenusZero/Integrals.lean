/-
Intersection numbers and Hodge integrals in genus zero.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral
import Canon.Lemmas.AlgebraicGeometry.Moduli.GenusZero.StringEquation
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HodgeNumber
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Hodge integrals in genus zero

In genus zero the intersection numbers are multinomial coefficients and every positive Chern
character of the Hodge bundle integrates to zero.  Hence the Hodge integral of a polynomial in the
`λ_j` is its value at `λ_0 = 1`, `λ_j = 0` times the intersection number, and the generating
polynomial of the integrals with `n` points is `(x_1 + ⋯ + x_n)^(n-3)`.

## Main results

* `GromovWitten.psiNumber_genusZero`: `⟨τ_{d_1} ⋯ τ_{d_n}⟩_0 = (n - 3)! / ∏ d_i!`.
* `GromovWitten.hodgeCharNumber_genusZero`: Chern characters integrate to zero.
* `GromovWitten.hodgeNumber_genusZero`: the Hodge integral of a polynomial.
* `GromovWitten.sum_psiNumber_genusZero_mul_prod_pow`: the generating polynomial.
-/

open Finset

namespace GromovWitten

open GenusZero

/-- The sum over `a ≤ K` with `b = K - a` is the sum over the pairs with sum `K`. -/
theorem sum_range_eq_sum_antidiagonal (f : ℕ → ℕ → ℚ) (K : ℕ) :
    ∑ a ∈ range (K + 1), f a (K - a) = ∑ p ∈ antidiagonal K, f p.1 p.2 :=
  (Finset.Nat.sum_antidiagonal_eq_sum_range_succ f K).symm

/-- The multinomial numbers satisfy the recursion of the intersection numbers. -/
theorem psiStep_multinomial (d : Multiset ℕ) (h3 : 3 < d.card) (hdim : d.sum + 3 = d.card) :
    psiStep (fun _ e => multinomial e) 0 d = multinomial d := by
  have hm : d.sup ∈ d := sup_mem (by omega)
  obtain ⟨S, hS⟩ : ∃ S, d.erase d.sup = S := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, d.sup = k := ⟨_, rfl⟩
  have hd : d = k ::ₘ S := by rw [← hS, ← hk, Multiset.cons_erase hm]
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : d.sum = 0 := Multiset.sum_eq_zero fun x hx =>
      Nat.le_zero.1 (hk ▸ Multiset.le_sup hx)
    omega
  unfold psiStep
  rw [hS, hk, div_eq_iff (by exact_mod_cast (Nat.doubleFactorial_pos _).ne')]
  conv_rhs => rw [hd, mul_comm]
  have hlin : (S.map fun j => if k + j = 0 then 0 else shiftWeight k j *
      multinomial ((k + j - 1) ::ₘ S.erase j)).sum =
      pickSum (fun j r => linearWeight k j * multinomial ((k + j - 1) ::ₘ r)) S := by
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => ?_)
    rw [if_neg (by omega)]
    rfl
  rw [hlin]
  rcases k with _ | _ | K
  · exact absurd rfl hk0
  · simp only [Nat.reduceAdd, Nat.sub_self, range_zero, sum_empty, mul_zero, add_zero]
    rw [show ((Nat.doubleFactorial (2 * 1 + 1) : ℕ) : ℚ) = 3 by decide, virasoro_one]
    exact pickSum_congr fun j r _ => by rw [Nat.add_sub_cancel_left]
  · rw [show K + 1 + 1 = K + 2 from rfl, show 2 * (K + 2) + 1 = 2 * K + 5 by omega,
      virasoro_multinomial, show K + 2 - 1 = K + 1 by omega]
    congr 1
    · exact pickSum_congr fun j r _ => by rw [show K + 2 + j - 1 = K + 1 + j by omega]
    · simp only [lt_irrefl, if_false, zero_add, range_one, sum_singleton,
        Nat.add_sub_cancel, one_div]
      rw [sum_range_eq_sum_antidiagonal (fun a b => ((Nat.doubleFactorial (2 * a + 1) : ℚ) *
          Nat.doubleFactorial (2 * b + 1)) *
        (S.antidiagonal.map fun p => multinomial (a ::ₘ p.1) * multinomial (b ::ₘ p.2)).sum) K]
      rfl

/-- A genus-zero recursion only sees fewer points, up to products with an unstable factor. -/
theorem psiStep_genusZero (d : Multiset ℕ) (h3 : 3 < d.card)
    (h : ∀ e : Multiset ℕ, e.card < d.card → psiNumber 0 e = multinomial e) :
    psiStep psiNumber 0 d = psiStep (fun _ e => multinomial e) 0 d := by
  have hn : (d.erase d.sup).card + 1 = d.card :=
    Multiset.card_erase_add_one (sup_mem (by omega))
  unfold psiStep
  congr 2
  · refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
    have := Multiset.card_erase_add_one hj
    rw [h _ (by rw [Multiset.card_cons]; omega)]
  · simp only [lt_irrefl, if_false, zero_add, range_one, sum_singleton, Nat.sub_self]
    refine congrArg _ (sum_congr rfl fun a _ => congrArg _ ?_)
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    have hp' := card_add_card_of_mem_antidiagonal hp
    by_cases hI : p.1.card = 0
    · rw [psiNumber_eq_zero 0 (a ::ₘ p.1) (by simp [hI]), multinomial_of_card_lt (by simp [hI]),
        zero_mul, zero_mul]
    by_cases hJ : p.2.card = 0
    · rw [psiNumber_eq_zero 0 ((d.sup - 2 - a) ::ₘ p.2) (by simp [hJ]),
        multinomial_of_card_lt (d := _ ::ₘ p.2) (by simp [hJ]), mul_zero, mul_zero]
    rw [h _ (by rw [Multiset.card_cons]; omega), h _ (by rw [Multiset.card_cons]; omega)]

/-- **The intersection numbers of genus zero are multinomial coefficients**: they are
`(n - 3)! / ∏ d_i!` when `∑ d_i + 3 = n`. -/
theorem psiNumber_genusZero (d : Multiset ℕ) : psiNumber 0 d = multinomial d := by
  induction hn : d.card using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    subst hn
    by_cases hdim : d.sum + 3 = d.card
    swap
    · rw [psiNumber_eq_zero 0 d fun h => hdim (by simpa using h.2), multinomial_eq_zero hdim]
    rcases Nat.lt_or_ge 3 d.card with h3 | h3
    · rw [psiNumber_eq 0 d (by omega) (by simpa using hdim) (by omega) (by omega),
        psiStep_genusZero d h3 fun e he => ih _ he e rfl, psiStep_multinomial d h3 hdim]
    · rw [psiNumber_zero_three d (by omega) (by omega), multinomial, if_pos hdim]
      obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 (show d.card = 3 by omega)
      simp at hdim
      obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 0 ∧ z = 0 := by omega
      simp

/-- **The Chern characters of the Hodge bundle integrate to zero in genus zero.** -/
theorem hodgeCharNumber_genusZero (c d : Multiset ℕ) (hc : c ≠ 0) :
    hodgeCharNumber 0 c d = 0 := by
  induction hk : c.card using Nat.strong_induction_on generalizing c d with
  | _ n ih =>
    subst hk
    have hc' : c.card ≠ 0 := fun h => hc (Multiset.card_eq_zero.1 h)
    by_cases hs : 2 < 2 * 0 + d.card
    swap
    · exact hodgeCharNumber_eq_zero_of_unstable 0 c d hs
    rw [hodgeCharNumber_eq 0 c d hc' hs]
    have hlt : (c.erase c.sup).card < c.card := by
      rw [Multiset.card_erase_of_mem (sup_mem (Nat.pos_of_ne_zero hc'))]
      exact Nat.pred_lt hc'
    unfold hodgeCharStep
    refine mul_eq_zero_of_right _ ?_
    simp only [lt_irrefl, if_false, zero_add, range_one, sum_singleton, Nat.sub_self, one_div]
    by_cases he : c.erase c.sup = 0
    · simp only [he, Multiset.antidiagonal_zero, Multiset.map_singleton, Multiset.sum_singleton,
        hodgeCharNumber_zero, psiNumber_genusZero]
      rw [sum_range_eq_sum_antidiagonal (fun a b => (-1) ^ a *
        (d.antidiagonal.map fun p => multinomial (a ::ₘ p.1) * multinomial (b ::ₘ p.2)).sum)
        (2 * c.sup)]
      exact mumford_multinomial c.sup d
    · have z : ∀ e, hodgeCharNumber 0 (c.erase c.sup) e = 0 := fun e => ih _ hlt _ e he rfl
      simp only [z, Multiset.map_const', Multiset.sum_replicate, smul_zero, sub_zero, zero_add]
      refine mul_eq_zero_of_right _ (sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hy
      have hu' := card_add_card_of_mem_antidiagonal hu
      by_cases h1 : u.1 = 0
      · have h2 : u.2 ≠ 0 := by
          intro h2
          exact he (by rw [← Multiset.mem_antidiagonal.1 hu, h1, h2, add_zero])
        rw [ih u.2.card (by omega) u.2 _ h2 rfl, mul_zero]
      · rw [ih u.1.card (by omega) u.1 _ h1 rfl, zero_mul]

/-- The constant term of `λ_j` in the Chern characters is one for `j = 0` and zero otherwise. -/
theorem constantCoeff_chernClassPolynomial (j : ℕ) :
    MvPolynomial.constantCoeff (chernClassPolynomial j) = if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · simp [chernClassPolynomial]
  · rw [chernClassPolynomial]
    simp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The Hodge integral in genus zero**: only `λ_0 = 1` survives. -/
theorem hodgeNumber_genusZero (d : Multiset ℕ) (P : MvPolynomial ℕ R) :
    hodgeNumber 0 d P =
      MvPolynomial.eval (fun j => if j = 0 then 1 else 0) P * algebraMap ℚ R (multinomial d) := by
  unfold hodgeNumber
  set Q := MvPolynomial.eval₂ MvPolynomial.C
    (fun j => MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)) P with hQ
  have hQ0 : Q.coeff 0 = MvPolynomial.eval (fun j => if j = 0 then 1 else 0) P := by
    rw [← MvPolynomial.constantCoeff_eq, hQ, MvPolynomial.eval₂_comp_left,
      MvPolynomial.eval₂_eq_eval_map]
    have e : (MvPolynomial.constantCoeff ∘ fun j =>
        MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)) =
        fun j => if j = 0 then (1 : R) else 0 := by
      funext j
      simp only [Function.comp_apply, MvPolynomial.constantCoeff_map,
        constantCoeff_chernClassPolynomial]
      split_ifs <;> simp
    rw [e, show MvPolynomial.constantCoeff.comp MvPolynomial.C = RingHom.id R from
      RingHom.ext fun x => MvPolynomial.constantCoeff_C _ x, MvPolynomial.map_id]
  rw [Finset.sum_eq_single 0]
  · rw [hQ0, Finsupp.toMultiset_zero, hodgeCharNumber_zero, psiNumber_genusZero]
  · intro s _ hs
    rw [hodgeCharNumber_genusZero _ _ ?_, map_zero, mul_zero]
    exact fun h => hs (by rw [← Finsupp.toMultiset_toFinsupp s, h, map_zero])
  · intro h
    rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]

omit [Algebra ℚ R] in
/-- The class `Λ^∨(w)` is `1` in genus zero. -/
theorem eval_dualHodgePolynomial_zero (w : R) :
    MvPolynomial.eval (fun j => if j = 0 then 1 else 0) (dualHodgePolynomial 0 w) = 1 := by
  simp [dualHodgePolynomial]

/-- A product of classes `Λ^∨` in genus zero integrates as `1`. -/
theorem hodgeNumber_genusZero_prod_dual {ι : Type*} (s : Finset ι) (w : ι → R)
    (d : Multiset ℕ) :
    hodgeNumber 0 d (∏ i ∈ s, dualHodgePolynomial 0 (w i)) =
      algebraMap ℚ R (multinomial d) := by
  rw [hodgeNumber_genusZero, map_prod,
    Finset.prod_eq_one fun i _ => eval_dualHodgePolynomial_zero (w i), one_mul]

/-- **The generating polynomial of genus zero**: `∑ ⟨∏ τ_{d_i}⟩_0 ∏ x_i^{d_i}` over the exponents
with `∑ d_i = n - 3` is `(∑ x_i)^(n-3)`. -/
theorem sum_psiNumber_genusZero_mul_prod_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : 3 ≤ Fintype.card ι) (x : ι → R) :
    ∑ d ∈ Finset.univ.piAntidiag (Fintype.card ι - 3),
        algebraMap ℚ R (psiNumber 0 (Finset.univ.val.map d)) * ∏ i, x i ^ d i =
      (∑ i, x i) ^ (Fintype.card ι - 3) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun d hd => ?_
  rw [Finset.mem_piAntidiag] at hd
  have hsum : (Finset.univ.val.map d).sum + 3 = (Finset.univ.val.map d).card := by
    have h1 : (Finset.univ.val.map d).sum = Fintype.card ι - 3 := hd.1
    rw [h1, Multiset.card_map, Finset.card_val, Finset.card_univ]
    omega
  congr 1
  rw [psiNumber_genusZero, multinomial, if_pos hsum, ← map_natCast (algebraMap ℚ R)]
  congr 1
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Multiset.map_map,
    div_eq_iff (Multiset.prod_ne_zero fun hz => by simp [Nat.factorial_ne_zero] at hz)]
  have := Nat.multinomial_spec (Finset.univ : Finset ι) d
  rw [show ∑ i, d i = Fintype.card ι - 3 from hd.1] at this
  rw [mul_comm, ← this, Nat.cast_mul, Nat.cast_prod]
  rfl

end GromovWitten
