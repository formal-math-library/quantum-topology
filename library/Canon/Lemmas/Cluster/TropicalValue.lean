/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.LogCanonical
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The least exponent of a variable in a subtraction-free expression

A quotient of polynomials with natural coefficients has a least exponent of a variable, that of
the numerator minus that of the denominator. It is additive on products and the minimum on sums.
So it does not change along the mutations of a seed with principal coefficients: every cluster
variable has least exponent `0` in each coefficient.

## Main definitions

* `Cluster.HasTropicalValue`: an element is such a quotient with a given least exponent.

## Main statements

* `Cluster.HasTropicalValue.unique`;
* `Cluster.hasTropicalValue_of_labelledReachable`.
-/

noncomputable section

namespace Cluster

open MvPolynomial

variable {σ : Type*} [DecidableEq σ]

/-- The polynomials with natural coefficients in the field of rational functions. -/
def natFractionHom (σ : Type*) :
    MvPolynomial σ ℕ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) _).comp (MvPolynomial.map (Nat.castRingHom ℚ))

omit [DecidableEq σ] in
/-- The polynomials with natural coefficients embed. -/
theorem natFractionHom_injective (σ : Type*) : Function.Injective (natFractionHom σ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp
    (MvPolynomial.map_injective _ Nat.cast_injective)

/-- The polynomial in the variable `j`, the others put to one. -/
def axisHom (j : σ) : MvPolynomial σ ℕ →+* Polynomial ℕ :=
  eval₂Hom Polynomial.C fun i => if i = j then Polynomial.X else 1

/-- A polynomial with natural coefficients stays non-zero. -/
theorem axisHom_ne_zero (j : σ) {p : MvPolynomial σ ℕ} (hp : p ≠ 0) : axisHom j p ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ := MvPolynomial.exists_coeff_ne_zero hp
  have hev : (axisHom j p).eval 1 = eval (fun _ => 1) p := by
    have : (Polynomial.evalRingHom 1).comp (axisHom j) = eval₂Hom (RingHom.id ℕ) fun _ => 1 := by
      refine MvPolynomial.ringHom_ext (fun r => by simp [axisHom]) fun i => ?_
      by_cases hi : i = j <;> simp [axisHom, hi]
    exact RingHom.congr_fun this p
  rw [h, Polynomial.eval_zero, eval_eq] at hev
  have h0 := (Finset.sum_eq_zero_iff.1 hev.symm) s (MvPolynomial.mem_support_iff.2 hs)
  simp only [one_pow, Finset.prod_const_one, mul_one] at h0
  exact hs h0

/-- The least exponent of the variable `j`. -/
def axisOrder (j : σ) (p : MvPolynomial σ ℕ) : ℕ :=
  (axisHom j p).natTrailingDegree

/-- The least exponent is additive on products. -/
theorem axisOrder_mul (j : σ) {p q : MvPolynomial σ ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    axisOrder j (p * q) = axisOrder j p + axisOrder j q := by
  rw [axisOrder, map_mul]
  exact Polynomial.natTrailingDegree_mul (axisHom_ne_zero j hp) (axisHom_ne_zero j hq)

/-- The least exponent of a sum is the minimum. -/
theorem axisOrder_add (j : σ) {p q : MvPolynomial σ ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    axisOrder j (p + q) = min (axisOrder j p) (axisOrder j q) := by
  have hp' := axisHom_ne_zero j hp
  have hq' := axisHom_ne_zero j hq
  simp only [axisOrder, map_add]
  set u := axisHom j p
  set w := axisHom j q
  have hu := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp'
  have hw := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hq'
  rw [Polynomial.trailingCoeff] at hu hw
  have hne : u + w ≠ 0 := fun h => by
    have h' := congrArg (Polynomial.coeff · u.natTrailingDegree) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at h'
    omega
  refine le_antisymm (le_min ?_ ?_) (Polynomial.le_natTrailingDegree hne fun i hi => ?_)
  · refine Polynomial.natTrailingDegree_le_of_ne_zero ?_
    rw [Polynomial.coeff_add]
    omega
  · refine Polynomial.natTrailingDegree_le_of_ne_zero ?_
    rw [Polynomial.coeff_add]
    omega
  · rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le (min_le_left _ _)),
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le (min_le_right _ _)), add_zero]

/-- The element is a quotient of polynomials with natural coefficients whose least exponents of
the variable `j` differ by `v`. -/
def HasTropicalValue (j : σ) (z : FractionRing (MvPolynomial σ ℚ)) (v : ℤ) : Prop :=
  ∃ p q : MvPolynomial σ ℕ, p ≠ 0 ∧ q ≠ 0 ∧ z * natFractionHom σ q = natFractionHom σ p ∧
    v = (axisOrder j p : ℤ) - axisOrder j q

namespace HasTropicalValue

variable {j : σ} {z w : FractionRing (MvPolynomial σ ℚ)} {v u : ℤ}

/-- The least exponent is determined by the element. -/
theorem unique (h : HasTropicalValue j z v) (h' : HasTropicalValue j z u) : v = u := by
  obtain ⟨p, q, hp, hq, e, rfl⟩ := h
  obtain ⟨p', q', hp', hq', e', rfl⟩ := h'
  have h : p * q' = p' * q := natFractionHom_injective σ (by
    rw [map_mul, map_mul, ← e, ← e']
    ring)
  have h' := congrArg (axisOrder j) h
  rw [axisOrder_mul j hp hq', axisOrder_mul j hp' hq] at h'
  omega

/-- Such an element is not zero. -/
theorem ne_zero (h : HasTropicalValue j z v) : z ≠ 0 := by
  rintro rfl
  obtain ⟨p, q, hp, hq, e, -⟩ := h
  rw [zero_mul] at e
  exact hp (natFractionHom_injective σ (e.symm.trans (map_zero _).symm))

/-- Least exponents add on products. -/
theorem mul (h : HasTropicalValue j z v) (h' : HasTropicalValue j w u) :
    HasTropicalValue j (z * w) (v + u) := by
  obtain ⟨p, q, hp, hq, e, rfl⟩ := h
  obtain ⟨p', q', hp', hq', e', rfl⟩ := h'
  refine ⟨p * p', q * q', mul_ne_zero hp hp', mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_mul, map_mul, ← e, ← e']
    ring
  · rw [axisOrder_mul j hp hp', axisOrder_mul j hq hq']
    push_cast
    ring

/-- The inverse has the opposite least exponent. -/
theorem inv (h : HasTropicalValue j z v) : HasTropicalValue j z⁻¹ (-v) := by
  have hz := h.ne_zero
  obtain ⟨p, q, hp, hq, e, rfl⟩ := h
  refine ⟨q, p, hq, hp, ?_, by ring⟩
  rw [← e, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

/-- The least exponent of a sum is the minimum. -/
theorem add (h : HasTropicalValue j z v) (h' : HasTropicalValue j w u) :
    HasTropicalValue j (z + w) (min v u) := by
  obtain ⟨p, q, hp, hq, e, rfl⟩ := h
  obtain ⟨p', q', hp', hq', e', rfl⟩ := h'
  refine ⟨p * q' + p' * q, q * q', fun h0 => ?_, mul_ne_zero hq hq', ?_, ?_⟩
  · refine mul_ne_zero hp hq' (MvPolynomial.ext _ _ fun d => ?_)
    have hd := congrArg (MvPolynomial.coeff d) h0
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hd ⊢
    omega
  · rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']
    ring
  · rw [axisOrder_add j (mul_ne_zero hp hq') (mul_ne_zero hp' hq), axisOrder_mul j hp hq',
      axisOrder_mul j hp' hq, axisOrder_mul j hq hq']
    omega

end HasTropicalValue

/-- A positive integer has least exponent `0`. -/
theorem hasTropicalValue_natCast (j : σ) {c : ℕ} (hc : c ≠ 0) :
    HasTropicalValue j (c : FractionRing (MvPolynomial σ ℚ)) 0 :=
  ⟨MvPolynomial.C c, 1, fun h => hc (MvPolynomial.C_injective σ ℕ (h.trans (map_zero _).symm)),
    one_ne_zero, by simp [natFractionHom],
    by simp [axisOrder, axisHom]⟩

/-- The least exponent of a variable. -/
theorem hasTropicalValue_X (j i : σ) :
    HasTropicalValue j (algebraMap (MvPolynomial σ ℚ) _ (X i)) (if i = j then 1 else 0) :=
  ⟨X i, 1, MvPolynomial.X_ne_zero i, one_ne_zero, by simp [natFractionHom],
    by by_cases h : i = j <;> simp [axisOrder, axisHom, h]⟩

/-- The least exponent of a monomial in elements with given least exponents. -/
theorem hasTropicalValue_prod_zpow {j : σ} {α : Type*} (s : Finset α)
    {z : α → FractionRing (MvPolynomial σ ℚ)} {v : α → ℤ} (a : α → ℤ)
    (h : ∀ i ∈ s, HasTropicalValue j (z i) (v i)) :
    HasTropicalValue j (∏ i ∈ s, z i ^ a i) (∑ i ∈ s, a i * v i) := by
  classical
  have hone : HasTropicalValue j (1 : FractionRing (MvPolynomial σ ℚ)) 0 := by
    simpa using hasTropicalValue_natCast j one_ne_zero
  have hpow : ∀ {w : FractionRing (MvPolynomial σ ℚ)} {u : ℤ}, HasTropicalValue j w u →
      ∀ n : ℕ, HasTropicalValue j (w ^ n) (n * u) := by
    intro w u hw n
    induction n with
    | zero => simpa using hone
    | succ n ih => simpa [pow_succ, add_mul] using ih.mul hw
  induction s using Finset.induction_on with
  | empty => simpa using hone
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine HasTropicalValue.mul ?_ (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
    have hz := h i (Finset.mem_insert_self i s)
    obtain ⟨n, hn | hn⟩ := (a i).eq_nat_or_neg
    · simpa [hn] using hpow hz n
    · simpa [hn, zpow_neg] using (hpow hz n).inv

/-- A sum of elements with least exponents at least `v`, one of them exactly `v`, has the least
exponent `v`. -/
theorem hasTropicalValue_sum {j : σ} {α : Type*} (s : Finset α)
    {z : α → FractionRing (MvPolynomial σ ℚ)} {u : α → ℤ} {v : ℤ}
    (h : ∀ i ∈ s, HasTropicalValue j (z i) (u i)) (hle : ∀ i ∈ s, v ≤ u i) {i₀ : α}
    (hi₀ : i₀ ∈ s) (heq : u i₀ = v) : HasTropicalValue j (∑ i ∈ s, z i) v := by
  classical
  have key : ∀ t : Finset α, t.Nonempty → (∀ i ∈ t, i ∈ s) →
      ∃ w, HasTropicalValue j (∑ i ∈ t, z i) w ∧ v ≤ w ∧ ∀ i ∈ t, w ≤ u i := by
    intro t ht
    induction ht using Finset.Nonempty.cons_induction with
    | singleton i =>
      intro hs
      refine ⟨u i, by simpa using h i (hs i (by simp)), hle i (hs i (by simp)), ?_⟩
      simp
    | cons i t hit _ ih =>
      intro hs
      obtain ⟨w, hw, hvw, hwu⟩ := ih fun l hl => hs l (Finset.mem_cons_of_mem hl)
      refine ⟨min (u i) w, ?_, le_min (hle i (hs i (Finset.mem_cons_self i t))) hvw, ?_⟩
      · rw [Finset.sum_cons]
        exact (h i (hs i (Finset.mem_cons_self i t))).add hw
      · intro l hl
        rcases Finset.mem_cons.1 hl with rfl | hl
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hwu l hl)
  obtain ⟨w, hw, hvw, hwu⟩ := key s ⟨i₀, hi₀⟩ fun i hi => hi
  rwa [show v = w from le_antisymm hvw (heq ▸ hwu i₀ hi₀)]

/-- If in a seed one member has least exponent `1` and all others `0`, so it is after a mutation
at another label. -/
theorem hasTropicalValue_mutationAt {j : σ} {m : ℕ} {ex : Finset (Fin m)} {l : Fin m} {k : ex}
    (hk : (k : Fin m) ≠ l) {X : Fin m → FractionRing (MvPolynomial σ ℚ)}
    {B : Matrix (Fin m) ex ℤ} (hX : ∀ i, HasTropicalValue j (X i) (if i = l then 1 else 0))
    (i : Fin m) :
    HasTropicalValue j ((SkewSymmetrizableSeed.mutationAt k X B).1 i)
      (if i = l then 1 else 0) := by
  rcases eq_or_ne i (k : Fin m) with rfl | hi
  · have hterm : ∀ a : Fin m → ℕ, HasTropicalValue j (∏ i, X i ^ a i) (a l) := fun a => by
      have h := hasTropicalValue_prod_zpow Finset.univ (fun i => (a i : ℤ)) fun i _ => hX i
      simpa using h
    have h := ((hterm fun i => (B i k).toNat).add (hterm fun i => (-B i k).toNat)).mul (hX k).inv
    simp only [SkewSymmetrizableSeed.mutationAt, Function.update_self, if_neg hk, neg_zero,
      add_zero] at h ⊢
    rw [div_eq_mul_inv]
    rwa [show min ((B l k).toNat : ℤ) ((-B l k).toNat : ℤ) = 0 by omega] at h
  · simpa [SkewSymmetrizableSeed.mutationAt, hi] using hX i

/-- If in a seed one frozen member has least exponent `1` and all others `0`, so it is in every
seed reached from it. -/
theorem hasTropicalValue_of_labelledReachable {j : σ} {m : ℕ} {ex : Finset (Fin m)}
    {l : Fin m} (hl : l ∉ ex)
    {S T : (Fin m → FractionRing (MvPolynomial σ ℚ)) × Matrix (Fin m) ex ℤ}
    (hS : ∀ i, HasTropicalValue j (S.1 i) (if i = l then 1 else 0))
    (h : SkewSymmetrizableSeed.LabelledReachable S T) (i : Fin m) :
    HasTropicalValue j (T.1 i) (if i = l then 1 else 0) := by
  revert i
  induction h with
  | refl => exact hS
  | tail _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    exact hasTropicalValue_mutationAt (k := k) (fun e => hl (by rw [← e]; exact k.2)) ih

end Cluster
