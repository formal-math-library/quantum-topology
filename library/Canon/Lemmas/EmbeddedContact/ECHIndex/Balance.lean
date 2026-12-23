/-
The terms of the index of embedded contact homology balance.
-/
import Canon.EmbeddedContact.Index

/-!
# The balance of the terms of the ECH index

Under a change of the trivialisation the relative first Chern numbers, the relative intersection
numbers and the Conley–Zehnder indices change by sums of the turns over the orbits at the ends.
These sums cancel.

## Main definitions

* `EmbeddedContact.weightSum`, `EmbeddedContact.weightPairing`: the sums.

## Main results

* `EmbeddedContact.indexValue_eq`: they cancel.
-/

noncomputable section

namespace EmbeddedContact

variable {A : Type*}

/-- The sum of the numbers `w` over a set with multiplicities. -/
def weightSum (w : A → ℤ) : (A →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun a => multiplesHom ℤ (w a)

/-- The sum of the numbers `w` over the pairs of equal elements of two sets with multiplicities. -/
def weightPairing (w : A → ℤ) : (A →₀ ℕ) →+ (A →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun a => multiplesHom _
    ((multiplesHom ℤ (w a)).comp (Finsupp.applyAddHom a))

/-- The weighted sum over the elements. -/
theorem weightSum_apply (w : A → ℤ) (p : A →₀ ℕ) :
    weightSum w p = ∑ a ∈ p.support, (p a : ℤ) * w a := by
  simp [weightSum, Finsupp.sum]

/-- The weighted pairing as a sum over the elements. -/
theorem weightPairing_apply (w : A → ℤ) (p q : A →₀ ℕ) :
    weightPairing w p q = ∑ a ∈ p.support, (p a : ℤ) * (q a * w a) := by
  simp [weightPairing, Finsupp.sum]

/-- The weighted sum of one element with a multiplicity. -/
theorem weightSum_single (w : A → ℤ) (a : A) (k : ℕ) :
    weightSum w (Finsupp.single a k) = k * w a := by
  simp [weightSum]

open scoped Classical in
/-- The weighted pairing of two elements with multiplicities. -/
theorem weightPairing_single (w : A → ℤ) (a b : A) (k l : ℕ) :
    weightPairing w (Finsupp.single a k) (Finsupp.single b l) =
      if a = b then (k : ℤ) * l * w a else 0 := by
  rw [weightPairing, Finsupp.liftAddHom_apply_single]
  by_cases h : a = b
  · subst h
    simp [mul_assoc]
  · simp [h]

/-- When the index of the `k`-fold cover changes by `2 k w`, the sum over the covers changes by the
weighted sum and the weighted pairing. -/
theorem coverSum_sub_two_mul {n n' : A → ℕ → ℤ} {w : A → ℤ} {p : A →₀ ℕ}
    (h : ∀ a ∈ p.support, ∀ k ∈ Finset.Icc 1 (p a), n' a k = n a k - 2 * (k * w a)) :
    coverSum n' p = coverSum n p - (weightSum w p + weightPairing w p p) := by
  have h1 : ∀ (r : ℕ), (∑ k ∈ Finset.Icc 1 r, (k : ℤ)) * 2 = r + r * r := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
      push_cast
      ring
  rw [coverSum, coverSum, weightSum_apply, weightPairing_apply, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (h a ha), Finset.sum_sub_distrib]
  have h2 : ∑ k ∈ Finset.Icc 1 (p a), 2 * ((k : ℤ) * w a) = (p a + p a * p a) * w a := by
    rw [← h1, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2]
  ring

/-- **The terms of the index balance.** -/
theorem indexValue_eq {ι : Type*} [Fintype ι] {d : ι → ℕ} {c c' : ι → ℤ} {q q' : ι → ι → ℤ}
    {n n' : A → ℕ → ℤ} {w : A → ℤ} {P N : ι → (A →₀ ℕ)} {p m : A →₀ ℕ} (hp : p = ∑ i, d i • P i)
    (hm : m = ∑ i, d i • N i) (hc : ∀ i, c' i = c i + (weightSum w (P i) - weightSum w (N i)))
    (hq : ∀ i j, q' i j =
      q i j + (weightPairing w (P i) (P j) - weightPairing w (N i) (N j)))
    (hn : ∀ a ∈ p.support, ∀ k ∈ Finset.Icc 1 (p a), n' a k = n a k - 2 * (k * w a))
    (hn' : ∀ a ∈ m.support, ∀ k ∈ Finset.Icc 1 (m a), n' a k = n a k - 2 * (k * w a)) :
    indexValue d c' q' n' p m = indexValue d c q n p m := by
  have hL : ∀ (p : A →₀ ℕ) (P : ι → (A →₀ ℕ)), p = ∑ i, d i • P i →
      ∑ i, (d i : ℤ) * weightSum w (P i) = weightSum w p ∧
      ∑ i, ∑ j, (d i : ℤ) * (d j : ℤ) * weightPairing w (P i) (P j) = weightPairing w p p := by
    rintro _ P rfl
    constructor
    · simp [map_sum]
    · simp only [map_sum, map_nsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [indexValue, indexValue, coverSum_sub_two_mul hn, coverSum_sub_two_mul hn', ← (hL p P hp).1,
    ← (hL p P hp).2, ← (hL m N hm).1, ← (hL m N hm).2]
  simp only [hc, hq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- A sum over the punctures in terms of the sets of orbits at the ends. -/
theorem sum_punctures_eq {D : Type*} {S : Finset D} {σ : D → ℤˣ} {C : D → A} {k : D → ℕ}
    {P N : A →₀ ℕ} (hP : P = ∑ z ∈ S with σ z = 1, Finsupp.single (C z) (k z))
    (hN : N = ∑ z ∈ S with σ z = -1, Finsupp.single (C z) (k z)) (w : A → ℤ) :
    ∑ p ∈ S, (σ p : ℤ) * (k p * w (C p)) = weightSum w P - weightSum w N := by
  rw [hP, hN, map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not S fun z => σ z = 1,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun z hz => ?_) ?_
  · rw [(Finset.mem_filter.1 hz).2, weightSum_single]
    simp
  · refine Finset.sum_congr (Finset.filter_congr fun z _ => Int.units_ne_iff_eq_neg) fun z hz => ?_
    rw [(Finset.mem_filter.1 hz).2, weightSum_single]
    simp

open scoped Classical in
/-- A sum over pairs of punctures in terms of the sets of orbits at the ends. -/
theorem sum_punctures_prod_eq {D E : Type*} {S : Finset D} {σ : D → ℤˣ} {C : D → A} {k : D → ℕ}
    {P N : A →₀ ℕ} (hP : P = ∑ z ∈ S with σ z = 1, Finsupp.single (C z) (k z))
    (hN : N = ∑ z ∈ S with σ z = -1, Finsupp.single (C z) (k z)) {T : Finset E} {τ : E → ℤˣ}
    {B : E → A} {l : E → ℕ} {P' N' : A →₀ ℕ}
    (hP' : P' = ∑ z ∈ T with τ z = 1, Finsupp.single (B z) (l z))
    (hN' : N' = ∑ z ∈ T with τ z = -1, Finsupp.single (B z) (l z)) (w : A → ℤ) :
    ∑ r ∈ S ×ˢ T with σ r.1 = τ r.2 ∧ C r.1 = B r.2, (σ r.1 : ℤ) * (k r.1 * l r.2 * w (C r.1)) =
      weightPairing w P P' - weightPairing w N N' := by
  have h1 : ∀ s : ℤˣ, weightPairing w (∑ z ∈ S with σ z = s, Finsupp.single (C z) (k z))
      (∑ z ∈ T with τ z = s, Finsupp.single (B z) (l z)) =
      ∑ r ∈ S ×ˢ T, if σ r.1 = s ∧ τ r.2 = s ∧ C r.1 = B r.2 then
        (k r.1 * l r.2 * w (C r.1) : ℤ) else 0 := fun s => by
    rw [map_sum (weightPairing w), AddMonoidHom.finsetSum_apply, Finset.sum_product,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.sum_filter]
    split_ifs with ha
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [weightPairing_single]
      by_cases hb : τ b = s <;> simp [ha, hb]
    · simp [ha]
  rw [hP, hN, hP', hN', h1, h1, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases Int.units_eq_one_or (σ r.1) with h | h <;>
    rcases Int.units_eq_one_or (τ r.2) with h' | h' <;>
      by_cases hC : C r.1 = B r.2 <;> simp [h, h', hC]

end EmbeddedContact
