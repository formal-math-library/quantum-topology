/-
The Cartan modes of a seed: their action on the currents and their commutators.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Charged.Shifts

/-!
# The Cartan modes of a seed

A bracket that multiplies the exponential of a series with commuting coefficients by a multiple of
`u ^ t` is nonzero on one of these coefficients only.  The commutators of the currents show that
the Cartan modes of negative degree act in this way on the Cartan series, which gives the action of
all Cartan modes on the currents and their commutators.

## Main statements

* `ComparisonTheorems.QuantumAffine.lie_exponent`.
* `ComparisonTheorems.QuantumAffine.ChargedSeed.lie_H_x`: the Cartan modes shift the currents.
* `ComparisonTheorems.QuantumAffine.ChargedSeed.lie_H_H`: the commutators of the Cartan modes.
-/

namespace ComparisonTheorems.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop Finset
open StatementNotions.MeromorphicTensor

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If a bracket multiplies the exponential of a series by `z u ^ t`, it sends the coefficient of
degree `t` of the series to `z` and the others to zero. -/
theorem lie_exponent {A : Type*} [Ring A] [Algebra ℂ A] {a : ℕ → A}
    (ha : ∀ i j, Commute (a i) (a j)) {b z : A} (hz : ∀ i, Commute (a i) z) {t : ℕ}
    (h : ∀ n, ⁅b, expCoeff a n⁆ = if t ≤ n then z * expCoeff a (n - t) else 0) {n : ℕ}
    (hn : n ≠ 0) : ⁅b, a n⁆ = if n = t then z else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e := congrArg (⁅b, ·⁆) (natCast_smul_expCoeff ha n)
    simp only [lie_smul, lie_sum, lie_mul_eq, smul_add, sum_add_distrib, h] at e
    have s1 : ∑ x ∈ antidiagonal n, (x.1 : ℂ) • (⁅b, a x.1⁆ * expCoeff a x.2) =
        (n : ℂ) • ⁅b, a n⁆ + if t < n then (t : ℂ) • (z * expCoeff a (n - t)) else 0 := by
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self, expCoeff_zero,
        mul_one, add_comm]
      congr 1
      have hs := sum_ite_eq (range n) t fun p => (p : ℂ) • (z * expCoeff a (n - p))
      simp only [mem_range] at hs
      rw [← hs]
      refine sum_congr rfl fun p hp => ?_
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · rw [ih p (mem_range.1 hp) hp0]
        rcases eq_or_ne p t with rfl | hpt
        · rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hpt, if_neg hpt.symm, zero_mul, smul_zero]
    have s2 : ∑ x ∈ antidiagonal n,
        (x.1 : ℂ) • (a x.1 * if t ≤ x.2 then z * expCoeff a (x.2 - t) else 0) =
        if t ≤ n then ((n - t : ℕ) : ℂ) • (z * expCoeff a (n - t)) else 0 := by
      simp only [mul_ite, mul_zero, smul_ite, smul_zero]
      rw [← sum_filter]
      split_ifs with htn
      · rw [Nat.antidiagonal_filter_le_snd_of_le htn, sum_map, ← mul_smul_comm,
          natCast_smul_expCoeff ha, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp [← mul_assoc, (hz x.1).eq]
      · refine sum_eq_zero fun x hx => ?_
        have := mem_antidiagonal.1 (mem_filter.1 hx).1
        have := (mem_filter.1 hx).2
        omega
    rw [s1, s2] at e
    refine smul_right_injective A (Nat.cast_ne_zero.2 hn : (n : ℂ) ≠ 0) ?_
    change (n : ℂ) • _ = (n : ℂ) • _
    rcases lt_trichotomy n t with hlt | rfl | hlt
    · rw [if_neg hlt.not_ge, if_neg hlt.not_gt, if_neg hlt.not_ge, smul_zero, add_zero,
        add_zero] at e
      rw [if_neg hlt.ne, smul_zero, ← e]
    · simp only [le_refl, lt_irrefl, if_true, if_false, Nat.sub_self, expCoeff_zero, mul_one,
        Nat.cast_zero, zero_smul, add_zero] at e ⊢
      exact e.symm
    · rw [if_pos hlt.le, if_pos hlt, if_pos hlt.le, Nat.cast_sub hlt.le] at e
      rw [if_neg hlt.ne', smul_zero]
      linear_combination (norm := module) -e

variable {I : Type} {R A : Type*} [CommRing R] [Ring A] [Algebra ℂ A] [Algebra R A]
  {C : CartanDatum I} {q : ℂˣ} {G : ℤ → R} {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A}

namespace ChargedSeed

variable (h : ChargedSeed C q G k x H)
include h

/-- The Cartan modes of degrees at least zero commute. -/
theorem commute_H_natCast (i j : I) (m n : ℕ) : Commute (H i m) (H j n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h.H_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h.H_zero]
  exact h.upper.H_comm i j m n (by omega) (by omega)

/-- A bracket that multiplies the Cartan series by `z u ^ t` is known on the Cartan modes. -/
theorem lie_H_of_lie_realPhi {b : A} {i : I} (hk : Commute b (k i)) {z : R} {t : ℕ}
    (hb : ∀ n, ⁅b, realPhi C q k H 1 i n⁆ = z • realPhi C q k H 1 i (n - t)) {n : ℕ} (hn : n ≠ 0) :
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) • ⁅b, H i n⁆ = if n = t then z • 1 else 0 := by
  set d := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  set a : ℕ → A := fun m => d • H i m
  have hφ : ∀ n : ℕ, realPhi C q k H 1 i n = k i * expCoeff a n := fun n => by
    simp [realPhi, a, d]
  have e := lie_exponent (a := a) (fun m n =>
    ((h.commute_H_natCast i i m n).smul_left d).smul_right d) (b := b) (z := z • 1) (t := t)
    (fun m => (Commute.one_right _).smul_right z) (fun n => ?_) hn
  · rw [← e, lie_smul]
  · have e := hb n
    rw [hφ, lie_mul_eq, hk.lie_eq, zero_mul, zero_add] at e
    refine (Units.mul_right_inj (k i)).1 ?_
    rw [e]
    split_ifs with htn
    · rw [← Nat.cast_sub htn, hφ, smul_one_mul, mul_smul_comm]
    · rw [mul_zero, realPhi, if_neg (by simp; omega), smul_zero]

variable [Algebra ℂ R] [IsScalarTower ℂ R A] (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hq

/-- The Cartan modes of positive degree shift all currents. -/
theorem H_x_of_pos (s : ℤˣ) (i j : I) {r : ℤ} (hr : 0 < r) (l : ℤ) : ⁅H i r, x s j l⁆ =
    (((s : ℤ) : ℂ) * hCoeff C q i j r) • G (-(s * r)) • x s j (r + l) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  have hz : ∀ y : A, ⁅⁅H i n, H j (-1)⁆, y⁆ = 0 := fun y => by
    have e := h.lie_H_of_lie_realPhi (b := H j (-1)) (i := i) (t := 1)
      (z := algebraMap ℂ R (hCoeff C q j i 1) * (G (-2) - G 2))
      (h.k_H i j (r := -1) (by simp)).symm
      (fun m => by rw [h.lie_H_neg_one_realPhi hq, mul_smul, algebraMap_smul, Nat.cast_one])
      (n := n) (by omega)
    rw [← smul_eq_zero_iff_right (qPow_sub_inv_ne_zero hq i), ← smul_lie, ← lie_skew (H i n),
      smul_neg, e]
    split_ifs <;> simp [(Commute.one_left y).lie_eq]
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℤ, 2 * l₀ + (s : ℤ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  rcases le_total l₀ l with hl | hl
  · exact h.upper.H_x s i j _ l hr (by omega)
  induction l, hl using Int.leInductionDown with
  | base => exact h.upper.H_x s i j _ _ hr (by omega)
  | pred l hl ih =>
    have hj := hCoeff_self_ne_zero hq j one_ne_zero
    have hc : ((s : ℤ) : ℂ) * hCoeff C q j j 1 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) hj
    have e : x s j (l - 1) =
        (((s : ℤ) : ℂ) * hCoeff C q j j 1)⁻¹ • G s • ⁅H j (-1), x s j l⁆ := by
      rw [h.H_neg_one_x hq, G_smul_comm, h.G_smul_smul, add_neg_cancel, h.G_zero, one_smul,
        inv_smul_smul₀ hc]
    rw [e, lie_smul, lie_smul, leibniz_lie, hz, ih, zero_add, lie_smul, lie_smul, h.H_neg_one_x hq]
    simp only [G_smul_comm, h.G_smul_smul, smul_smul, add_sub_assoc]
    congr 1
    · field_simp
    · ring_nf

/-- The Cartan modes of negative degree shift all currents. -/
theorem H_neg_x_of_pos (s : ℤˣ) (i j : I) {r : ℤ} (hr : 0 < r) (l : ℤ) : ⁅H i (-r), x s j l⁆ =
    (((s : ℤ) : ℂ) * hCoeff C q i j r) • G (-(s * r)) • x s j (l - r) := by
  have e := h.flip.H_x_of_pos hq (-s) i j hr (-l)
  rw [neg_lie, neg_eq_iff_eq_neg] at e
  simpa [sub_eq_add_neg, add_comm] using e

/-- **The Cartan modes shift the currents.** -/
theorem lie_H_x (s : ℤˣ) (i j : I) {r : ℤ} (hr : r ≠ 0) (l : ℤ) : ⁅H i r, x s j l⁆ =
    (((s : ℤ) : ℂ) * hCoeff C q i j r) • G (-(s * |r|)) • x s j (r + l) := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · have e := h.H_neg_x_of_pos hq s i j (r := -r) (by omega) l
    rw [neg_neg, hCoeff_neg, sub_neg_eq_add, add_comm l] at e
    rw [e, abs_of_neg hr]
  · rw [h.H_x_of_pos hq s i j hr, abs_of_pos hr]

/-- The brackets of the Cartan modes of negative degree with the upper Cartan series. -/
theorem lie_H_neg_realPhi (i j : I) {t : ℤ} (ht : 0 < t) (n : ℤ) :
    ⁅H j (-t), realPhi C q k H 1 i n⁆ =
      hCoeff C q j i t • (G (-(2 * t)) - G (2 * t)) • realPhi C q k H 1 i (n - t) := by
  have hB := fun r l => sub_eq_zero.1 (h.commDefect_eq_zero hq i r l)
  have e := leibniz_lie (H j (-t)) (x 1 i 0) (x (-1) i n)
  rw [h.H_neg_x_of_pos hq 1 j i ht, h.H_neg_x_of_pos hq (-1) j i ht, smul_lie, smul_lie, lie_smul,
    lie_smul, hB, hB, hB, lie_smul, lie_sub, lie_smul, lie_smul, zero_add,
    h.lie_H_neg_realPhi_neg i j ht] at e
  have e' := congrArg (G n • ·) e
  refine smul_right_injective A (inv_ne_zero (qPow_sub_inv_ne_zero hq i)) ?_
  simp only [smul_add, smul_sub, sub_smul, smul_zero, sub_zero, G_smul_comm, h.G_smul_smul,
    Units.val_neg, Units.val_one, one_mul, Int.cast_neg, Int.cast_one] at e' ⊢
  ring_nf at e' ⊢
  rw [h.G_zero] at e'
  linear_combination (norm := module) e'

/-- The commutators of two Cartan modes of opposite signs. -/
theorem lie_H_H_neg (i j : I) {r t : ℤ} (hr : 0 < r) (ht : 0 < t) :
    ⁅H i r, H j (-t)⁆ = if r = t then
      (hCoeff C q i j r * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (G (2 * r) - G (-(2 * r))) • (1 : A) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, t = m := ⟨t.toNat, by omega⟩
  have e := h.lie_H_of_lie_realPhi (b := H j (-m)) (i := i) (t := m)
    (z := algebraMap ℂ R (hCoeff C q j i m) * (G (-(2 * m)) - G (2 * m)))
    (h.k_H i j (r := -m) (by omega)).symm
    (fun l => by rw [h.lie_H_neg_realPhi hq i j ht, mul_smul, algebraMap_smul]) (n := n) (by omega)
  refine smul_right_injective A (qPow_sub_inv_ne_zero hq i) ?_
  change _ • _ = _ • _
  rw [← lie_skew, smul_neg, e]
  simp only [Nat.cast_inj]
  split_ifs with hnm
  · subst hnm
    rw [smul_smul, ← mul_assoc, sub_inv_mul_hCoeff, mul_right_comm,
      mul_inv_cancel₀ (qPow_sub_inv_ne_zero hq j), one_mul, mul_smul, algebraMap_smul]
    module
  · rw [neg_zero, smul_zero]

/-- **The commutators of the Cartan modes.** -/
theorem lie_H_H (i j : I) {r t : ℤ} (hr : r ≠ 0) (ht : t ≠ 0) :
    ⁅H i r, H j t⁆ = if r + t = 0 then
      (hCoeff C q i j r * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (G (2 * r) - G (-(2 * r))) • (1 : A) else 0 := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne ht with ht | ht
  · rw [if_neg (by omega)]
    simpa using (h.lower.H_comm i j (-r) (-t) (by omega) (by omega)).lie_eq
  · have e := h.lie_H_H_neg hq j i ht (t := -r) (by omega)
    rw [neg_neg] at e
    rw [← lie_skew, e]
    by_cases hrt : r + t = 0
    · obtain rfl : t = -r := by omega
      have hs : hCoeff C q j i r * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ =
          hCoeff C q i j r * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (qPow_sub_inv_ne_zero hq i)
          (qPow_sub_inv_ne_zero hq j), mul_comm, ← sub_inv_mul_hCoeff, mul_comm]
      rw [if_pos rfl, if_pos hrt, hCoeff_neg, hs, mul_neg, neg_neg]
      module
    · rw [if_neg (by omega), if_neg hrt, neg_zero]
  · have e := h.lie_H_H_neg hq i j hr (t := -t) (by omega)
    rw [neg_neg] at e
    rw [e]
    simp only [add_eq_zero_iff_eq_neg]
  · rw [if_neg (by omega)]
    exact (h.upper.H_comm i j r t hr ht).lie_eq

end ChargedSeed

end ComparisonTheorems.QuantumAffine
