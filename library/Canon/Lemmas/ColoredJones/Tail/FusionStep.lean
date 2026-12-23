/-
Fusing a strand of colour one with a strand of colour j at a crossing.
-/
import Canon.Lemmas.ColoredJones.Tail.CrossingWeight

/-!
# Fusion at one crossing

Two parallel strands of colours `j` and `1`, the first to the left, with out counts `a` and `b`,
pass to one strand of colour `j + 1` and count `a + b`, or of colour `j - 1` and count
`a + b - 1`, by the matrices `fusionPlus` and `fusionMinus`.  These matrices commute with the
crossings by any strand of any colour, on either side and of either kind.

## Main definitions

* `Diagram.PD.fusionPlus`, `Diagram.PD.fusionMinus`: the two changes of basis.
* `Diagram.PD.pairUnder`, `Diagram.PD.pairOver`: the weights of the two crossings of the pair
  with a further strand.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- The change of basis from colour `j + 1` and count `M` to the counts `a`, `b` of colours `j`
and `1`. -/
noncomputable def fusionPlus (j a b M : ℕ) : R :=
  if a + b = M then
    if b = 0 then qBracket φ (j + 1 - M)
    else monomialAt η A (-2 * ((j : ℤ) + 1 - M)) 0 * qBracket φ M
  else 0

/-- The change of basis from colour `j - 1` and count `M` to the counts `a`, `b` of colours `j`
and `1`. -/
def fusionMinus (j a b M : ℕ) : R :=
  if a + b = M + 1 then
    if b = 0 then -monomialAt η A (-2 * ((j : ℤ) - M)) 0 else 1
  else 0

/-- The weight of two parallel under strands, of colour `j` to the left and `1`, crossing an over
strand of colour `l`: the latter meets first the right strand at one kind of crossing and the
left one at the other. -/
noncomputable def pairUnder (pos : Bool) (j l a b v a' b' y : ℕ) : R :=
  ∑ c ∈ range (l + 1),
    cond pos (crossingKernel η A φ pos 1 l b v b' c * crossingKernel η A φ pos j l a c a' y)
      (crossingKernel η A φ pos j l a v a' c * crossingKernel η A φ pos 1 l b c b' y)

/-- The weight of two parallel over strands, of colour `j` to the left and `1`, crossing an under
strand of colour `l`. -/
noncomputable def pairOver (pos : Bool) (j l u a b x a' b' : ℕ) : R :=
  ∑ c ∈ range (l + 1),
    cond pos (crossingKernel η A φ pos l j u a c a' * crossingKernel η A φ pos l 1 c b x b')
      (crossingKernel η A φ pos l 1 u b c b' * crossingKernel η A φ pos l j c a x a')

variable {η A φ}

/-- A sum against a delta at a shifted point. -/
theorem sum_range_mul_ite_add (n b M : ℕ) (F : ℕ → R) (c : R) :
    ∑ a ∈ range n, F a * (if a + b = M then c else 0) =
      if b ≤ M ∧ M < n + b then F (M - b) * c else 0 := by
  split_ifs with h
  · rw [sum_eq_single (M - b) (fun a _ ha => by rw [if_neg (by omega), mul_zero])
      fun ha => absurd (mem_range.2 (by omega)) ha, if_pos (by omega)]
  · exact sum_eq_zero fun a ha => by rw [if_neg (by rw [mem_range] at ha; omega), mul_zero]

/-- Two under strands, the one of colour `1` keeping its state. -/
theorem pairUnder_same (pos : Bool) {b : ℕ} (hb : b ≤ 1) (j l a v a' y : ℕ) :
    pairUnder η A φ pos j l a b v a' b y =
      monomialAt η A (cond (pos == decide (b = 0)) (2 * ((cond pos v y : ℕ) : ℤ) - l)
        (l - 2 * ((cond pos v y : ℕ) : ℤ))) 0 * crossingKernel η A φ pos j l a v a' y := by
  cases pos
  · simp only [pairUnder, cond_false, crossingKernel_one_left_same _ hb]
    by_cases hy : y ≤ l
    · rw [sum_eq_single y (fun c _ hc => by rw [if_neg (by omega), mul_zero])
        fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hy⟩, mul_comm]
    · rw [crossingKernel_eq_zero (y := y) _ (by omega), mul_zero]
      exact sum_eq_zero fun c _ => by rw [if_neg (by omega), mul_zero]
  · simp only [pairUnder, cond_true, crossingKernel_one_left_same _ hb]
    by_cases hv : v ≤ l
    · rw [sum_eq_single v (fun c _ hc => by rw [if_neg (by omega), zero_mul])
        fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hv⟩]
    · rw [crossingKernel_eq_zero (v := v) (u := a) (i := j) _ (by omega), mul_zero]
      exact sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_mul]

/-- Two under strands, the one of colour `1` receiving from the arriving over strand. -/
theorem pairUnder_true_up (j l a v a' y : ℕ) :
    pairUnder η A φ true j l a 0 v a' 1 y =
      if 1 ≤ v ∧ v ≤ l then monomialAt η A l 2 * qBracket φ (l - v + 1) *
        crossingKernel η A φ true j l a (v - 1) a' y else 0 := by
  simp only [pairUnder, cond_true, crossingKernel_one_left_up]
  split_ifs with h
  · rw [sum_eq_single (v - 1) (fun c _ hc => by rw [if_neg (by omega), zero_mul])
      fun hc => absurd (mem_range.2 (by omega)) hc, if_pos (by omega)]
  · exact sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_mul]

/-- Two under strands, the one of colour `1` receiving from the leaving over strand. -/
theorem pairUnder_false_up (j l a v a' y : ℕ) :
    pairUnder η A φ false j l a 0 v a' 1 y = monomialAt η A l 2 *
      (qBracket φ (l - y) * crossingKernel η A φ false j l a v a' (y + 1)) := by
  simp only [pairUnder, cond_false, crossingKernel_one_left_up]
  by_cases hy : y + 1 ≤ l
  · rw [sum_eq_single (y + 1) (fun c _ hc => by rw [if_neg (by omega), mul_zero])
      fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hy⟩,
      show l - (y + 1) + 1 = l - y by omega]
    ring
  · rw [show l - y = 0 by omega, qBracket_zero, zero_mul, mul_zero]
    exact sum_eq_zero fun c _ => by rw [if_neg (by omega), mul_zero]

/-- A count cannot drop from one to zero at the first strand of the pair passing under. -/
theorem pairUnder_down (pos : Bool) (j l a v a' y : ℕ) :
    pairUnder η A φ pos j l a 1 v a' 0 y = 0 := by
  cases pos <;> simp [pairUnder, crossingKernel_one_left_down]

/-- A sum over the pair against `fusionPlus`. -/
theorem sum_fusionPlus (j M : ℕ) (hM : M ≤ j + 1) (F : ℕ → ℕ → R) :
    (∑ a ∈ range (j + 1), ∑ b ∈ range 2, F a b * fusionPlus η A φ j a b M) =
      F M 0 * qBracket φ (j + 1 - M) +
        F (M - 1) 1 * (monomialAt η A (-2 * ((j : ℤ) + 1 - M)) 0 * qBracket φ M) := by
  rw [sum_comm, sum_range_succ, sum_range_one]
  simp only [fusionPlus, sum_range_mul_ite_add, if_true, one_ne_zero, if_false]
  congr 1
  · split_ifs with h
    · rw [Nat.sub_zero]
    · rw [show j + 1 - M = 0 by omega, qBracket_zero, mul_zero]
  · split_ifs with h
    · rfl
    · rw [show M = 0 by omega, qBracket_zero, mul_zero, mul_zero]

/-- A pair of states only fuses to their total by `fusionPlus`. -/
theorem sum_fusionPlus_apply (j a b : ℕ) (ha : a ≤ j) (hb : b ≤ 1) (G : ℕ → R) :
    ∑ M ∈ range (j + 2), fusionPlus η A φ j a b M * G M =
      fusionPlus η A φ j a b (a + b) * G (a + b) :=
  sum_eq_single _ (fun M _ h => by rw [fusionPlus, if_neg (by omega), zero_mul])
    fun h => absurd (mem_range.2 (by omega)) h

/-- Lowering the colour of the under strand multiplies the scaled crossing weight by a monomial.
-/
theorem qBracket_mul_crossingKernel_lower (pos : Bool) (j l a v M y : ℕ) :
    qBracket φ (j + 1 - M) * crossingKernel η A φ pos j l a v M y =
      monomialAt η A (2 * cond pos ((l : ℤ) - v) y - l) 0 *
        (qBracket φ (j + 1 - M) * crossingKernel η A φ pos (j + 1) l a v M y) := by
  by_cases h : M ≤ j
  · rw [crossingKernel_lower_under pos j l a v M y h, mul_left_comm]
  · rw [show j + 1 - M = 0 by omega, qBracket_zero, zero_mul, zero_mul, mul_zero]

/-- The scaled pair weight with a count raised is a monomial times the fused crossing weight. -/
theorem qBracket_mul_pairUnder_up (pos : Bool) (j l a v M y : ℕ) (hM : M ≤ j + 1) :
    qBracket φ M * pairUnder η A φ pos j l a 0 v (M - 1) 1 y =
      monomialAt η A (-2 * ((j : ℤ) + 1 - M)) 0 *
        (qBracket φ (M - a) * crossingKernel η A φ pos (j + 1) l a v M y) := by
  rcases M with _ | M
  · simp [qBracket_zero]
  rw [Nat.add_sub_cancel]
  cases pos
  · rw [pairUnder_false_up, crossingKernel_lower_under _ _ _ _ _ _ _ (by omega : M ≤ j),
      show qBracket φ (M + 1) * (monomialAt η A l 2 * (qBracket φ (l - y) *
        (monomialAt η A (2 * cond false ((l : ℤ) - v) ((y + 1 : ℕ) : ℤ) - l) 0 *
          crossingKernel η A φ false (j + 1) l a v M (y + 1)))) =
        monomialAt η A l 2 * monomialAt η A (2 * cond false ((l : ℤ) - v) ((y + 1 : ℕ) : ℤ) - l) 0 *
          (qBracket φ (M + 1) * qBracket φ (l - y) *
            crossingKernel η A φ false (j + 1) l a v M (y + 1)) by ring,
      crossingKernel_transfer_under' _ _ _ _ _ _ _ (by omega : M < j + 1), monomialAt_mul,
      monomialAt_mul_assoc]
    simp only [cond_false]
    push_cast
    ring_nf
  · rw [pairUnder_true_up]
    by_cases h : 1 ≤ v ∧ v ≤ l
    · obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      rw [if_pos h, Nat.add_sub_cancel, show l - (v + 1) + 1 = l - v by omega,
        crossingKernel_lower_under _ _ _ _ _ _ _ (by omega : M ≤ j),
        show qBracket φ (M + 1) * (monomialAt η A l 2 * qBracket φ (l - v) *
          (monomialAt η A (2 * cond true ((l : ℤ) - v) y - l) 0 *
            crossingKernel η A φ true (j + 1) l a v M y)) =
          monomialAt η A l 2 * monomialAt η A (2 * cond true ((l : ℤ) - v) y - l) 0 *
            (qBracket φ (M + 1) * qBracket φ (l - v) *
              crossingKernel η A φ true (j + 1) l a v M y) by ring,
        crossingKernel_transfer_under _ _ _ _ _ _ _ (by omega : M < j + 1), monomialAt_mul,
        monomialAt_mul_assoc]
      simp only [cond_true]
      push_cast
      ring_nf
    · rw [if_neg h, mul_zero]
      by_cases hk : M + 1 ≤ a
      · rw [show M + 1 - a = 0 by omega, qBracket_zero, zero_mul, mul_zero]
      · rw [crossingKernel_eq_zero _ (by omega), mul_zero, mul_zero]

/-- `1 - q ^ (m + n)` from its two parts. -/
theorem qBracket_add (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (m n : ℕ) :
    qBracket φ (m + n) = qBracket φ m + monomialAt η A (-4 * (m : ℤ)) 0 * qBracket φ n := by
  simp only [qBracket_eq (η := η) hφ, mul_sub, monomialAt_mul]
  push_cast
  ring_nf

/-- `fusionPlus` commutes with a crossing under a strand of any colour `l`. -/
theorem pairUnder_fusionPlus (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (pos : Bool)
    (j l a b v M y : ℕ) (ha : a ≤ j) (hb : b ≤ 1) (hM : M ≤ j + 1) :
    (∑ a' ∈ range (j + 1), ∑ b' ∈ range 2,
      pairUnder η A φ pos j l a b v a' b' y * fusionPlus η A φ j a' b' M) =
      ∑ M' ∈ range (j + 2), fusionPlus η A φ j a b M' *
        crossingKernel η A φ pos (j + 1) l M' v M y := by
  rw [sum_fusionPlus j M hM, sum_fusionPlus_apply j a b ha hb]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · rw [pairUnder_same _ zero_le_one, mul_assoc, mul_comm (crossingKernel η A φ pos j l a v M y),
      qBracket_mul_crossingKernel_lower, mul_left_comm (pairUnder η A φ pos j l a 0 v (M - 1) 1 y),
      mul_comm (pairUnder η A φ pos j l a 0 v (M - 1) 1 y),
      qBracket_mul_pairUnder_up _ _ _ _ _ _ _ hM,
      monomialAt_mul_assoc, monomialAt_mul_assoc, fusionPlus, if_pos rfl, if_pos rfl]
    simp only [Nat.add_zero]
    by_cases hC : a + v = M + y ∧ a ≤ M
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hC.2
      rw [show j + 1 - a = j + 1 - (a + k) + k by omega, qBracket_add (η := η) hφ,
        show a + k - a = k by omega,
        Nat.cast_sub hM, show ((a + k : ℕ) : ℤ) = (a : ℤ) + k by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring]
      cases pos
      · simp [monomialAt_zero]; ring_nf
      · simp; ring_nf; simp [monomialAt_zero]
    · rw [crossingKernel_eq_zero _ (by omega)]
      ring
  · rw [pairUnder_down, zero_mul, zero_add, pairUnder_same _ le_rfl, fusionPlus, if_pos rfl,
      if_neg one_ne_zero]
    rcases M with _ | M
    · rw [qBracket_zero, crossingKernel_eq_zero (x := 0) (i := j + 1) _ (by omega)]
      ring
    by_cases hC : a + v = M + y
    · rw [Nat.add_sub_cancel, mul_assoc (monomialAt η A _ 0) (qBracket φ (a + 1)),
        crossingKernel_raise_under_both, monomialAt_mul_assoc]
      rw [show ∀ e e' : ℤ, monomialAt η A e 0 * crossingKernel η A φ pos j l a v M y *
          (monomialAt η A e' 0 * qBracket φ (M + 1)) = monomialAt η A (e + e') 0 *
            (qBracket φ (M + 1) * crossingKernel η A φ pos j l a v M y) from fun e e' => by
        rw [show monomialAt η A (e + e') 0 = monomialAt η A e 0 * monomialAt η A e' 0 by
          rw [monomialAt_mul, add_zero]]
        ring]
      congr 2
      cases pos <;> simp [cond_true, cond_false] <;> omega
    · rw [Nat.add_sub_cancel, crossingKernel_eq_zero (i := j) _ (by omega),
        crossingKernel_eq_zero (i := j + 1) _ (by omega)]
      ring

/-- A sum over the pair against `fusionMinus`. -/
theorem sum_fusionMinus (j M : ℕ) (hM : M < j) (F : ℕ → ℕ → R) :
    (∑ a ∈ range (j + 1), ∑ b ∈ range 2, F a b * fusionMinus η A j a b M) =
      -(F (M + 1) 0 * monomialAt η A (-2 * ((j : ℤ) - M)) 0) + F M 1 := by
  rw [sum_comm, sum_range_succ, sum_range_one]
  simp only [fusionMinus, sum_range_mul_ite_add, if_true, one_ne_zero, if_false]
  rw [if_pos (by omega), if_pos (by omega), Nat.sub_zero, Nat.add_sub_cancel, mul_neg, mul_one]

/-- A pair of states only fuses to one less than their total by `fusionMinus`. -/
theorem sum_fusionMinus_apply (j a b : ℕ) (G : ℕ → R) :
    ∑ M ∈ range j, fusionMinus η A j a b M * G M =
      if 1 ≤ a + b ∧ a + b ≤ j then fusionMinus η A j a b (a + b - 1) * G (a + b - 1) else 0 := by
  split_ifs with h
  · exact sum_eq_single _ (fun M _ hne => by rw [fusionMinus, if_neg (by omega), zero_mul])
      fun hne => absurd (mem_range.2 (by omega)) hne
  · exact sum_eq_zero fun M hM => by
      rw [fusionMinus, if_neg (by rw [mem_range] at hM; omega), zero_mul]

/-- `fusionMinus` commutes with a crossing under a strand of any colour `l`. -/
theorem pairUnder_fusionMinus (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (pos : Bool)
    (j l a b v M y : ℕ) (ha : a ≤ j) (hb : b ≤ 1) (hM : M < j) :
    (∑ a' ∈ range (j + 1), ∑ b' ∈ range 2,
      pairUnder η A φ pos j l a b v a' b' y * fusionMinus η A j a' b' M) =
      ∑ M' ∈ range j, fusionMinus η A j a b M' *
        crossingKernel η A φ pos (j - 1) l M' v M y := by
  rw [sum_fusionMinus j M hM, sum_fusionMinus_apply j a b]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · refine (isUnit_qBracket_succ (φ := φ) M).mul_left_cancel ?_
    rw [mul_add, pairUnder_same _ zero_le_one]
    have hu := qBracket_mul_pairUnder_up (η := η) (A := A) (φ := φ) pos (i + 1) l a v (M + 1) y
      (by omega)
    rw [Nat.add_sub_cancel] at hu
    rw [hu, crossingKernel_lower_under pos (i + 1) l a v (M + 1) y (by omega)]
    by_cases hC : a + v = M + 1 + y ∧ a ≤ M + 1
    swap
    · rw [crossingKernel_eq_zero (i := i + 1 + 1) _ (by omega)]
      split_ifs
      · rw [crossingKernel_eq_zero _ (by omega)]
        ring
      · ring
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hC.2
    have hv : v = y + k := by omega
    subst hv
    have hcancel : ∀ G : R, monomialAt η A (cond (pos == decide ((0 : ℕ) = 0))
        (2 * ((cond pos (y + k) y : ℕ) : ℤ) - l) (l - 2 * ((cond pos (y + k) y : ℕ) : ℤ))) 0 *
          (monomialAt η A (2 * cond pos ((l : ℤ) - ((y + k : ℕ) : ℤ)) y - l) 0 * G) = G :=
        fun G => by
      rw [monomialAt_mul_assoc]
      cases pos <;> (simp; ring_nf; simp [monomialAt_zero])
    rw [hcancel, show M + 1 - a = k by omega]
    rcases a with _ | a
    · rw [if_neg (by omega), show M + 1 = k by omega, mul_zero]
      push_cast [show (M : ℤ) = (k : ℤ) - 1 by omega]
      ring_nf
    · rw [if_pos (by omega)]
      simp only [Nat.add_zero, Nat.add_sub_cancel]
      rw [fusionMinus, if_pos (by omega), if_pos rfl]
      have hr := crossingKernel_raise_under_both (η := η) (A := A) (φ := φ) pos i l a (y + k) M y
      rw [crossingKernel_lower_under pos (i + 1) l (a + 1) (y + k) (M + 1) y (by omega)] at hr
      have hadd : qBracket φ (M + 1) = qBracket φ k +
          monomialAt η A (-4 * (k : ℤ)) 0 * qBracket φ (a + 1) := by
        rw [← qBracket_add hφ, Nat.add_comm k (a + 1), ← hk]
      have hm : ∀ e e' : ℤ, monomialAt η A (e + e') 0 = monomialAt η A e 0 * monomialAt η A e' 0 :=
        fun e e' => by rw [monomialAt_mul, add_zero]
      have hinv : monomialAt η A (2 * cond pos (y : ℤ) ((l : ℤ) - ((y + k : ℕ) : ℤ)) - l) 0 *
          monomialAt η A ((l : ℤ) - 2 * cond pos (y : ℤ) ((l : ℤ) - ((y + k : ℕ) : ℤ))) 0 = 1 := by
        rw [← hm]
        ring_nf
        exact monomialAt_zero
      have he : monomialAt η A (-2 * (((i + 1 : ℕ) : ℤ) - (a : ℤ))) 0 *
          (monomialAt η A (2 * cond pos (y : ℤ) ((l : ℤ) - ((y + k : ℕ) : ℤ)) - l) 0 *
            monomialAt η A (2 * cond pos ((l : ℤ) - ((y + k : ℕ) : ℤ)) y - l) 0) =
          monomialAt η A (-2 * (((i + 1 : ℕ) : ℤ) + 1 - ((M + 1 : ℕ) : ℤ))) 0 *
            monomialAt η A (-4 * (k : ℤ)) 0 := by
        rw [← hm, ← hm, ← hm]
        cases pos <;> (simp; congr 1; omega)
      have hM0 : -2 * (((i + 1 : ℕ) : ℤ) - (M : ℤ)) =
          -2 * (((i + 1 : ℕ) : ℤ) + 1 - ((M + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [hM0]
      set G := crossingKernel η A φ pos (i + 1 + 1) l (a + 1) (y + k) (M + 1) y
      linear_combination monomialAt η A (-2 * (((i + 1 : ℕ) : ℤ) + 1 - ((M + 1 : ℕ) : ℤ))) 0 * G *
          (-hadd) + qBracket φ (a + 1) * G * he -
        monomialAt η A (-2 * (((i + 1 : ℕ) : ℤ) - (a : ℤ))) 0 *
          monomialAt η A (2 * cond pos (y : ℤ) ((l : ℤ) - ((y + k : ℕ) : ℤ)) - l) 0 * hr -
        monomialAt η A (-2 * (((i + 1 : ℕ) : ℤ) - (a : ℤ))) 0 * qBracket φ (M + 1) *
          crossingKernel η A φ pos i l a (y + k) M y * hinv
  · rw [pairUnder_down, zero_mul, neg_zero, zero_add, pairUnder_same _ le_rfl]
    split_ifs with h
    · rw [Nat.add_sub_cancel, fusionMinus, if_pos rfl, if_neg one_ne_zero, one_mul,
        crossingKernel_lower_under pos i l a v M y (by omega)]
      congr 2
      cases pos
      · simp
      · simp; ring
    · rw [crossingKernel_eq_zero _ (by omega), mul_zero]

/-- Two over strands, the one of colour `1` keeping its state. -/
theorem pairOver_same (pos : Bool) {b : ℕ} (hb : b ≤ 1) (j l u a x a' : ℕ) :
    pairOver η A φ pos j l u a b x a' b =
      monomialAt η A (cond (pos == decide (b = 0)) (2 * ((cond pos x u : ℕ) : ℤ) - l)
        (l - 2 * ((cond pos x u : ℕ) : ℤ))) 0 * crossingKernel η A φ pos l j u a x a' := by
  cases pos
  · simp only [pairOver, cond_false, crossingKernel_one_right_same _ hb]
    by_cases hu : u ≤ l
    · rw [sum_eq_single u (fun c _ hc => by rw [if_neg (by omega), zero_mul])
        fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hu⟩]
    · rw [crossingKernel_eq_zero (u := u) (j := j) _ (by omega), mul_zero]
      exact sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_mul]
  · simp only [pairOver, cond_true, crossingKernel_one_right_same _ hb]
    by_cases hx : x ≤ l
    · rw [sum_eq_single x (fun c _ hc => by rw [if_neg (by omega), mul_zero])
        fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hx⟩, mul_comm]
    · rw [crossingKernel_eq_zero (x := x) (j := j) _ (by omega), mul_zero]
      exact sum_eq_zero fun c _ => by rw [if_neg (by omega), mul_zero]

/-- Two over strands, the one of colour `1` giving to the leaving under strand. -/
theorem pairOver_true_down (j l u a x a' : ℕ) (hx : x ≤ l) :
    pairOver η A φ true j l u a 1 x a' 0 = monomialAt η A l 2 *
      (qBracket φ x * crossingKernel η A φ true l j u a (x - 1) a') := by
  simp only [pairOver, cond_true, crossingKernel_one_right_down]
  rcases x with _ | x
  · rw [qBracket_zero, zero_mul, mul_zero]
    exact sum_eq_zero fun c _ => by rw [if_neg (by omega), mul_zero]
  · rw [sum_eq_single x (fun c _ hc => by rw [if_neg (by omega), mul_zero])
      fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hx⟩, Nat.add_sub_cancel]
    ring

/-- Two over strands, the one of colour `1` giving to the arriving under strand. -/
theorem pairOver_false_down (j l u a x a' : ℕ) :
    pairOver η A φ false j l u a 1 x a' 0 = monomialAt η A l 2 *
      (qBracket φ (u + 1) * crossingKernel η A φ false l j (u + 1) a x a') := by
  simp only [pairOver, cond_false, crossingKernel_one_right_down]
  by_cases hu : u + 1 ≤ l
  · rw [sum_eq_single (u + 1) (fun c _ hc => by rw [if_neg (by omega), zero_mul])
      fun hc => absurd (mem_range.2 (by omega)) hc, if_pos ⟨rfl, hu⟩, mul_assoc]
  · rw [crossingKernel_eq_zero (u := u + 1) (j := j) _ (by omega), mul_zero, mul_zero]
    exact sum_eq_zero fun c _ => by rw [if_neg (by omega), zero_mul]

/-- A count cannot rise from zero to one at the second strand of the pair passing over. -/
theorem pairOver_up (pos : Bool) (j l u a x a' : ℕ) :
    pairOver η A φ pos j l u a 0 x a' 1 = 0 := by
  cases pos <;> simp [pairOver, crossingKernel_one_right_up]

/-- The scaled pair weight with a count lowered is a monomial times the fused crossing weight. -/
theorem qBracket_mul_pairOver_down (pos : Bool) (j l u a x M : ℕ) (hx : x ≤ l) :
    qBracket φ (j + 1 - M) * pairOver η A φ pos j l u a 1 x M 0 =
      monomialAt η A (-2 * ((j : ℤ) - a)) 0 *
        (qBracket φ (x - u) * crossingKernel η A φ pos l (j + 1) u (a + 1) x M) := by
  cases pos
  · rw [pairOver_false_down,
      show qBracket φ (j + 1 - M) * (monomialAt η A l 2 * (qBracket φ (u + 1) *
        crossingKernel η A φ false l j (u + 1) a x M)) = monomialAt η A l 2 * qBracket φ (u + 1) *
          (qBracket φ (j + 1 - M) * crossingKernel η A φ false l j (u + 1) a x M) by ring,
      crossingKernel_lower_over,
      show ∀ (m m' : R), m * qBracket φ (u + 1) * (m' * (qBracket φ (j + 1 - a) *
        crossingKernel η A φ false l (j + 1) (u + 1) a x M)) = m * m' * (qBracket φ (u + 1) *
          qBracket φ (j + 1 - a) * crossingKernel η A φ false l (j + 1) (u + 1) a x M) from
        fun m m' => by ring,
      crossingKernel_transfer_over, monomialAt_mul, monomialAt_mul_assoc]
    simp only [cond_false]
    push_cast
    ring_nf
  · rw [pairOver_true_down _ _ _ _ _ _ hx]
    rcases x with _ | x
    · simp [qBracket_zero]
    rw [Nat.add_sub_cancel,
      show qBracket φ (j + 1 - M) * (monomialAt η A l 2 * (qBracket φ (x + 1) *
        crossingKernel η A φ true l j u a x M)) = monomialAt η A l 2 * qBracket φ (x + 1) *
          (qBracket φ (j + 1 - M) * crossingKernel η A φ true l j u a x M) by ring,
      crossingKernel_lower_over,
      show ∀ (m m' : R), m * qBracket φ (x + 1) * (m' * (qBracket φ (j + 1 - a) *
        crossingKernel η A φ true l (j + 1) u a x M)) = m * m' * (qBracket φ (x + 1) *
          qBracket φ (j + 1 - a) * crossingKernel η A φ true l (j + 1) u a x M) from
        fun m m' => by ring,
      crossingKernel_transfer_under _ _ _ _ _ _ _ (by omega : x < l), monomialAt_mul,
      monomialAt_mul_assoc]
    simp only [cond_true]
    push_cast
    ring_nf

/-- `fusionPlus` commutes with a crossing over a strand of any colour `l`. -/
theorem pairOver_fusionPlus (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (pos : Bool)
    (j l u a b x M : ℕ) (ha : a ≤ j) (hb : b ≤ 1) (hx : x ≤ l) (hM : M ≤ j + 1) :
    (∑ a' ∈ range (j + 1), ∑ b' ∈ range 2,
      pairOver η A φ pos j l u a b x a' b' * fusionPlus η A φ j a' b' M) =
      ∑ M' ∈ range (j + 2), fusionPlus η A φ j a b M' *
        crossingKernel η A φ pos l (j + 1) u M' x M := by
  rw [sum_fusionPlus j M hM, sum_fusionPlus_apply j a b ha hb]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · rw [pairOver_up, zero_mul, add_zero, pairOver_same _ zero_le_one, fusionPlus, if_pos rfl,
      if_pos rfl, mul_assoc, mul_comm (crossingKernel η A φ pos l j u a x M),
      crossingKernel_lower_over, monomialAt_mul_assoc]
    simp only [Nat.add_zero]
    by_cases hC : u + a = x + M
    · cases pos <;> simp <;> ring_nf <;> simp [monomialAt_zero]
    · rw [crossingKernel_eq_zero _ (by omega)]
      ring
  · rw [mul_comm (pairOver η A φ pos j l u a 1 x M 0), qBracket_mul_pairOver_down _ _ _ _ _ _ _ hx,
      pairOver_same _ le_rfl, fusionPlus, if_pos rfl, if_neg one_ne_zero]
    rcases M with _ | M
    · rw [qBracket_zero]
      by_cases hC : u + (a + 1) = x
      · rw [show x - u = a + 1 by omega]
        push_cast
        ring_nf
      · rw [crossingKernel_eq_zero (j := j + 1) _ (by omega)]
        ring
    rw [Nat.add_sub_cancel, crossingKernel_lower_over_both pos l j u a x M, monomialAt_mul_assoc]
    by_cases hC : u + a = x + M ∧ u ≤ x
    swap
    · rw [crossingKernel_eq_zero _ (by omega)]
      ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hC.2
    obtain rfl : a = M + k := by omega
    rw [show u + k - u = k by omega,
      show qBracket φ (M + k + 1) = qBracket φ k + monomialAt η A (-4 * (k : ℤ)) 0 *
        qBracket φ (M + 1) by rw [← qBracket_add hφ, show k + (M + 1) = M + k + 1 by omega]]
    push_cast
    rw [show -2 * ((j : ℤ) + 1 - ((M : ℤ) + k + 1)) = -2 * ((j : ℤ) - ((M : ℤ) + k)) by ring]
    have he : monomialAt η A ((cond (pos == decide False) (2 * ((cond pos (u + k) u : ℕ) : ℤ) - l)
        (l - 2 * ((cond pos (u + k) u : ℕ) : ℤ))) +
          (2 * cond pos (u : ℤ) ((l : ℤ) - ((u : ℤ) + k)) - l)) 0 *
          monomialAt η A (-2 * ((j : ℤ) + 1 - ((M : ℤ) + 1))) 0 =
        monomialAt η A (-2 * ((j : ℤ) - ((M : ℤ) + k))) 0 * monomialAt η A (-4 * (k : ℤ)) 0 := by
      refine monomialAt_mul_eq ?_
      cases pos <;> simp <;> ring
    linear_combination qBracket φ (M + 1) *
      crossingKernel η A φ pos l (j + 1) u (M + k + 1) (u + k) (M + 1) * he

/-- `fusionMinus` commutes with a crossing over a strand of any colour `l`. -/
theorem pairOver_fusionMinus (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (pos : Bool)
    (j l u a b x M : ℕ) (ha : a ≤ j) (hb : b ≤ 1) (hx : x ≤ l) (hM : M < j) :
    (∑ a' ∈ range (j + 1), ∑ b' ∈ range 2,
      pairOver η A φ pos j l u a b x a' b' * fusionMinus η A j a' b' M) =
      ∑ M' ∈ range j, fusionMinus η A j a b M' *
        crossingKernel η A φ pos l (j - 1) u M' x M := by
  rw [sum_fusionMinus j M hM, sum_fusionMinus_apply j a b]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · rw [pairOver_up, add_zero, pairOver_same _ zero_le_one]
    rcases a with _ | a
    · rw [if_neg (by omega), crossingKernel_eq_zero (v := 0) _ (by omega)]
      ring
    rw [if_pos (by omega)]
    simp only [Nat.add_zero, Nat.add_sub_cancel]
    rw [fusionMinus, if_pos rfl, if_pos rfl, crossingKernel_lower_over_both pos l i u a x M]
    by_cases hC : u + a = x + M
    · push_cast [show (M : ℤ) = (u : ℤ) + a - x by omega]
      have he : monomialAt η A (cond (pos == decide True) (2 * ((cond pos x u : ℕ) : ℤ) - l)
          (l - 2 * ((cond pos x u : ℕ) : ℤ))) 0 *
            monomialAt η A (-2 * ((i : ℤ) + 1 - ((u : ℤ) + a - x))) 0 =
          monomialAt η A (-2 * ((i : ℤ) + 1 - a)) 0 *
            monomialAt η A (2 * cond pos (u : ℤ) ((l : ℤ) - x) - l) 0 := by
        refine monomialAt_mul_eq ?_
        cases pos <;> simp <;> ring
      linear_combination -crossingKernel η A φ pos l (i + 1) u (a + 1) x (M + 1) * he
    · rw [crossingKernel_eq_zero _ (by omega)]
      ring
  · refine (isUnit_qBracket_succ (φ := φ) (i - M)).mul_left_cancel ?_
    rw [show i - M + 1 = i + 1 - M by omega]
    have hd := qBracket_mul_pairOver_down (η := η) (A := A) (φ := φ) pos (i + 1) l u a x (M + 1) hx
    rw [show i + 1 + 1 - (M + 1) = i + 1 - M by omega] at hd
    rw [mul_add, mul_neg, ← mul_assoc, hd, pairOver_same _ le_rfl,
      crossingKernel_lower_over_both pos l (i + 1) u a x M]
    have hR : (qBracket φ (i + 1 - M) *
        if 1 ≤ a + 1 ∧ a + 1 ≤ i + 1 then fusionMinus η A (i + 1) a 1 (a + 1 - 1) *
          crossingKernel η A φ pos l i u (a + 1 - 1) x M else 0) =
        monomialAt η A (2 * cond pos ((l : ℤ) - x) u - l) 0 * (qBracket φ (i + 1 - a) *
          crossingKernel η A φ pos l (i + 1) u a x M) := by
      split_ifs with h
      · rw [Nat.add_sub_cancel, fusionMinus, if_pos rfl, if_neg one_ne_zero, one_mul,
          crossingKernel_lower_over]
      · rw [show i + 1 - a = 0 by omega, qBracket_zero]
        ring
    rw [hR, crossingKernel_lower_over_both pos l (i + 1) u a x M]
    by_cases hC : u + a = x + M ∧ u ≤ x
    swap
    · rw [crossingKernel_eq_zero _ (by omega)]
      ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hC.2
    obtain rfl : a = M + k := by omega
    rw [show u + k - u = k by omega,
      show qBracket φ (i + 1 - M) = qBracket φ (i + 1 - (M + k)) +
        monomialAt η A (-4 * ((i + 1 - (M + k) : ℕ) : ℤ)) 0 * qBracket φ k by
      rw [← qBracket_add hφ, show i + 1 - (M + k) + k = i + 1 - M by omega]]
    push_cast [Nat.cast_sub ha]
    have he : monomialAt η A (cond (pos == decide False) (2 * ((cond pos (u + k) u : ℕ) : ℤ) - l)
        (l - 2 * ((cond pos (u + k) u : ℕ) : ℤ))) 0 =
        monomialAt η A (2 * cond pos ((l : ℤ) - ((u : ℤ) + k)) u - l) 0 := by
      cases pos
      · simp
      · simp; ring_nf
    have he' : monomialAt η A (-4 * ((i : ℤ) + 1 - ((M : ℤ) + k))) 0 *
        (monomialAt η A (2 * cond pos ((l : ℤ) - ((u : ℤ) + k)) u - l) 0 *
          monomialAt η A (2 * cond pos (u : ℤ) ((l : ℤ) - ((u : ℤ) + k)) - l) 0) =
        monomialAt η A (-2 * ((i : ℤ) + 1 - ((M : ℤ) + k))) 0 *
          monomialAt η A (-2 * ((i : ℤ) + 1 - M)) 0 := by
      rw [monomialAt_mul (η := η) (A := A) (2 * _ - (l : ℤ)), zero_add]
      refine monomialAt_mul_eq ?_
      cases pos <;> simp <;> ring
    rw [he]
    linear_combination qBracket φ k *
      crossingKernel η A φ pos l (i + 1 + 1) u (M + k + 1) (u + k) (M + 1) * he'

end PD

end Diagram
