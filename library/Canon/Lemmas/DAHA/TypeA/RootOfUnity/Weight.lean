/-
The weight on the points of the finite quotient at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Points
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The weight on the admissible points

## Main definitions

* `DAHA.TypeA.pairWeight q β d`: the factor of two coordinates with difference `d`.
* `DAHA.TypeA.pointWeight q β p`: the product of the factors over the pairs `a < b`.
* `DAHA.TypeA.weightSum q v β M`: the weighted sum of the values at the admissible points.

## Main results

* `DAHA.TypeA.weightSum_demazureLusztig`, `DAHA.TypeA.weightSum_shift`: it sees `T_i` as `v` and
  `π` as `1`.
* `DAHA.TypeA.weightSum_yLaurent`: it sees `f(Y)` as its value on `1`.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} {q v : Kˣ}

/-- The factor `q^(-β d) ∏ (1 - q^(d+j))` over `-β < j ≤ β` of two coordinates. -/
def pairWeight (q : Kˣ) (β : ℕ) (d : ℤ) : K :=
  ((q ^ (-(β : ℤ) * d) : Kˣ) : K) *
    ∏ j ∈ range (2 * β), (1 - ((q ^ (d - β + 1 + j) : Kˣ) : K))

/-- The factor only depends on the residue. -/
theorem pairWeight_val [NeZero M] (hq : q ^ M = 1) (d : ℤ) :
    pairWeight q β ((d : ZMod M).val : ℤ) = pairWeight q β d := by
  have h : ∀ a : ℤ, q ^ (a * ((d : ZMod M).val : ℤ)) = q ^ (a * d) := fun a => by
    rw [mul_comm a, mul_comm a, zpow_mul, zpow_mul, zpow_natCast, pow_val_eq_zpow hq]
  have h1 : q ^ (((d : ZMod M).val : ℤ)) = q ^ d := by simpa using h 1
  simp only [pairWeight, h]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [sub_eq_add_neg, zpow_add, h1]

/-- The factor is invariant under `d ↦ -1 - d`. -/
theorem pairWeight_neg_sub_one (q : Kˣ) (β : ℕ) (d : ℤ) :
    pairWeight q β (-1 - d) = pairWeight q β d := by
  have hsum : ∀ m : ℕ, 2 * (∑ j ∈ range m, (j : ℤ)) = (m : ℤ) * (m - 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  have hneg : ∀ e : ℤ, (1 : K) - ((q ^ (-e) : Kˣ) : K) =
      -((q ^ (-e) : Kˣ) : K) * (1 - ((q ^ e : Kˣ) : K)) := fun e => by
    have : ((q ^ (-e) : Kˣ) : K) * ((q ^ e : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    linear_combination -this
  have hprod : ∏ j ∈ range (2 * β), (1 - ((q ^ (-1 - d - β + 1 + j) : Kˣ) : K)) =
      ((q ^ (-(2 * β : ℤ) * d - β) : Kˣ) : K) *
        ∏ j ∈ range (2 * β), (1 - ((q ^ (d - β + 1 + j) : Kˣ) : K)) := by
    rw [← prod_range_reflect]
    rw [prod_congr rfl (g := fun j : ℕ => -((q ^ (-(d - β + 1 + j)) : Kˣ) : K) *
        (1 - ((q ^ (d - β + 1 + j) : Kˣ) : K))) fun j hj => by
      rw [← hneg]
      congr 2
      rw [mem_range] at hj
      push_cast [Nat.cast_sub (show j ≤ 2 * β - 1 by omega),
        Nat.cast_sub (show 1 ≤ 2 * β by omega)]
      congr 1
      ring]
    have hzs : ∀ (m : ℕ) (e : ℕ → ℤ), ∏ j ∈ range m, q ^ e j = q ^ ∑ j ∈ range m, e j := by
      intro m e
      induction m with
      | zero => simp
      | succ m ih => rw [prod_range_succ, sum_range_succ, zpow_add, ih]
    rw [prod_mul_distrib, prod_neg, card_range, pow_mul, neg_one_sq, one_pow, one_mul,
      ← Units.coe_prod, hzs]
    congr 3
    have := hsum (2 * β)
    simp only [sum_neg_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul]
    push_cast at this ⊢
    nlinarith
  rw [pairWeight, pairWeight, hprod, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The balance under an exchange. -/
theorem pairWeight_balance (q : Kˣ) (β : ℕ) (d : ℤ) :
    pairWeight q β (-d) * (1 - ((q ^ (d + β) : Kˣ) : K)) =
      ((q ^ (β : ℤ) : Kˣ) : K) * (1 - ((q ^ (d - β) : Kˣ) : K)) * pairWeight q β d := by
  rcases β with _ | m
  · simp [pairWeight]
  have hr : pairWeight q (m + 1) (-d) = pairWeight q (m + 1) (d - 1) := by
    rw [← pairWeight_neg_sub_one q (m + 1) (d - 1)]
    congr 1
    ring
  have hs : ∏ j ∈ range (2 * (m + 1)), (1 - ((q ^ (d - 1 - (m + 1 : ℕ) + 1 + j) : Kˣ) : K)) *
      1 = ∏ j ∈ range (2 * (m + 1)), (1 - ((q ^ (d - 1 - (m + 1 : ℕ) + 1 + j) : Kˣ) : K)) :=
    prod_congr rfl fun _ _ => mul_one _
  set G : ℕ → K := fun j => 1 - ((q ^ (d - (m + 1 : ℕ) + j) : Kˣ) : K) with hG
  have hA : ∏ j ∈ range (2 * (m + 1)), (1 - ((q ^ (d - 1 - (m + 1 : ℕ) + 1 + j) : Kˣ) : K)) =
      ∏ j ∈ range (2 * (m + 1)), G j := prod_congr rfl fun j _ => by
    rw [hG]; congr 2; congr 1; ring
  have hB : ∏ j ∈ range (2 * (m + 1)), (1 - ((q ^ (d - (m + 1 : ℕ) + 1 + j) : Kˣ) : K)) =
      ∏ j ∈ range (2 * (m + 1)), G (j + 1) := prod_congr rfl fun j _ => by
    rw [hG]; congr 2; congr 1; push_cast; ring
  have key : (∏ j ∈ range (2 * (m + 1)), G j) * G (2 * (m + 1)) =
      G 0 * ∏ j ∈ range (2 * (m + 1)), G (j + 1) := by
    rw [← prod_range_succ, prod_range_succ', mul_comm]
  have hlast : G (2 * (m + 1)) = 1 - ((q ^ (d + (m + 1 : ℕ)) : Kˣ) : K) := by
    rw [hG]; push_cast; ring_nf
  have hfirst : G 0 = 1 - ((q ^ (d - (m + 1 : ℕ)) : Kˣ) : K) := by rw [hG]; simp
  rw [hlast, hfirst] at key
  rw [hr, pairWeight, pairWeight, hA, hB,
    show ((q ^ (-((m + 1 : ℕ) : ℤ) * (d - 1)) : Kˣ) : K) =
      ((q ^ ((m + 1 : ℕ) : ℤ) : Kˣ) : K) * ((q ^ (-((m + 1 : ℕ) : ℤ) * d) : Kˣ) : K) by
      rw [← Units.val_mul, ← zpow_add]; congr 2; ring]
  linear_combination ((q ^ ((m + 1 : ℕ) : ℤ) : Kˣ) : K) *
    ((q ^ (-((m + 1 : ℕ) : ℤ) * d) : Kˣ) : K) * key

/-- The pairs of indices `a < b`. -/
def indexPairs (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  univ.filter fun x => x.1 < x.2

/-- The weight of a tuple of residues: the product of the factors over the pairs `a < b`. -/
def pointWeight (q : Kˣ) (β : ℕ) (p : Fin (n + 1) → ZMod M) : K :=
  ∏ x ∈ indexPairs n, pairWeight q β ((p x.2 - p x.1).val : ℤ)

/-- The factor of a difference of residues. -/
theorem pairWeight_val_sub [NeZero M] (hq : q ^ M = 1) (a b : ZMod M) :
    pairWeight q β ((a - b).val : ℤ) = pairWeight q β ((a.val : ℤ) - b.val) := by
  rw [← pairWeight_val (M := M) hq ((a.val : ℤ) - b.val)]
  simp

/-- The weight is invariant under the rotation. -/
theorem pointWeight_rotatePoint [NeZero M] (hq : q ^ M = 1) (p : Fin (n + 1) → ZMod M) :
    pointWeight q β (rotatePoint p) = pointWeight q β p := by
  have hsplit : ∀ f : Fin (n + 1) × Fin (n + 1) → K, ∏ x ∈ indexPairs n, f x =
      (∏ x ∈ (indexPairs n).filter (fun x => x.2 = Fin.last n), f x) *
        ∏ x ∈ (indexPairs n).filter (fun x => ¬ x.2 = Fin.last n), f x := fun f =>
    (prod_filter_mul_prod_filter_not _ _ _).symm
  set e := finRotate (n + 1)
  rw [pointWeight, pointWeight]
  refine prod_nbij' (fun x => if x.2 = Fin.last n then (0, e x.1) else (e x.1, e x.2))
    (fun x => if x.1 = 0 then (e.symm x.2, Fin.last n) else (e.symm x.1, e.symm x.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx ⊢
    have ha : a ≠ Fin.last n := Fin.ne_last_of_lt hx
    split_ifs with hb
    · rw [Fin.lt_def, coe_finRotate_of_ne_last ha]; simp
    · rw [Fin.lt_def, coe_finRotate_of_ne_last ha, coe_finRotate_of_ne_last hb]
      exact Nat.succ_lt_succ hx
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx ⊢
    have hs : ∀ j : Fin (n + 1), j ≠ 0 → ((e.symm j : Fin (n + 1)) : ℕ) + 1 = j := fun j hj => by
      have hne : e.symm j ≠ Fin.last n := fun h => hj (by
        rw [← e.apply_symm_apply j, h, finRotate_last])
      rw [← coe_finRotate_of_ne_last hne, Equiv.apply_symm_apply]
    have hb : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hx).ne'
    have := hs b hb
    split_ifs with ha
    · rw [Fin.lt_def]; dsimp only; rw [Fin.val_last]; omega
    · have := hs a ha
      rw [Fin.lt_def] at hx ⊢
      dsimp only
      omega
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx
    have ha : a ≠ Fin.last n := Fin.ne_last_of_lt hx
    by_cases hb : b = Fin.last n
    · simp [hb]
    · have : e a ≠ 0 := fun h => ha (e.injective (h.trans finRotate_last.symm))
      simp [hb, this]
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := (lt_of_le_of_lt (Fin.zero_le a) hx).ne'
      have : e.symm b ≠ Fin.last n := fun h => hb (by
        rw [← e.apply_symm_apply b, h, finRotate_last])
      simp [ha, this]
  · rintro ⟨a, b⟩ hx
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hx
    have ha : a ≠ Fin.last n := Fin.ne_last_of_lt hx
    by_cases hb : b = Fin.last n
    · simp only [rotatePoint, if_neg ha, hb, if_pos]
      have h : p 0 - 1 - p (e a) = ((-1 - ((p (e a) - p 0).val : ℤ) : ℤ) : ZMod M) := by
        push_cast [ZMod.natCast_zmod_val]
        ring
      rw [h, pairWeight_val hq, pairWeight_neg_sub_one]
    · simp [rotatePoint, ha, hb, e]

/-- The exchange changes only the factor of the exchanged pair. -/
theorem pointWeight_swap (q : Kˣ) (p : Fin (n + 1) → ZMod M) (i : Fin n) :
    ∃ R : K, pointWeight q β p = pairWeight q β ((p i.succ - p i.castSucc).val : ℤ) * R ∧
      pointWeight q β (p ∘ Equiv.swap i.castSucc i.succ) =
        pairWeight q β ((p i.castSucc - p i.succ).val : ℤ) * R := by
  set σ := Equiv.swap i.castSucc i.succ
  have hmem : (i.castSucc, i.succ) ∈ indexPairs n := by
    simp [indexPairs]
  refine ⟨∏ x ∈ (indexPairs n).erase (i.castSucc, i.succ),
    pairWeight q β ((p x.2 - p x.1).val : ℤ), (mul_prod_erase _ _ hmem).symm, ?_⟩
  rw [pointWeight, ← mul_prod_erase _ _ hmem]
  simp only [Function.comp_apply, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 1
  refine prod_equiv (Equiv.prodCongr σ σ) (fun x => ?_) (fun x _ => rfl)
  obtain ⟨a, b⟩ := x
  simp only [indexPairs, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Prod.mk.injEq,
    Equiv.prodCongr_apply, Prod.map_apply, Fin.lt_def, σ, Equiv.swap_apply_def, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;>
    (try simp only [Fin.val_castSucc, Fin.val_succ, and_self, not_true_eq_false, false_and,
      iff_false, not_and]) <;>
    omega

open Classical in
/-- The weighted sum of the values at the admissible points. -/
def weightSum [NeZero M] (q v : Kˣ) (β : ℕ) : Laurent K n →ₗ[K] K :=
  ∑ p ∈ (univ : Finset (Fin (n + 1) → ZMod M)).filter (IsAdmissiblePoint β),
    pointWeight q β p • (evalPoint (pointCoord q v p)).toLinearMap

open Classical in
/-- The weighted sum as a sum. -/
theorem weightSum_apply [NeZero M] (f : Laurent K n) :
    weightSum (M := M) q v β f =
      ∑ p ∈ (univ : Finset (Fin (n + 1) → ZMod M)).filter (IsAdmissiblePoint β),
        pointWeight q β p * evalPoint (pointCoord q v p) f := by
  simp [weightSum]

/-- The weighted sum does not see the shift. -/
theorem weightSum_shift [NeZero M] (hq : q ^ M = 1) (f : Laurent K n) :
    weightSum (M := M) q v β (scaledShift q 1 f) = weightSum (M := M) q v β f := by
  classical
  simp only [weightSum_apply, evalPoint_shift, rotateCoord_pointCoord hq]
  refine sum_nbij' rotatePoint unrotatePoint (fun p hp => ?_) (fun p hp => ?_)
    (fun p _ => unrotatePoint_rotatePoint p) (fun p _ => rotatePoint_unrotatePoint p)
    (fun p _ => by rw [pointWeight_rotatePoint hq])
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.rotate
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.unrotate

/-- The coefficient of the exchanged value in `T_i`. -/
def swapCoeff (v : Kˣ) (x : Fin (n + 1) → Kˣ) (i : Fin n) : K :=
  ((v : K) * x i.castSucc - (↑v⁻¹ : K) * x i.succ) / ((x i.castSucc : K) - x i.succ)

/-- The weighted sum sees `T_i` as `v`. -/
theorem weightSum_demazureLusztig [NeZero M] (hβ : 0 < β) (hq : IsPrimitiveRoot q M)
    (ht : v ^ 2 = q ^ β) (i : Fin n) (f : Laurent K n) :
    weightSum (M := M) q v β (demazureLusztig v i f) =
      (v : K) * weightSum (M := M) q v β f := by
  classical
  have hq1 := hq.pow_eq_one
  set σ := Equiv.swap i.castSucc i.succ
  set S := (univ : Finset (Fin (n + 1) → ZMod M)).filter (IsAdmissiblePoint β)
  set a : (Fin (n + 1) → ZMod M) → K := fun p => swapCoeff v (pointCoord q v p) i with ha
  have hne : ∀ p ∈ S, pointCoord q v p i.castSucc ≠ pointCoord q v p i.succ := fun p hp h =>
    (mem_filter.1 hp).2.coord_ne hβ (Fin.castSucc_lt_succ (i := i)) (pointCoord_injective hq h)
  have hT : ∀ p ∈ S, evalPoint (pointCoord q v p) (demazureLusztig v i f) =
      a p * evalPoint (pointCoord q v (p ∘ σ)) f +
        ((v : K) - a p) * evalPoint (pointCoord q v p) f := fun p hp => by
    rw [evalPoint_demazureLusztig v _ i f (hne p hp)]
    have hd : ((pointCoord q v p i.castSucc : Kˣ) : K) - pointCoord q v p i.succ ≠ 0 :=
      sub_ne_zero.2 fun h => hne p hp (Units.ext h)
    simp only [ha, swapCoeff]
    rw [show pointCoord q v p ∘ σ = pointCoord q v (p ∘ σ) from rfl, sub_eq_add_neg]
    congr 1
    rw [← neg_mul]
    congr 1
    field_simp
    ring
  have hzero : ∀ p ∈ S, p ∘ σ ∉ S → a p = 0 := fun p hp hs => by
    have hg := (mem_filter.1 hp).2.gap_of_not_swap i (fun h => hs (mem_filter.2 ⟨mem_univ _, h⟩))
    have hx : pointCoord q v p i.succ = v ^ 2 * pointCoord q v p i.castSucc := by
      simp only [pointCoord]
      rw [hg, pow_val_add hq1, show q ^ ((β : ZMod M)).val = v ^ 2 by
        rw [ht, ← Int.cast_natCast, pow_val_eq_zpow hq1, zpow_natCast]]
      rw [mul_comm (q ^ _) (v ^ 2), mul_left_comm]
    simp only [ha, swapCoeff]
    rw [hx, Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc, sq, ← mul_assoc,
      Units.inv_mul, one_mul, sub_self, zero_div]
  have hbal : ∀ p ∈ S, p ∘ σ ∈ S →
      pointWeight q β (p ∘ σ) * a (p ∘ σ) = pointWeight q β p * a p := fun p hp hs => by
    obtain ⟨R, h1, h2⟩ := pointWeight_swap (β := β) q p i
    set d : ℤ := ((p i.succ).val : ℤ) - (p i.castSucc).val with hd
    rw [h1, h2, pairWeight_val_sub hq1, pairWeight_val_sub hq1, ← hd,
      show ((p i.castSucc).val : ℤ) - (p i.succ).val = -d by rw [hd]; ring]
    set X : Kˣ := pointCoord q v p i.castSucc
    set Y : Kˣ := pointCoord q v p i.succ
    have hY : (Y : K) = ((q ^ d : Kˣ) : K) * X := by
      rw [← Units.val_mul]
      simp only [X, Y, pointCoord, hd]
      congr 1
      rw [mul_left_comm, zpow_sub, zpow_natCast, zpow_natCast, inv_mul_cancel_right]
    have hva : (↑v⁻¹ : K) * ((q ^ (β : ℤ) : Kˣ) : K) = v := by
      rw [zpow_natCast, ← ht, Units.val_pow_eq_pow_val, sq, ← mul_assoc, Units.inv_mul, one_mul]
    have hne' : (X : K) - Y ≠ 0 := sub_ne_zero.2 fun h => hne p hp (Units.ext h)
    have haX : a p = ((v : K) * X - (↑v⁻¹ : K) * Y) / ((X : K) - Y) := rfl
    have haY : a (p ∘ σ) = ((v : K) * Y - (↑v⁻¹ : K) * X) / ((Y : K) - X) := by
      simp [ha, swapCoeff, pointCoord, σ, X, Y, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hb := pairWeight_balance q β d
    have hplus : ((q ^ (d + β) : Kˣ) : K) = ((q ^ d : Kˣ) : K) * ((q ^ (β : ℤ) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add]
    have hminus : ((q ^ (β : ℤ) : Kˣ) : K) * ((q ^ (d - β) : Kˣ) : K) = ((q ^ d : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [haX, haY, ← neg_sub (X : K) Y, div_neg, mul_neg, ← neg_mul, mul_div_assoc',
      mul_div_assoc', div_left_inj' hne', hY]
    rw [hplus] at hb
    linear_combination ((↑v⁻¹ : K) * X * R) * hb +
      (pairWeight q β (-d) * R * X * ((q ^ d : Kˣ) : K)) * hva -
      (pairWeight q β d * R * X * (↑v⁻¹ : K)) * hminus + (pairWeight q β d * R * X) * hva
  have key : ∑ p ∈ S, pointWeight q β p * (a p * evalPoint (pointCoord q v (p ∘ σ)) f) =
      ∑ p ∈ S, pointWeight q β p * (a p * evalPoint (pointCoord q v p) f) := by
    rw [← sum_filter_of_ne (p := fun p => p ∘ σ ∈ S) (s := S) fun p hp h => by
        by_contra hs; exact h (by rw [hzero p hp hs, zero_mul, mul_zero]),
      ← sum_filter_of_ne (p := fun p => p ∘ σ ∈ S) (s := S)
        (f := fun p => pointWeight q β p * (a p * evalPoint (pointCoord q v p) f)) fun p hp h => by
        by_contra hs; exact h (by rw [hzero p hp hs, zero_mul, mul_zero])]
    have hinv : ∀ p : Fin (n + 1) → ZMod M, (p ∘ σ) ∘ σ = p := fun p => funext fun j =>
      congrArg p (Equiv.swap_apply_self _ _ j)
    refine sum_nbij' (fun p => p ∘ σ) (fun p => p ∘ σ) (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => hinv p) (fun p _ => hinv p) (fun p hp => ?_)
    · rw [mem_filter] at hp ⊢
      exact ⟨hp.2, by rw [hinv]; exact hp.1⟩
    · rw [mem_filter] at hp ⊢
      exact ⟨hp.2, by rw [hinv]; exact hp.1⟩
    · rw [mem_filter] at hp
      rw [← mul_assoc, ← mul_assoc, hbal p hp.1 hp.2]
  rw [weightSum_apply, weightSum_apply, mul_sum,
    sum_congr rfl fun p hp => by rw [hT p hp, mul_add], sum_add_distrib, key,
    ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

/-- The weighted sum sees a symmetric function of the `Y` as its value at `t^(-ρ)`. -/
theorem weightSum_yLaurent [NeZero M] (hβ : 0 < β) (hq : IsPrimitiveRoot q M)
    (ht : v ^ 2 = q ^ β) (b : Laurent K n) :
    ∃ c : K, scaledRep n q 1 v (yLaurent b) 1 = c • (1 : Laurent K n) ∧
      ∀ g, weightSum (M := M) q v β (scaledRep n q 1 v (yLaurent b) g) =
        c * weightSum (M := M) q v β g := by
  let ρ := scaledRep n q 1 v
  let P : ScaledAlgebra n q 1 v → Prop := fun H => ∃ c : K, ρ H 1 = c • (1 : Laurent K n) ∧
    ∀ g, weightSum (M := M) q v β (ρ H g) = c * weightSum (M := M) q v β g
  obtain ⟨-, hup, hut⟩ := polynomialRep_units n q 1 v
  have hmul : ∀ H H', P H → P H' → P (H * H') := by
    rintro H H' ⟨c, h1, h2⟩ ⟨c', h1', h2'⟩
    refine ⟨c * c', ?_, fun g => ?_⟩
    · rw [map_mul, Module.End.mul_apply, h1', map_smul, h1, smul_smul, mul_comm]
    · rw [map_mul, Module.End.mul_apply, h2, h2', mul_assoc]
  let G : Subgroup (ScaledAlgebra n q 1 v)ˣ :=
    { carrier := {u | P u}
      one_mem' := ⟨1, by simp [ρ], fun g => by simp [ρ]⟩
      mul_mem' := fun {a b} ha hb => by simpa using hmul _ _ ha hb
      inv_mem' := fun {u} hu => by
        obtain ⟨c, h1, h2⟩ := hu
        have hinv : ∀ f, ρ ((u⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
            (ρ (u : ScaledAlgebra n q 1 v) f) = f := fun f => by
          rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
        have hc : c ≠ 0 := fun hc => one_ne_zero (α := Laurent K n) (by
          rw [← hinv 1, h1, hc, zero_smul, map_zero])
        refine ⟨c⁻¹, ?_, fun g => ?_⟩
        · conv_rhs => rw [← hinv (c⁻¹ • (1 : Laurent K n))]
          rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
        · conv_rhs => rw [show g = ρ (u : ScaledAlgebra n q 1 v)
            (ρ ((u⁻¹ : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g) by
              rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one,
                Module.End.one_apply]]
          rw [h2, inv_mul_cancel_left₀ hc] }
  have ht' : ∀ i, tUnit i ∈ G := fun i => by
    by_cases hi : i < n
    · have h : ∀ g, ρ ((tUnit i : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g =
          demazureLusztig v ⟨i, hi⟩ g := fun g =>
        (LinearMap.congr_fun (congrArg Units.val (hut i)) g).trans (heckeUnit_apply v hi g)
      exact ⟨v, by rw [h, demazureLusztig_apply_one],
        fun g => by rw [h, weightSum_demazureLusztig hβ hq ht]⟩
    · simp only [tUnit, dif_neg hi, G.one_mem]
  have hp : piUnit ∈ G := by
    have h : ∀ g, ρ ((piUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) g = scaledShift q 1 g := fun g =>
      (LinearMap.congr_fun (congrArg Units.val hup) g).trans (shiftUnit_apply q 1 g)
    exact ⟨1, by rw [h, map_one, one_smul],
      fun g => by rw [h, weightSum_shift hq.pow_eq_one, one_mul]⟩
  have hy : ∀ j, (y j : (ScaledAlgebra n q 1 v)ˣ) ∈ G := by
    intro j
    induction j with
    | zero =>
      refine G.mul_mem hp ?_
      have : ∀ m, Words.down (tUnit (n := n) (q := q) (e := 1) (v := v)) m ∈ G := fun m => by
        induction m with
        | zero => exact G.one_mem
        | succ m ih => exact G.mul_mem (ht' m) ih
      exact this n
    | succ j ih => exact G.mul_mem (G.mul_mem (G.inv_mem (ht' j)) ih) (G.inv_mem (ht' j))
  change P (yLaurent b)
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [ρ], fun g => by simp [ρ]⟩
  | add f g hf hg =>
    obtain ⟨c, h1, h2⟩ := hf
    obtain ⟨c', h1', h2'⟩ := hg
    exact ⟨c + c', by simp [ρ] at h1 h1' ⊢; rw [h1, h1', add_smul],
      fun x => by simp [ρ] at h2 h2' ⊢; rw [h2, h2', add_mul]⟩
  | single a r =>
    rw [show (AddMonoidAlgebra.single a r : Laurent K n) = r • mon a by
      simp [mon, AddMonoidAlgebra.smul_single]]
    suffices hm : P (yLaurent (mon a : Laurent K n)) by
      obtain ⟨c, h1, h2⟩ := hm
      exact ⟨r * c, by simp [ρ] at h1 ⊢; rw [h1, smul_smul],
        fun x => by simp [ρ] at h2 ⊢; rw [h2, mul_assoc]⟩
    let H : AddSubgroup (Exponent n) :=
      { carrier := {a | ∃ u ∈ G, (yLaurent (mon a) : ScaledAlgebra n q 1 v) = (u : ScaledAlgebra n q 1 v)}
        zero_mem' := ⟨1, G.one_mem, by rw [mon_zero, map_one, Units.val_one]⟩
        add_mem' := fun {a b} ha hb => by
          obtain ⟨u, hu, h⟩ := ha
          obtain ⟨u', hu', h'⟩ := hb
          exact ⟨u * u', G.mul_mem hu hu', by rw [← mon_mul, map_mul, h, h', Units.val_mul]⟩
        neg_mem' := fun {a} ha => by
          obtain ⟨u, hu, h⟩ := ha
          refine ⟨u⁻¹, G.inv_mem hu,
            left_inv_eq_right_inv (a := (u : ScaledAlgebra n q 1 v)) ?_ (Units.mul_inv u)⟩
          rw [← h, ← map_mul, mon_mul, neg_add_cancel, mon_zero, map_one] }
    have ha : a ∈ H := by
      rw [show a = ∑ j, a j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
      exact AddSubgroup.sum_mem _ fun j _ =>
        AddSubgroup.zsmul_mem _ (show eps j ∈ H from ⟨y j, hy j, yLaurent_mon_eps j⟩) _
    obtain ⟨u, hu, h⟩ := ha
    rw [h]
    exact hu

end DAHA.TypeA

end
