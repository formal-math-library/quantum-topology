/-
The Casimir inequality of affine `sl_N`.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Weights

/-!
# The Casimir inequality

If `l` and `l - β` are integrable weights of level `K` of affine `sl_N` and `(β, d)` is low, that
is a non-negative combination of positive affine roots, then the energy `d` accounts for the
difference of their Casimirs only if `β = 0` and `d = 0`.  This is Kac's inequality behind the
irreducibility of integrable highest weight modules.

## Main results

* `LieAlgebra.AffineLaurent.sum_mul_eq_sum_partial`: summation by parts.
* `LieAlgebra.AffineLaurent.eq_zero_of_casimir_eq`.
-/

noncomputable section

open Finset

namespace LieAlgebra.AffineLaurent

/-- Summation by parts. -/
theorem sum_mul_eq_sum_partial {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (f g : Fin (m + 1) → R), ∑ i, f i * g i =
      ∑ i : Fin m, (∑ k, if k ≤ i.castSucc then f k else 0) * (g i.castSucc - g i.succ) +
        (∑ k, f k) * g (Fin.last m)
  | 0, f, g => by simp
  | m + 1, f, g => by
    rw [Fin.sum_univ_castSucc, sum_mul_eq_sum_partial (fun i => f i.castSucc)
      (fun i => g i.castSucc), Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) => (∑ k, _) * _),
      Fin.sum_univ_castSucc (f := f)]
    simp only [Fin.sum_univ_castSucc (n := m + 1), Fin.castSucc_le_castSucc_iff,
      Fin.succ_castSucc, Fin.succ_last, (Fin.castSucc_lt_last _).not_ge, if_false, add_zero]
    rw [show ∑ k : Fin (m + 1), (if k ≤ Fin.last m then f k.castSucc else 0) =
      ∑ k : Fin (m + 1), f k.castSucc from sum_congr rfl fun k _ => if_pos (Fin.le_last k)]
    ring

/-- The sum of the successive differences. -/
theorem sum_sub_succ {R : Type*} [CommRing R] {m : ℕ} (g : Fin (m + 1) → R) :
    ∑ i : Fin m, (g i.castSucc - g i.succ) = g 0 - g (Fin.last m) := by
  have h := sum_mul_eq_sum_partial (Pi.single 0 1) g
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    ← ite_and] at h
  rw [h, eq_sub_iff_add_eq]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [sum_eq_single 0 (fun k _ hk => if_neg fun e => hk e.2) (by simp), if_pos ⟨Fin.zero_le _, rfl⟩,
    one_mul]

/-- The Casimir of a weight, with the positive roots summed. -/
theorem casimir_eq_sum {N : ℕ} (l : Fin N → ℂ) :
    ∑ i, (l i ^ 2 + ∑ j ∈ univ.filter (i < ·), (l i - l j)) =
      ∑ i, (l i ^ 2 + ((N : ℂ) - 1 - 2 * (i : ℕ)) * l i) := by
  have h : ∑ i, ∑ j ∈ univ.filter (i < ·), l j = ∑ j, ∑ _i ∈ Finset.Iio j, l j :=
    sum_comm' (by simp)
  simp only [sum_add_distrib, sum_sub_distrib, h]
  simp only [sum_const, filter_lt_eq_Ioi, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (by omega : (i : ℕ) ≤ N - 1), Nat.cast_sub (i.pos : 1 ≤ N), Nat.cast_one]
  ring

variable {n : ℕ}

/-- **The Casimir inequality of affine `sl_N`.** -/
theorem eq_zero_of_casimir_eq {K : ℕ} {l : Fin (n + 2) → ℂ} {p : Weight n} (hp : p.IsLow)
    {a a' : Fin (n + 1) → ℕ} {q q' : ℕ} (ha : ∀ i, l i.castSucc - l i.succ = a i)
    (ha' : ∀ i, (l i.castSucc - p.1 i.castSucc) - (l i.succ - p.1 i.succ) = a' i)
    (hq : (K : ℂ) + l (Fin.last _) - l 0 = q)
    (hq' : (K : ℂ) + (l (Fin.last _) - p.1 (Fin.last _)) - (l 0 - p.1 0) = q')
    (hcas : ∑ i, ((l i - p.1 i) ^ 2 + ∑ j ∈ univ.filter (i < ·), ((l i - p.1 i) - (l j - p.1 j))) =
      ∑ i, (l i ^ 2 + ∑ j ∈ univ.filter (i < ·), (l i - l j)) +
        2 * ((K : ℂ) + (n + 2 : ℕ)) * p.2) : p = 0 := by
  obtain ⟨β, d⟩ := p
  obtain ⟨hsum, hd, hpart⟩ := hp
  dsimp only at *
  set P : Fin (n + 1) → ℤ := fun i => ∑ k ∈ Iic i.castSucc, β k
  have hP : ∀ i, 0 ≤ P i + d := fun i => hpart _
  have hA : (∑ i, (a i : ℤ)) + q = K := by
    have h := sum_sub_succ (fun i => l i)
    rw [sum_congr rfl fun i _ => ha i] at h
    have : ((∑ i, (a i : ℤ) + q : ℤ) : ℂ) = ((K : ℤ) : ℂ) := by
      push_cast; rw [h, ← hq]; ring
    exact_mod_cast this
  have hA' : (∑ i, (a' i : ℤ)) + q' = K := by
    have h := sum_sub_succ (fun i => l i - (β i : ℂ))
    rw [sum_congr rfl fun i _ => ha' i] at h
    have : ((∑ i, (a' i : ℤ) + q' : ℤ) : ℂ) = ((K : ℤ) : ℂ) := by
      push_cast; rw [h, ← hq']; ring
    exact_mod_cast this
  have hmain : ∑ i, P i * ((a i : ℤ) + a' i + 2) + 2 * ((K : ℤ) + (n + 2)) * d = 0 := by
    have h := sum_mul_eq_sum_partial (fun k => (β k : ℂ))
      (fun k => 2 * l k - β k + (((n + 2 : ℕ) : ℂ) - 1 - 2 * (k : ℕ)))
    have hβ : (∑ k, (β k : ℂ)) = 0 := by exact_mod_cast hsum
    rw [hβ, zero_mul, add_zero] at h
    have hPD : ∀ i : Fin (n + 1),
        (∑ k, if k ≤ i.castSucc then (β k : ℂ) else 0) *
          ((2 * l i.castSucc - β i.castSucc + (((n + 2 : ℕ) : ℂ) - 1 - 2 * (i.castSucc : ℕ))) -
            (2 * l i.succ - β i.succ + (((n + 2 : ℕ) : ℂ) - 1 - 2 * (i.succ : ℕ)))) =
          ((P i * ((a i : ℤ) + a' i + 2) : ℤ) : ℂ) := fun i => by
      rw [← sum_filter, filter_ge_eq_Iic]
      simp only [P, Int.cast_mul, Int.cast_sum, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
        ← ha i, ← ha' i, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [sum_congr rfl fun i _ => hPD i] at h
    rw [casimir_eq_sum, casimir_eq_sum] at hcas
    have hdiff : ∑ i, (l i ^ 2 + (((n + 2 : ℕ) : ℂ) - 1 - 2 * (i : ℕ)) * l i) -
        ∑ i, ((l i - β i) ^ 2 + (((n + 2 : ℕ) : ℂ) - 1 - 2 * (i : ℕ)) * (l i - β i)) =
        ∑ k, (β k : ℂ) * (2 * l k - β k + (((n + 2 : ℕ) : ℂ) - 1 - 2 * (k : ℕ))) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h] at hdiff
    have : ((∑ i, P i * ((a i : ℤ) + a' i + 2) + 2 * ((K : ℤ) + (n + 2)) * d : ℤ) : ℂ) = 0 := by
      rw [Int.cast_add, Int.cast_sum]
      push_cast at hdiff hcas ⊢
      linear_combination -hdiff - hcas
    exact_mod_cast this
  have hrw : ∑ i, (P i + d) * ((a i : ℤ) + a' i + 2) + d * ((q : ℤ) + q' + 2) = 0 := by
    rw [← hmain]
    simp only [add_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linear_combination d * hA + d * hA'
  have hnn : ∀ i ∈ univ, 0 ≤ (P i + d) * ((a i : ℤ) + a' i + 2) :=
    fun i _ => mul_nonneg (hP i) (by positivity)
  have hd0 : d = 0 := by
    have := sum_nonneg hnn
    nlinarith
  have hP0 : ∀ i, P i = 0 := fun i => by
    rw [hd0, zero_mul, add_zero] at hrw
    have := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg (by simpa [hd0] using hnn)).1 hrw i
      (mem_univ i))).resolve_right (by omega)
    omega
  have hall : ∀ k : Fin (n + 2), ∑ j ∈ Iic k, β j = 0 := fun k => by
    induction k using Fin.lastCases with
    | last =>
      rw [show Iic (Fin.last (n + 1)) = univ from eq_univ_of_forall fun j => mem_Iic.2 (Fin.le_last j),
        hsum]
    | cast i => exact hP0 i
  refine Prod.ext (funext fun k => ?_) hd0
  induction k using Fin.induction with
  | zero => simpa [show Iic (0 : Fin (n + 2)) = {0} from Finset.ext fun j => by simp] using hall 0
  | succ i _ =>
    have h := hall i.succ
    rw [show Iic i.succ = insert i.succ (Iic i.castSucc) from Finset.ext fun j => by
        simp [Fin.le_iff_val_le_val, Fin.ext_iff]; omega,
      sum_insert (by simp [Fin.le_iff_val_le_val]), hall, add_zero] at h
    exact h

end LieAlgebra.AffineLaurent
