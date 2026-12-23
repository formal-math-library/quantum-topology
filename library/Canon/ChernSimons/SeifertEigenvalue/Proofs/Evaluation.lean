/-
The surgery formula of U(N) on a Seifert homology sphere as the surgery sum.
-/
import Canon.ChernSimons.SeifertEigenvalue
import Canon.ChernSimons.SeifertEigenvalue.Proofs.Contour
import Canon.ChernSimons.SeifertEigenvalue.Proofs.Chains
import Canon.ChernSimons.SeifertEigenvalue.Proofs.SurgeryValue
import Canon.Lemmas.FurtherTheory.SeifertSummand
import Mathlib.Data.ZMod.Basic

/-!
# The surgery formula is the surgery sum

For surgery data with `H = ± 1` the linking matrix of a star of chains has the determinant `± 1`,
the parities of the colours are admissible along each chain and at the centre, and the evaluation
of the chains gives the surgery sum with its constant.

## Main results

* `ChernSimons.unitaryPlumbingValue_seifertStar`
-/

noncomputable section

open Finset Canon Matrix
open WRT (chainSign)

namespace ChernSimons

open FurtherTheory.UnitaryPlumbing
open FurtherTheory (weightShift)

variable {N : ℕ}

/-- The parity of a chamber is that of `N - 1 + e`. -/
theorem even_chamberParity_sub (N : ℕ) (e : ℤ) :
    Even (chamberParity N e - ((N : ℤ) - 1 + e)) :=
  ⟨-(((N : ℤ) - 1 + e) / 2), by rw [chamberParity, Int.emod_def]; ring⟩

/-- The parities of a chain are admissible when the vector behind them solves the equations of a
characteristic vector. -/
theorem chainAdmissible_ofFn (k : ℕ) : ∀ {n : ℕ} (w d : Fin n → ℤ) (c : Fin (n + 1) → ℤ)
    {dx : ℤ}, Even (dx - ((N : ℤ) - 1 + ((k : ℤ) + 1) * c 0)) →
    (∀ i, Even (d i - ((N : ℤ) - 1 + ((k : ℤ) + 1) * c i.succ))) →
    (∀ i : Fin n, Even (w i * c i.succ + c i.castSucc +
      (if h : (i : ℕ) + 1 < n then c (Fin.succ ⟨(i : ℕ) + 1, h⟩) else 0) + w i)) →
    ChainAdmissible N (k + N) (List.ofFn fun i => (w i, d i)) dx
  | 0, _, _, _, _, _, _, _ => by simp [ChainAdmissible]
  | n + 1, w, d, c, dx, h0, hd, hc => by
    rw [List.ofFn_succ, ChainAdmissible]
    refine ⟨?_, chainAdmissible_ofFn k (fun i => w i.succ) (fun i => d i.succ) (fun i => c i.succ)
      (hd 0) (fun i => hd i.succ) fun i => ?_⟩
    · obtain ⟨u0, hu0⟩ := h0
      obtain ⟨u1, hu1⟩ := hd 0
      obtain ⟨v, hv⟩ := hc 0
      rcases n with _ | n
      · refine ⟨u0 + w 0 * u1 + (k + 1) * v + w 0 * (N - 1) + (N - 1), ?_⟩
        simp only [Fin.val_zero, zero_add, lt_irrefl, dite_false, add_zero,
          Fin.castSucc_zero] at hv
        simp only [List.ofFn_zero, headParity, Nat.cast_add]
        linear_combination hu0 + w 0 * hu1 + ((k : ℤ) + 1) * hv
      · obtain ⟨u2, hu2⟩ := hd 1
        refine ⟨u0 + w 0 * u1 + u2 + (k + 1) * v + w 0 * (N - 1) + (N - 1), ?_⟩
        simp only [Fin.val_zero, zero_add, show 1 < n + 1 + 1 by omega, dite_true,
          Fin.castSucc_zero] at hv
        simp only [List.ofFn_succ, headParity, Nat.cast_add,
          show (Fin.succ 0 : Fin (n + 1 + 1)) = 1 from rfl] at hv ⊢
        rw [show Fin.succ (⟨1, by omega⟩ : Fin (n + 1 + 1)) = (1 : Fin (n + 1 + 1)).succ from
          Fin.ext (by simp)] at hv
        linear_combination hu0 + w 0 * hu1 + hu2 + ((k : ℤ) + 1) * hv
    · have h := hc i.succ
      simp only [Fin.val_succ, add_lt_add_iff_right] at h
      exact h

variable {n : ℕ}

/-- The number `H` over the product is the sum of the quotients. -/
theorem seifertH_div_eq_sum (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ j, p j ≠ 0) :
    (seifertH p q : ℚ) / (∏ m, p m : ℕ) = ∑ j, (q j : ℚ) / p j := by
  rw [seifertH, Int.cast_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have hd : p j ∣ ∏ m, p m := dvd_prod_of_mem p (mem_univ j)
  have hP : ((∏ m, p m : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hd (Nat.cast_ne_zero.2 (hp j))]
  field_simp

variable (a : Fin n → List ℤ)

/-- A square root of unity is odd. -/
theorem intCast_zmod_two_eq_one {x : ℤ} (h : x ^ 2 = 1) : (x : ZMod 2) = 1 := by
  rcases sq_eq_one_iff.1 h with rfl | rfl <;> decide

/-- An even number vanishes mod `2`. -/
theorem intCast_zmod_two_eq_zero {x : ℤ} (h : Even x) : (x : ZMod 2) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).2 (by exact_mod_cast even_iff_two_dvd.1 h)

open Classical in
/-- The sum of the summand over the regular weights of a period, at the shift of `c`. -/
def regularWeightSum (N k : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ) (c : ℤ) : ℂ :=
  ∑ m ∈ univ.filter fun m : Fin N → Fin ((k + N) * ∏ j, p j) =>
      ∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ ((m i : ℕ) : ℤ) - ((m j : ℕ) : ℤ),
    seifertSurgerySummand k p q fun i => ((m i : ℕ) : ℂ) + (weightShift N k c : ℂ) / 2

open Classical in
/-- The page's constants and summand, in terms of the normalised summand. -/
theorem seifertSurgeryPrefactor_mul_sum {K : ℕ} (hn : n = K + 2) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (k : ℕ) :
    seifertSurgeryPrefactor N k p q * (2 * Real.pi * Complex.I / ((k + N : ℕ) : ℂ)) ^ N *
        (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        regularWeightSum N k p q (∏ m, p m : ℕ) =
      Complex.exp (Real.pi * Complex.I * ((seifertH p q).sign : ℂ) * (N : ℂ) ^ 2 / 4) *
          Complex.exp (2 * Real.pi * Complex.I / ((k + N : ℕ) : ℂ) *
            (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) /
        ((N.factorial : ℂ) * ((k + N : ℕ) : ℂ) ^ N *
          ((Real.sqrt ((∏ m, p m : ℕ) : ℝ) : ℂ)) ^ N) *
        ∑ r ∈ univ.filter (fun r : Fin N → Fin ((k + N) * ∏ m, p m) =>
            ∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ ((r i : ℕ) : ℤ) - ((r j : ℕ) : ℤ)),
          normalisedSummand k p (seifertH p q)
            fun i => ((r i : ℕ) : ℂ) + (weightShift N k (∏ m, p m : ℕ) : ℂ) / 2 := by
  have h := sumFactor_mul hn N (l := ((k + N : ℕ) : ℂ))
  have hI : (2 * (Real.pi : ℂ) * Complex.I) ^ N ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
  simp only [regularWeightSum, seifertSurgerySummand_eq hn, ← mul_sum, seifertSurgeryPrefactor]
  generalize (∑ r ∈ univ.filter (fun r : Fin N → Fin ((k + N) * ∏ m, p m) =>
      ∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ ((r i : ℕ) : ℤ) - ((r j : ℕ) : ℤ)),
    normalisedSummand k p (seifertH p q)
      fun i => ((r i : ℕ) : ℂ) + (weightShift N k (∏ m, p m : ℕ) : ℂ) / 2) = S
  generalize Complex.exp (Real.pi * Complex.I * ((seifertH p q).sign : ℂ) * (N : ℂ) ^ 2 / 4) = A
  generalize Complex.exp (2 * Real.pi * Complex.I / ((k + N : ℕ) : ℂ) *
    (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) = B
  rw [div_pow] at h ⊢
  generalize ((N.factorial : ℕ) : ℂ) = F
  generalize ((Real.sqrt ((∏ m, p m : ℕ) : ℝ) : ℂ)) ^ N = R
  generalize (-(-2 * Complex.I) ^ K) ^ (∑ i : Fin N, (Ioi i).card) = c at h ⊢
  generalize (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) = z at h ⊢
  generalize ((k + N : ℕ) : ℂ) ^ N = L at h ⊢
  generalize (2 * (Real.pi : ℂ) * Complex.I) ^ N = J at h hI ⊢
  simp only [div_eq_mul_inv, mul_inv] at h ⊢
  linear_combination (A * B * S * F⁻¹ * J⁻¹ * R⁻¹) * h +
    (A * B * S * F⁻¹ * L⁻¹ * R⁻¹) * mul_inv_cancel₀ hI

/-- The star of an integral homology sphere has a unimodular linking matrix. -/
theorem det_linkingMatrix_seifertStar_sq (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ j, 2 ≤ p j)
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) (hH : seifertH p q = 1 ∨ seifertH p q = -1)
    (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j)) :
    (seifertStar 0 ha).linkingMatrix.det ^ 2 = 1 := by
  set A := (seifertStar 0 ha).linkingMatrix with hA
  have hcont := fun j => (ha j).continuants (hp j) (hq j)
  have hcs := fun j => (hcont j).2.1
  have hP := fun j => (hcont j).2.2.1
  have hp0 : ∀ j, p j ≠ 0 := fun j => by have := hp j; omega
  have h := det_linkingMatrix_seifertStar a ha hcs
  have hR : ∑ j, (chainMatrix (a j) 1 0 : ℝ) / chainMatrix (a j) 0 0 =
      (seifertH p q : ℝ) / (∏ m, p m : ℕ) := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) (seifertH_div_eq_sum p q hp0)
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_sum] at h
    rw [h]
    refine sum_congr rfl fun j _ => ?_
    have hq' := (hcont j).2.2.2
    rcases lt_or_gt_of_ne (hcs j _ List.suffix_rfl) with hs | hs
    · rw [Int.sign_eq_neg_one_of_neg hs] at hq'
      rw [show chainMatrix (a j) 1 0 = -q j by omega,
        show chainMatrix (a j) 0 0 = -(p j : ℤ) by have := hP j; omega]
      push_cast
      rw [neg_div_neg_eq]
    · rw [Int.sign_eq_one_of_pos hs, one_mul] at hq'
      rw [hq', show chainMatrix (a j) 0 0 = (p j : ℤ) by have := hP j; omega]
      push_cast
      rfl
  rw [hR, ← hA] at h
  have hsq : (∏ j, (chainMatrix (a j) 0 0 : ℝ)) ^ 2 = ((∏ m, p m : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_prod, ← prod_pow, ← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [← hP j, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hH2 : (seifertH p q : ℝ) ^ 2 = 1 := by rcases hH with h | h <;> simp [h]
  have hPr : ((∏ m, p m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp0 m)
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_pow, Int.cast_one, h, mul_pow, neg_sq, div_pow, hsq, hH2]
  field_simp

open Classical in
/-- The star of an integral homology sphere has a characteristic sublink: `adj M w`, `w` the
weights, as `det M` is odd. -/
theorem exists_characteristic_seifertStar (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ j, 2 ≤ p j)
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) (hH : seifertH p q = 1 ∨ seifertH p q = -1)
    (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j)) :
    ∃ c, ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
      (seifertStar 0 ha).weight v [ZMOD 2] := by
  set A := (seifertStar 0 ha).linkingMatrix
  have hdet : A.det ^ 2 = 1 := det_linkingMatrix_seifertStar_sq a p q hp hq hH ha
  refine ⟨A.adjugate.mulVec (seifertStar 0 ha).weight, fun v => ?_⟩
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  obtain ⟨m, hm⟩ : Odd A.det := by
    rcases sq_eq_one_iff.1 hdet with h | h <;> rw [h] <;> decide
  exact (Int.modEq_iff_dvd.2 ⟨m * (seifertStar 0 ha).weight v, by rw [hm]; ring⟩).symm

/-- **The surgery formula on a star of surgery chains is the surgery sum with its constant.** -/
theorem unitaryPlumbingValue_seifertStar {K : ℕ} (hn : n = K + 2) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hp : ∀ j, 2 ≤ p j)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) (hq : ∀ j, IsCoprime (q j) (p j : ℤ))
    (hH : seifertH p q = 1 ∨ seifertH p q = -1) (k : ℕ) (hl : 0 < k + N)
    (ha : ∀ j, IsSurgeryChain (p j) (q j) (a j))
    (hdet : (seifertStar 0 ha).linkingMatrix.det ≠ 0) (c : Fin (1 + ∑ j, (a j).length) → ℤ)
    (hchar : ∀ v, (seifertStar 0 ha).linkingMatrix.mulVec c v ≡
      (seifertStar 0 ha).weight v [ZMOD 2]) :
    (unitaryVacuumEntry N k : ℂ) *
        unitaryPlumbingValue N k (seifertStar 0 ha) (seifertStar_isAcyclic 0 ha) hdet c hchar =
      seifertSurgeryPrefactor N k p q * (2 * Real.pi * Complex.I / ((k + N : ℕ) : ℂ)) ^ N *
        (Complex.I / 2) ^ (((n : ℤ) - 2) * ((N * (N - 1) / 2 : ℕ) : ℤ)) *
        regularWeightSum N k p q (∏ m, p m : ℕ) := by
  set H := seifertH p q with hHdef
  set Pr := ∏ m, p m with hPr
  set A := (seifertStar 0 ha).linkingMatrix with hA
  set d := starParity a c N k with hd
  have hcont := fun j => (ha j).continuants (hp j) (hq j)
  have hne := fun j => (hcont j).1
  have hcs := fun j => (hcont j).2.1
  have hP := fun j => (hcont j).2.2.1
  have hQ := fun j => (hcont j).2.2.2
  have hp0 : ∀ j, p j ≠ 0 := fun j => by have := hp j; omega
  have hPr0 : (Pr : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp0 m)
  have hsgn : ∀ j, (chainMatrix (a j) 0 0).sign ^ 2 = 1 := fun j => by
    rcases lt_or_gt_of_ne (hcs j _ List.suffix_rfl) with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; rfl
    · rw [Int.sign_eq_one_of_pos h]; rfl
  have hPsgn : ∀ j, chainMatrix (a j) 0 0 = (chainMatrix (a j) 0 0).sign * (p j : ℤ) := fun j => by
    rw [← hP j, Int.natCast_natAbs, Int.sign_mul_abs]
  have hQsgn : ∀ j, chainMatrix (a j) 1 0 = (chainMatrix (a j) 0 0).sign * q j := fun j => by
    rw [← hQ j, ← mul_assoc, ← sq, hsgn, one_mul]
  -- the Euler number
  have hR : ∑ j, (chainMatrix (a j) 1 0 : ℝ) / chainMatrix (a j) 0 0 = (H : ℝ) / Pr := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) (seifertH_div_eq_sum p q hp0)
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_sum] at h
    rw [hHdef, hPr, h]
    refine sum_congr rfl fun j _ => ?_
    rw [hQsgn j]
    conv_lhs => arg 2; rw [hPsgn j]
    push_cast
    exact mul_div_mul_left _ _ (Int.cast_ne_zero.2 fun h => by simpa [h] using hsgn j)
  -- the equations of the characteristic vector
  have heq : ∀ v, ∃ t, starWeight a v * c (starVertex a v) +
      (match v with
        | .inl _ => 0
        | .inr s => c (starVertex a (starParent a s))) +
      ∑ s, (if v = starParent a s then c (starVertex a (.inr s)) else 0) =
        starWeight a v + 2 * t := fun v => by
    obtain ⟨t, ht⟩ := (hchar (starVertex a v)).symm.dvd
    refine ⟨t, ?_⟩
    have h := linkingMatrix_seifertStar_mulVec a ha c v
    rw [weight_starVertex] at ht
    rw [h] at ht
    rcases v with v | v <;> linear_combination ht
  have hadm : ∀ j, ChainAdmissible N (k + N) (starChains a c N k j) (d (.inl 0)) := fun j => by
    refine chainAdmissible_ofFn k _ _
      (Fin.cons (c (starVertex a (.inl 0))) fun i => c (starVertex a (.inr ⟨j, i⟩)))
      (even_chamberParity_sub N _) (fun i => by
        rw [Fin.cons_succ]; exact even_chamberParity_sub N _) fun i => ?_
    obtain ⟨t, h⟩ := heq (.inr ⟨j, i⟩)
    rw [sum_children a (fun s => c (starVertex a (.inr s)))] at h
    simp only [starWeight] at h
    have hpar : (Fin.cons (c (starVertex a (.inl 0))) fun i => c (starVertex a (.inr ⟨j, i⟩)) :
        Fin ((a j).length + 1) → ℤ) i.castSucc = c (starVertex a (starParent a ⟨j, i⟩)) := by
      unfold starParent
      split_ifs with h0
      · rw [show i.castSucc = 0 from Fin.ext h0, Fin.cons_zero]
      · rw [show i.castSucc = Fin.succ ⟨(i : ℕ) - 1, by omega⟩ from
          Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ] at h0 ⊢; omega), Fin.cons_succ]
    simp only [Fin.cons_succ, hpar, h]
    exact ⟨(a j).get i + t, by ring⟩
  have hlen : ∀ j, 0 < (a j).length := fun j => List.length_pos_iff.2 (hne j)
  have hhead : ∀ j, headParity N (starChains a c N k j) = d (.inr ⟨j, ⟨0, hlen j⟩⟩) := fun j => by
    have h : starChains a c N k j = _ := rfl
    rcases hj : starChains a c N k j with _ | ⟨x, xs⟩
    · have := congrArg List.length hj
      simp [starChains] at this
      exact absurd this (List.length_pos_iff.1 (hlen j))
    · have := congrArg (fun l => l.head?) hj
      simp only [starChains, List.head?_cons] at this
      rw [List.head?_eq_getElem?, List.getElem?_ofFn] at this
      simp only [hlen j, dite_true, Option.some.injEq] at this
      rw [← this]
      rfl
  have hc : Even ((0 : ℤ) * (d (.inl 0) + (k + N : ℕ)) + ∑ j, headParity N (starChains a c N k j) -
      K * ((N : ℤ) - 1)) := by
    choose u hu using fun j : Fin n =>
      even_chamberParity_sub N (((k : ℤ) + 1) * c (starVertex a (.inr ⟨j, ⟨0, hlen j⟩⟩)))
    obtain ⟨t, h⟩ := heq (.inl 0)
    rw [sum_children a (fun s => c (starVertex a (.inr s)))] at h
    simp only [starWeight, zero_mul, zero_add, hlen, dite_true] at h
    refine ⟨∑ j, u j + (N - 1) + ((k : ℤ) + 1) * t, ?_⟩
    have hs : ∑ j, headParity N (starChains a c N k j) = ∑ j, (((N : ℤ) - 1) + ((k : ℤ) + 1) *
        c (starVertex a (.inr ⟨j, ⟨0, hlen j⟩⟩)) + (u j + u j)) :=
      sum_congr rfl fun j _ => by
        have := hu j
        rw [hhead j, hd, starParity]
        linarith
    have hn' : (n : ℤ) = K + 2 := by exact_mod_cast hn
    rw [hs, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ, ← mul_sum, h,
      Fintype.card_fin, nsmul_eq_mul, hn']
    ring
  -- the shift of the centre
  have hshift : d (.inl 0) = weightShift N k (∏ m, p m : ℕ) := by
    have hZ : (((N : ℤ) - 1 + ((k : ℤ) + 1) * c (starVertex a (.inl 0)) : ℤ) : ZMod 2) =
        (((N : ℤ) - 1 + ((k : ℤ) + 1) * ((∏ m, p m : ℕ) : ℤ) : ℤ) : ZMod 2) := by
      have hd0 : (d (.inl 0) : ZMod 2) =
          (((N : ℤ) - 1 + ((k : ℤ) + 1) * c (starVertex a (.inl 0)) : ℤ) : ZMod 2) := by
        rw [← sub_eq_zero, ← Int.cast_sub]
        exact intCast_zmod_two_eq_zero (even_chamberParity_sub N _)
      rw [← hd0]
      set M : ZMod 2 := (((N : ℤ) - 1 : ℤ) : ZMod 2) with hM
      set r : Fin n → ZMod 2 := fun j => (((∏ m, p m) / p j : ℕ) : ZMod 2) with hr
      set P₂ : ZMod 2 := ((Pr : ℕ) : ZMod 2) with hP₂
      have hrp : ∀ j, r j * (p j : ZMod 2) = P₂ := fun j => by
        rw [hr, hP₂, ← Nat.cast_mul, Nat.div_mul_cancel (dvd_prod_of_mem p (mem_univ j))]
      have hidem : ∀ x : ZMod 2, x * x = x := by decide
      have hPr2 : ∀ j, P₂ * r j = P₂ := fun j => by
        rw [← hrp j, mul_right_comm, hidem]
      have hI : ∀ j, (p j : ZMod 2) * (headParity N (starChains a c N k j) : ZMod 2) +
          (q j : ZMod 2) * (d (.inl 0) : ZMod 2) +
          ((k + N : ℕ) : ZMod 2) * (p j : ZMod 2) * (q j : ZMod 2) + M = 0 := fun j => by
        have h := (chainDetValue_eq (N := N) hl
          (fun t ht => hcs j t (by rwa [map_fst_starChains] at ht)) (hadm j)).1
        rw [map_fst_starChains, hPsgn j, hQsgn j] at h
        have h' := intCast_zmod_two_eq_zero h
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
          intCast_zmod_two_eq_one (hsgn j), one_mul] at h'
        rw [hM]
        exact h'
      have hHc : ∑ j, (q j : ZMod 2) * r j = 1 := by
        have : ((H : ℤ) : ZMod 2) = 1 := intCast_zmod_two_eq_one (by
          rcases hH with h | h <;> rw [h] <;> rfl)
        rw [← this, hHdef, seifertH, Int.cast_sum]
        exact sum_congr rfl fun j _ => by rw [Int.cast_mul, Int.cast_natCast]
      have hsum : P₂ * (∑ j, (headParity N (starChains a c N k j) : ZMod 2)) +
          (∑ j, (q j : ZMod 2) * r j) * (d (.inl 0) : ZMod 2) +
          ((k + N : ℕ) : ZMod 2) * (P₂ * ∑ j, (q j : ZMod 2) * r j) + M * ∑ j, r j = 0 := by
        rw [mul_sum, sum_mul, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_eq_zero fun j _ => ?_
        calc _ = r j * ((p j : ZMod 2) * (headParity N (starChains a c N k j) : ZMod 2) +
              (q j : ZMod 2) * (d (.inl 0) : ZMod 2) +
              ((k + N : ℕ) : ZMod 2) * (p j : ZMod 2) * (q j : ZMod 2) + M) := by
              have : P₂ * ((q j : ZMod 2) * r j) = r j * (p j : ZMod 2) * (q j : ZMod 2) := by
                rw [mul_left_comm, hPr2, hrp, mul_comm]
              rw [this]
              linear_combination -(headParity N (starChains a c N k j) : ZMod 2) * hrp j
          _ = 0 := by rw [hI, mul_zero]
      have hhd : ∑ j, (headParity N (starChains a c N k j) : ZMod 2) = (K : ZMod 2) * M := by
        have h := intCast_zmod_two_eq_zero hc
        rw [zero_mul, zero_add, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
          sub_eq_zero] at h
        rw [hM]
        exact h
      rw [hhd, hHc, one_mul, mul_one] at hsum
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hgoal : (d (.inl 0) : ZMod 2) = ((k + N : ℕ) : ZMod 2) * P₂ +
          M * (∑ j, r j + (n : ZMod 2) * P₂) := by
        have hn' : (n : ZMod 2) = (K : ZMod 2) + 2 := by
          simpa using congrArg (Nat.cast (R := ZMod 2)) hn
        rw [hn']
        push_cast at hsum ⊢
        linear_combination hsum - ((P₂ * ((K : ZMod 2) * M)) + ((k : ZMod 2) + N) * P₂ +
          M * (∑ j, r j) + M * P₂) * h2
      -- all the `r j` but one are `P` mod `2`
      obtain ⟨j, hj⟩ : ∃ j, r j = 1 := by
        by_contra h
        push Not at h
        have h01 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
        simp [fun j => h01 _ (h j)] at hHc
      have hother : ∀ i, i ≠ j → r i = P₂ := fun i hi => by
        obtain ⟨x, hx⟩ : p j ∣ (∏ m, p m) / p i := by
          refine Dvd.dvd.trans (dvd_prod_of_mem p (mem_erase.2 ⟨hi.symm, mem_univ j⟩)) ?_
          rw [← mul_prod_erase univ p (mem_univ i),
            Nat.mul_div_cancel_left _ (by have := hp i; omega)]
        have hpj : (p j : ZMod 2) = P₂ := by simpa [hj] using hrp j
        have hri : r i = P₂ * (x : ZMod 2) := by rw [hr, ← hpj, ← Nat.cast_mul, ← hx]
        calc r i = P₂ * r i := by rw [hri, ← mul_assoc, hidem]
          _ = P₂ := hPr2 i
      have hr' : ∑ i, r i = 1 + ((n : ZMod 2) - 1) * P₂ := by
        rw [← add_sum_erase _ _ (mem_univ j), hj,
          sum_congr rfl (fun i hi => hother i (ne_of_mem_erase hi)), sum_const,
          card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
      rw [hgoal, hr', hM, hP₂, hPr]
      push_cast
      linear_combination (((N : ZMod 2) - 1) * (n : ZMod 2) * (∏ m, (p m : ZMod 2))) * h2
    rw [hd, starParity, chamberParity, weightShift]
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).1 hZ
  have hsig : (A.map (Int.cast : ℤ → ℝ)).signature =
      ∑ j, chainSign ((starChains a c N k j).map Prod.fst) - H.sign := by
    rw [hA, signature_seifertStar a ha hcs, hR]
    simp only [map_fst_starChains]
    congr 1
    have hpos : (0 : ℝ) < Pr := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hPr0)
    rcases hH with h | h <;> rw [h]
    · rw [sign_pos (div_pos (by norm_num) hpos)]; rfl
    · rw [sign_neg (div_neg_of_neg_of_pos (by norm_num) hpos)]; rfl
  rw [unitaryPlumbingValue_seifertStar_eq_normalised a ha c hne hn hl hdet hchar, ← hA, hsig,
    normalisedStarValue_eq hl (starChains a c N k)
      (fun j t ht => hcs j t (by rwa [map_fst_starChains] at ht)) hadm hc
      (fun i j hij => by
        show IsCoprime _ _
        rw [map_fst_starChains, map_fst_starChains, Int.isCoprime_iff_gcd_eq_one, Int.gcd, hP, hP]
        exact hcop hij)
      p q (fun j => by rw [map_fst_starChains]; exact hP j)
      (fun j => by rw [map_fst_starChains]; exact hQ j) H.sign]
  -- the constants and the summands
  rw [seifertSurgeryPrefactor_mul_sum hn p q k, ← hHdef, hshift]
  have hterm : ∀ x : Fin N → ℚ, starSummand (k + N) (fun m => (p m : ℤ)) q 0 K x =
      (-1) ^ pairCount N * normalisedSummand k p H fun i => (x i : ℂ) := fun x => by
    have he : ∏ i, expPiI (-((∑ m, (q m : ℚ) / ((p m : ℤ) : ℚ) - ((0 : ℤ) : ℚ)) * x i ^ 2) /
        (k + N : ℕ)) = Complex.exp (-(Real.pi * Complex.I * (H : ℂ) * ∑ i, (x i : ℂ) ^ 2) /
          (((k + N : ℕ) : ℂ) * (Pr : ℂ))) := by
      simp only [Int.cast_natCast, ← seifertH_div_eq_sum p q hp0, Int.cast_zero, sub_zero, ← hHdef,
        ← hPr, expPiI_apply, ← Complex.exp_sum]
      congr 1
      rw [mul_sum, ← sum_neg_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [starSummand, normalisedSummand, he, ← hPr, mul_left_comm, mul_div_assoc]
    congr 1
    rw [pairCount, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    simp only [weylSineProd, ← prod_pow]
    rw [prod_comm (γ := Fin n) (t := (univ : Finset (Fin N))), ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_const, ← prod_mul_distrib, prod_comm, ← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    have hkey : ∀ e : ℂ, (-2 * Complex.I) *
        Complex.sin (Real.pi * ((x j - x i : ℚ) : ℂ) / (((k + N : ℕ) : ℂ) * e)) =
          Complex.I * (2 * Complex.sin (Real.pi * ((x i : ℂ) - x j) /
            (((k + N : ℕ) : ℂ) * e))) := fun e => by
      rw [show (Real.pi : ℂ) * ((x j - x i : ℚ) : ℂ) / (((k + N : ℕ) : ℂ) * e) =
        -((Real.pi : ℂ) * ((x i : ℂ) - x j) / (((k + N : ℕ) : ℂ) * e)) by push_cast; ring,
        Complex.sin_neg]
      ring
    simp only [hkey, Int.cast_natCast, Int.cast_one, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
    have hI : Complex.I ^ n = Complex.I ^ K * -1 := by rw [hn, pow_add, Complex.I_sq]
    rw [mul_one, mul_pow, hI, show (n : ℤ) - 2 = (K : ℤ) by omega, zpow_natCast]
    have : (Complex.I : ℂ) ^ K ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    rw [mul_assoc (Complex.I ^ K), mul_div_mul_left _ _ this]
    ring
  have hsumeq : ∑ v : Fin N → Fin ((∏ m, p m) * (k + N)) with
        (∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ (v i : ℕ) - (v j : ℕ)),
      starSummand (k + N) (fun m => (p m : ℤ)) q 0 K
        (fun i => ((v i : ℕ) : ℚ) + (weightShift N k (∏ m, p m : ℕ) : ℚ) / 2) =
      (-1) ^ pairCount N * ∑ r ∈ univ.filter (fun r : Fin N → Fin ((k + N) * ∏ m, p m) =>
          ∀ i j, i ≠ j → ¬ ((k + N : ℕ) : ℤ) ∣ ((r i : ℕ) : ℤ) - ((r j : ℕ) : ℤ)),
        normalisedSummand k p H fun i =>
          ((r i : ℕ) : ℂ) + (weightShift N k (∏ m, p m : ℕ) : ℂ) / 2 := by
    rw [mul_sum]
    refine sum_nbij' (fun v i => Fin.cast (mul_comm _ _) (v i))
      (fun r i => Fin.cast (mul_comm _ _) (r i)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro v hv; simpa using hv
    · intro v hv; simpa using hv
    · intro v _
      rw [hterm]
      congr 2
      funext i
      simp
  rw [hsumeq, ← mul_assoc]
  congr 1
  have hK2 := pairCount_mul_two N
  have hφ : (3 * (H.sign : ℚ) + ∑ m, (12 * dedekindSum (q m) (p m) - (q m : ℚ) / p m)) =
      seifertPhi p q := rfl
  have hτ : (pairPhase N * Complex.exp (Real.pi * Complex.I / 4 * N)) ^ H.sign =
      Complex.exp (Real.pi * Complex.I * (H.sign : ℂ) * (N : ℂ) ^ 2 / 4) := by
    rw [pairPhase, ← Complex.exp_add, ← Complex.exp_int_mul]
    congr 1
    linear_combination ((H.sign : ℂ) * Real.pi * Complex.I / 4) * hK2
  have hexp : expPiI (-((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 * seifertPhi p q) / (k + N : ℕ)) =
      Complex.exp (2 * Real.pi * Complex.I / ((k + N : ℕ) : ℂ) *
        (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) := by
    rw [expPiI_apply]
    congr 1
    push_cast
    ring
  have hneg : ((-1 : ℂ) ^ pairCount N) * (-1) ^ pairCount N = 1 := by
    rw [← mul_pow]; norm_num
  rw [hτ]
  simp only [Int.cast_zero, zero_add, hφ, hexp, Nat.cast_prod]
  linear_combination (Complex.exp (Real.pi * Complex.I * (H.sign : ℂ) * (N : ℂ) ^ 2 / 4) *
    Complex.exp (2 * Real.pi * Complex.I / ((k + N : ℕ) : ℂ) *
      (-((N : ℂ) * ((N : ℂ) ^ 2 - 1)) * (seifertPhi p q : ℂ) / 24)) /
    ((N.factorial : ℂ) * ((k + N : ℕ) : ℂ) ^ N *
      ((Real.sqrt (∏ m, (p m : ℝ)) : ℂ)) ^ N)) * hneg

end ChernSimons

end
