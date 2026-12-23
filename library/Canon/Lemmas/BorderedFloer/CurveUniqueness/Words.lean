/-
The band structure of the type D structure of a family of decorated cyclic words.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Bands
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Bands of words

The type D structure of reduced cyclic words with local systems is a band structure: a letter gives
a crossing with one end in the square that it leaves and one in the square that it enters.  The
route of an end reads the word forwards or backwards, and one turn around a word is its local
system.

## Main definitions

* `BorderedFloer.CurveUniqueness.wordBands`: the band structure of a family of words.
* `BorderedFloer.CurveUniqueness.IsSimpleFamily`: no word is periodic, none is repeated.

## Main statements

* `BorderedFloer.CurveUniqueness.isSeparated_wordBands`: simple families give separated bands.
* `BorderedFloer.CurveUniqueness.exists_equiv_of_isHomotopyEquivalent`: the type D structure
  determines a simple family of words with its local systems.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open TorusAlgebra CurveClassification

/-- The side on which a step with the direction `d` arrives in the square that it enters. -/
def inSide (d : ZMod 4) : Fin 4 := (d + 3 : ZMod 4)

/-- The side on which a step with the direction `d` leaves the square before. -/
def outSide (d : ZMod 4) : Fin 4 := (d + 1 : ZMod 4)

/-- The matrix on the arc that follows the letter `i`: the local system on the last one. -/
def arcMatrix {k n : ℕ} (Φ : GL (Fin n) (ZMod 2)) (i : Fin (k + 1)) : GL (Fin n) (ZMod 2) :=
  if i = Fin.last k then Φ else 1

/-- The Reeb element of a run of corners is a matrix unit. -/
theorem coe_ρ_cornerLabels {a b : Fin 4} (h : a < b) (k l : Fin 4) :
    (ρ (cornerLabels a.val b.val)).1 k l = if k = a ∧ l = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h (by decide)
      | (fin_cases k <;> fin_cases l <;> rfl)

/-- The entries of the matrix of a reduced word. -/
theorem coe_wordArrows {k n : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w)
    (Φ : GL (Fin n) (ZMod 2)) (x y : Fin (k + 1) × Fin n) (a b : Fin 4) :
    (wordArrows w Φ x y).1 a b = ∑ i : Fin (k + 1),
      ((if x.1 = i ∧ y.1 = i + 1 ∧ a = inSide (w i) ∧ b = outSide (w (i + 1)) ∧ a < b then
          (arcMatrix Φ i).1 y.2 x.2 else 0) +
        (if x.1 = i + 1 ∧ y.1 = i ∧ a = outSide (w (i + 1)) ∧ b = inSide (w i) ∧ a < b then
          ((arcMatrix Φ i)⁻¹).1 y.2 x.2 else 0)) := by
  simp only [wordArrows, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hne : inSide (w i) ≠ outSide (w (i + 1)) := by
    intro h
    have key : ∀ p q : ZMod 4, inSide p = outSide q → q = p + 2 := by decide
    exact hw i (key _ _ h)
  have hA : (if i = Fin.last k then (Φ : Matrix (Fin n) (Fin n) (ZMod 2)) else 1) =
      (arcMatrix Φ i).1 := by unfold arcMatrix; split_ifs <;> rfl
  have hA' : (if i = Fin.last k then ((Φ⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2))
      else 1) = ((arcMatrix Φ i)⁻¹).1 := by unfold arcMatrix; split_ifs <;> simp
  have hv : (w i + 3).val = (inSide (w i)).val := rfl
  have hv' : (w (i + 1) + 1).val = (outSide (w (i + 1))).val := rfl
  rw [hA, hA', hv, hv']
  by_cases hlt : inSide (w i) < outSide (w (i + 1))
  · have h2 : ¬ (x.1 = i + 1 ∧ y.1 = i ∧ a = outSide (w (i + 1)) ∧ b = inSide (w i) ∧ a < b) := by
      rintro ⟨-, -, rfl, rfl, h⟩
      exact h.not_gt hlt
    rw [if_pos (Fin.lt_def.1 hlt), if_neg h2, add_zero]
    rcases hbit ((arcMatrix Φ i).1 y.2 x.2) with h | h
    · simp [h]
    · rw [h]
      by_cases hc : x.1 = i ∧ y.1 = i + 1
      · rw [if_pos ⟨hc.1, hc.2, rfl⟩, coe_ρ_cornerLabels hlt]
        exact if_congr ⟨fun e => ⟨hc.1, hc.2, e.1, e.2, e.1 ▸ e.2 ▸ hlt⟩,
          fun e => ⟨e.2.2.1, e.2.2.2.1⟩⟩ rfl rfl
      · rw [if_neg fun e => hc ⟨e.1, e.2.1⟩, if_neg fun e => hc ⟨e.1, e.2.1⟩]
        rfl
  · have hgt : outSide (w (i + 1)) < inSide (w i) := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    have h1 : ¬ (x.1 = i ∧ y.1 = i + 1 ∧ a = inSide (w i) ∧ b = outSide (w (i + 1)) ∧ a < b) := by
      rintro ⟨-, -, rfl, rfl, h⟩
      exact hlt h
    rw [if_neg (fun h => hlt (Fin.lt_def.2 h)), if_neg h1, zero_add]
    rcases hbit (((arcMatrix Φ i)⁻¹).1 y.2 x.2) with h | h
    · simp [h]
    · rw [h]
      by_cases hc : x.1 = i + 1 ∧ y.1 = i
      · rw [if_pos ⟨hc.1, hc.2, rfl⟩, coe_ρ_cornerLabels hgt]
        exact if_congr ⟨fun e => ⟨hc.1, hc.2, e.1, e.2, e.1 ▸ e.2 ▸ hgt⟩,
          fun e => ⟨e.2.2.1, e.2.2.2.1⟩⟩ rfl rfl
      · rw [if_neg fun e => hc ⟨e.1, e.2.1⟩, if_neg fun e => hc ⟨e.1, e.2.1⟩]
        rfl

variable {r : ℕ} {k rk : Fin r → ℕ}

/-- An end of a letter: `true` in the square that it enters. -/
abbrev LetterEnd (k : Fin r → ℕ) : Type := ((c : Fin r) × Fin (k c + 1)) × Bool

/-- The arc at the end of a letter goes to the neighbouring letter. -/
def letterLink (e : LetterEnd k) : LetterEnd k :=
  if e.2 then (⟨e.1.1, e.1.2 + 1⟩, false) else (⟨e.1.1, e.1.2 - 1⟩, true)

/-- The matrix along the arc at an end. -/
def endMatrix (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (e : LetterEnd k) :
    GL (Fin (rk e.1.1)) (ZMod 2) :=
  if e.2 then arcMatrix (Φ e.1.1) e.1.2 else (arcMatrix (Φ e.1.1) (e.1.2 - 1))⁻¹

/-- The linear map along an arc between the ends of letters. -/
def endMap (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (e e' : LetterEnd k) :
    (Fin (rk e.1.1) → ZMod 2) →ₗ[ZMod 2] (Fin (rk e'.1.1) → ZMod 2) :=
  if h : e.1.1 = e'.1.1 then
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.cast (congrArg rk h.symm))).comp
      (Matrix.mulVecLin (endMatrix Φ e).1)
  else 0

/-- Between ends of one word the linear map along an arc is the multiplication by its matrix. -/
theorem endMap_apply (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (c : Fin r) (i i' : Fin (k c + 1))
    (b b' : Bool) (u : Fin (rk c) → ZMod 2) :
    endMap Φ (⟨c, i⟩, b) (⟨c, i'⟩, b') u = (endMatrix Φ (⟨c, i⟩, b)).1.mulVec u := by
  funext q
  simp [endMap, LinearMap.funLeft]

/-- The band structure of a type D structure made from reduced words with local systems. -/
def wordBands (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
    (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2))
    (N : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))))
    (hidem : ∀ x, N.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1)
    (hδ : N.δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c)) : Bands N where
  Crossing := (c : Fin r) × Fin (k c + 1)
  dim x := rk x.1
  gen :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  side e := if e.2 then inSide (w e.1.1 e.1.2) else outSide (w e.1.1 e.1.2)
  side_not := by
    rintro ⟨c, i⟩ b
    cases b <;>
    · simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      generalize w c i = d
      revert d
      decide
  idem_gen := by
    rintro ⟨c, i⟩ p
    refine (hidem _).trans ?_
    simp only [Bool.false_eq_true, if_false, Equiv.coe_fn_mk]
    generalize w c i = d
    revert d
    decide
  link := letterLink
  link_link := by
    rintro ⟨⟨c, i⟩, b⟩
    cases b
    · show ((⟨c, i - 1 + 1⟩ : (c : Fin r) × Fin (k c + 1)), false) = (⟨c, i⟩, false)
      rw [sub_add_cancel]
    · show ((⟨c, i + 1 - 1⟩ : (c : Fin r) × Fin (k c + 1)), true) = (⟨c, i⟩, true)
      rw [add_sub_cancel_right]
  side_link_ne := by
    rintro ⟨⟨c, i⟩, b⟩
    have key : ∀ p q : ZMod 4, q ≠ p + 2 → inSide p ≠ outSide q := by decide
    cases b
    · show inSide (w c (i - 1)) ≠ outSide (w c i)
      have h := hw c (i - 1)
      rw [sub_add_cancel] at h
      exact key _ _ h
    · show outSide (w c (i + 1)) ≠ inSide (w c i)
      exact (key _ _ (hw c i)).symm
  transport := endMap Φ
  transport_transport := by
    rintro ⟨⟨c, i⟩, b⟩ e' rfl u
    cases b
    · show endMap Φ (⟨c, i - 1⟩, true) (⟨c, i⟩, false)
        (endMap Φ (⟨c, i⟩, false) (⟨c, i - 1⟩, true) u) = u
      rw [endMap_apply, endMap_apply, Matrix.mulVec_mulVec]
      simp [endMatrix]
    · show endMap Φ (⟨c, i + 1⟩, false) (⟨c, i⟩, true)
        (endMap Φ (⟨c, i⟩, true) (⟨c, i + 1⟩, false) u) = u
      rw [endMap_apply, endMap_apply, Matrix.mulVec_mulVec]
      simp only [endMatrix, Bool.false_eq_true, if_false, if_true, add_sub_cancel_right]
      simp
  push_gen := by
    rintro v ⟨⟨c, i⟩, b⟩
    funext q
    simp only [push, hδ, Equiv.coe_fn_mk, Fintype.sum_sigma, Fintype.sum_prod_type]
    have hsum : ∀ a : Fin 4, ∀ l, (∑ d, ∑ j : Fin (k d + 1), ∑ p : Fin (rk d), v a ⟨d, (j, p)⟩ *
        (Matrix.blockDiagonal' (fun d => wordArrows (w d) (Φ d)) ⟨d, (j, p)⟩ ⟨c, (i, q)⟩).1 a l) =
        ∑ j : Fin (k c + 1), ∑ p : Fin (rk c),
          v a ⟨c, (j, p)⟩ * (wordArrows (w c) (Φ c) (j, p) (i, q)).1 a l := by
      intro a l
      refine (Finset.sum_eq_single c (fun d _ hd => ?_) (by simp)).trans ?_
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hd]
      · simp [Matrix.blockDiagonal'_apply_eq]
    simp only [hsum, coe_wordArrows (hw c), Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have opp : ∀ d : ZMod 4, inSide d ≠ outSide d := by decide
    cases b
    · show _ = (if inSide (w c (i - 1)) < outSide (w c i) then
        endMap Φ (⟨c, i - 1⟩, true) (⟨c, i⟩, false) fun p => v (inSide (w c (i - 1)))
          ⟨c, (i - 1, p)⟩ else 0) q
      simp only [endMap_apply, Bool.false_eq_true, if_false]
      rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : Fin 4 =>
        ∑ j : Fin (k c + 1), ∑ p : Fin (rk c), ∑ i' : Fin (k c + 1), v a ⟨c, (j, p)⟩ *
          if j = i' + 1 ∧ i = i' ∧ a = outSide (w c (i' + 1)) ∧
              outSide (w c i) = inSide (w c i') ∧ a < outSide (w c i) then
            ((arcMatrix (Φ c) i')⁻¹).1 q p else 0), add_zero]
      rw [Finset.sum_eq_single (inSide (w c (i - 1))) (fun a _ ha => ?_) (by simp),
        Finset.sum_eq_single (i - 1) (fun j _ hj => ?_) (by simp)]
      · split_ifs with hlt
        · simp only [endMatrix, if_true, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (i - 1) (fun j _ hj => ?_) (by simp)]
          · rw [if_pos ⟨rfl, by simp, rfl, by simp, hlt⟩]
            exact mul_comm _ _
          · rw [if_neg fun h => hj h.1.symm, mul_zero]
        · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg fun h => hlt h.2.2.2.2, mul_zero]
      · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i' _ => ?_
        rw [if_neg fun h => hj (by rw [h.1, h.2.1]; simp), mul_zero]
      · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun i' _ => ?_
        rw [if_neg fun h => ha ?_, mul_zero]
        rw [h.2.2.1, h.2.1]
        simp
      · refine fun a _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun i' _ => ?_
        rw [if_neg fun h => opp (w c i) ?_, mul_zero]
        rw [h.2.2.2.1, h.2.1]
    · show _ = (if outSide (w c (i + 1)) < inSide (w c i) then
        endMap Φ (⟨c, i + 1⟩, false) (⟨c, i⟩, true) fun p => v (outSide (w c (i + 1)))
          ⟨c, (i + 1, p)⟩ else 0) q
      simp only [endMap_apply, if_true]
      rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun a : Fin 4 =>
        ∑ j : Fin (k c + 1), ∑ p : Fin (rk c), ∑ i' : Fin (k c + 1), v a ⟨c, (j, p)⟩ *
          if j = i' ∧ i = i' + 1 ∧ a = inSide (w c i') ∧
              inSide (w c i) = outSide (w c (i' + 1)) ∧ a < inSide (w c i) then
            (arcMatrix (Φ c) i').1 q p else 0), zero_add]
      rw [Finset.sum_eq_single (outSide (w c (i + 1))) (fun a _ ha => ?_) (by simp),
        Finset.sum_eq_single (i + 1) (fun j _ hj => ?_) (by simp)]
      · split_ifs with hlt
        · simp only [endMatrix, Bool.false_eq_true, if_false, Matrix.mulVec, dotProduct,
            add_sub_cancel_right]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
          · rw [if_pos ⟨rfl, rfl, rfl, rfl, hlt⟩]
            exact mul_comm _ _
          · rw [if_neg fun h => hj h.2.1.symm, mul_zero]
        · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg fun h => hlt h.2.2.2.2, mul_zero]
      · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i' _ => ?_
        rw [if_neg fun h => hj (by rw [h.1, h.2.1]), mul_zero]
      · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun i' _ => ?_
        rw [if_neg fun h => ha ?_, mul_zero]
        rw [h.2.2.1, h.2.1]
      · refine fun a _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun i' _ => ?_
        rw [if_neg fun h => opp (w c i) ?_, mul_zero]
        rw [h.2.2.2.1, h.2.1]

/-- No word of the family is periodic, and none is a rotation of another or of a reversed one. -/
def IsSimpleFamily (w : ∀ c, Fin (k c + 1) → ZMod 4) : Prop :=
  (∀ x y : (c : Fin r) × Fin (k c + 1),
      (∀ j, w x.1 ((· + 1)^[j] x.2) = w y.1 ((· + 1)^[j] y.2)) → x = y) ∧
    ∀ x y : (c : Fin r) × Fin (k c + 1),
      ¬ ∀ j, w x.1 ((· + 1)^[j] x.2) = w y.1 ((· - 1)^[j] y.2) + 2

variable (w : ∀ c, Fin (k c + 1) → ZMod 4) (hw : ∀ c, IsReducedWord (w c))
  (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (N : TypeD ((c : Fin r) × (Fin (k c + 1) × Fin (rk c))))
  (hidem : ∀ x, N.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1)
  (hδ : N.δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c))

/-- The strand from an entering end goes through the following letters. -/
theorem next_iterate_true (c : Fin r) (i : Fin (k c + 1)) (j : ℕ) :
    (wordBands w hw Φ N hidem hδ).next^[j] (⟨c, i⟩, true) = (⟨c, (· + 1)^[j] i⟩, true) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => exact ih (i + 1)

/-- The strand from a leaving end goes through the preceding letters. -/
theorem next_iterate_false (c : Fin r) (i : Fin (k c + 1)) (j : ℕ) :
    (wordBands w hw Φ N hidem hδ).next^[j] (⟨c, i⟩, false) = (⟨c, (· - 1)^[j] i⟩, false) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => exact ih (i - 1)

/-- The route of an entering end reads the word forwards. -/
theorem route_true (c : Fin r) (i : Fin (k c + 1)) (j : ℕ) :
    (wordBands w hw Φ N hidem hδ).route (⟨c, i⟩, true) j =
      outSide (w c ((· + 1)^[j + 1] i)) := by
  rw [Bands.route, next_iterate_true, Function.iterate_succ_apply']
  rfl

/-- The route of a leaving end reads the word backwards. -/
theorem route_false (c : Fin r) (i : Fin (k c + 1)) (j : ℕ) :
    (wordBands w hw Φ N hidem hδ).route (⟨c, i⟩, false) j =
      inSide (w c ((· - 1)^[j + 1] i)) := by
  rw [Bands.route, next_iterate_false, Function.iterate_succ_apply']
  rfl

/-- A simple family gives a separated band structure. -/
theorem isSeparated_wordBands (h : IsSimpleFamily w) :
    (wordBands w hw Φ N hidem hδ).IsSeparated := by
  have k1 : ∀ p q : ZMod 4, outSide p = outSide q → p = q := by decide
  have k2 : ∀ p q : ZMod 4, inSide p = inSide q → p = q := by decide
  have k3 : ∀ p q : ZMod 4, inSide p = outSide q → p = q + 2 := by decide
  have k4 : ∀ p q : ZMod 4, outSide p = inSide q → p = q + 2 := by decide
  rintro ⟨⟨c, i⟩, b⟩ ⟨⟨c', i'⟩, b'⟩ hs hr
  cases b <;> cases b'
  · have hx : ∀ j, w c ((· - 1)^[j] i) = w c' ((· - 1)^[j] i') := fun j => match j with
      | 0 => k1 _ _ hs
      | j + 1 => k2 _ _ (by rw [← route_false, ← route_false]; exact congrFun hr j)
    refine Prod.ext (h.1 ⟨c, i⟩ ⟨c', i'⟩ fun j => ?_) rfl
    -- backwards reading determines forwards reading, as the words are cyclic
    have key : ∀ d (p : Fin (k d + 1)) (m : ℕ), (k d + 1) ∣ j + m →
        (· + 1)^[j] p = (· - 1)^[m] p := by
      intro d p m hm
      have e1 : ∀ (n : ℕ) (p : Fin (k d + 1)),
          ((· + 1)^[n] p).val = (p.val + n) % (k d + 1) := by
        intro n
        induction n with
        | zero => intro p; exact (Nat.mod_eq_of_lt p.isLt).symm
        | succ n ih =>
          intro p
          rw [Function.iterate_succ_apply', Fin.val_add, ih, Fin.val_one', ← Nat.add_mod,
            add_assoc]
      have e2 : (· + 1)^[m] ((· + 1)^[j] p) = p := by
        rw [← Function.iterate_add_apply]
        refine Fin.ext ((e1 _ _).trans ?_)
        obtain ⟨t, ht⟩ := hm
        rw [add_comm m j, ht, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt p.isLt
      have e3 : Function.LeftInverse ((· - 1) : Fin (k d + 1) → Fin (k d + 1))^[m]
          ((· + 1) : Fin (k d + 1) → Fin (k d + 1))^[m] :=
        Function.LeftInverse.iterate (fun x => add_sub_cancel_right x 1) m
      conv_rhs => rw [← e2, e3]
    have hd : ∀ a b : ℕ, (a + 1) ∣ j + ((a + 1) * (b + 1) * (j + 1) - j) ∧
        (b + 1) ∣ j + ((a + 1) * (b + 1) * (j + 1) - j) := fun a b => by
      have hle : j ≤ (a + 1) * (b + 1) * (j + 1) :=
        (Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ (by positivity))
      rw [Nat.add_sub_cancel' hle]
      exact ⟨Dvd.dvd.mul_right (Dvd.intro _ rfl) _, Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _⟩
    show w c ((· + 1)^[j] i) = w c' ((· + 1)^[j] i')
    rw [key c i _ (hd _ _).1, key c' i' _ (hd (k c) (k c')).2]
    exact hx _
  · refine absurd (fun j => ?_) (h.2 ⟨c', i'⟩ ⟨c, i⟩)
    exact match j with
      | 0 => k3 _ _ hs.symm
      | j + 1 => k4 _ _ (by rw [← route_true, ← route_false]; exact (congrFun hr j).symm)
  · refine absurd (fun j => ?_) (h.2 ⟨c, i⟩ ⟨c', i'⟩)
    exact match j with
      | 0 => k3 _ _ hs
      | j + 1 => k4 _ _ (by rw [← route_true, ← route_false]; exact congrFun hr j)
  · refine Prod.ext (h.1 ⟨c, i⟩ ⟨c', i'⟩ fun j => ?_) rfl
    exact match j with
      | 0 => k2 _ _ hs
      | j + 1 => k1 _ _ (by rw [← route_true, ← route_true]; exact congrFun hr j)

/-- Adding one repeatedly in a cyclic order adds modulo its length. -/
theorem val_add_one_iterate {m : ℕ} : ∀ (n : ℕ) (p : Fin (m + 1)),
    ((· + 1)^[n] p).val = (p.val + n) % (m + 1) := by
  intro n
  induction n with
  | zero => exact fun p => (Nat.mod_eq_of_lt p.isLt).symm
  | succ n ih =>
    intro p
    rw [Function.iterate_succ_apply', Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, add_assoc]

/-- Going once around a cyclic order forwards leads back. -/
theorem add_one_iterate_period {m : ℕ} (p : Fin (m + 1)) : (· + 1)^[m + 1] p = p :=
  Fin.ext (by rw [val_add_one_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt])

/-- Going once around a cyclic order backwards leads back. -/
theorem sub_one_iterate_period {m : ℕ} (p : Fin (m + 1)) : (· - 1)^[m + 1] p = p := by
  have h : Function.LeftInverse ((· - 1) : Fin (m + 1) → Fin (m + 1))^[m + 1]
      ((· + 1) : Fin (m + 1) → Fin (m + 1))^[m + 1] :=
    Function.LeftInverse.iterate (fun x => add_sub_cancel_right x 1) _
  simpa only [add_one_iterate_period] using h p

/-- The composed map along a strand that runs forwards is the power of the local system given by
the number of passages through the last arc. -/
theorem carry_wordBands_true (c : Fin r) : ∀ (n : ℕ) (i : Fin (k c + 1)) (u : Fin (rk c) → ZMod 2),
    (wordBands w hw Φ N hidem hδ).single
        ((wordBands w hw Φ N hidem hδ).next^[n] (⟨c, i⟩, true)).1
        ((wordBands w hw Φ N hidem hδ).carry n (⟨c, i⟩, true) u) =
      (wordBands w hw Φ N hidem hδ).single ⟨c, (· + 1)^[n] i⟩
        ((Φ c ^ ((i.val + n) / (k c + 1))).1.mulVec u) := by
  intro n
  induction n with
  | zero =>
    intro i u
    rw [add_zero, Nat.div_eq_of_lt i.isLt, pow_zero]
    exact congrArg _ (Matrix.one_mulVec u).symm
  | succ n ih =>
    intro i u
    rw [Bands.carry]
    show (wordBands w hw Φ N hidem hδ).single
        ((wordBands w hw Φ N hidem hδ).next^[n] (⟨c, i + 1⟩, true)).1
        ((wordBands w hw Φ N hidem hδ).carry n (⟨c, i + 1⟩, true)
          (endMap Φ (⟨c, i⟩, true) (⟨c, i + 1⟩, false) u)) = _
    refine (congrArg (fun z => (wordBands w hw Φ N hidem hδ).single
        ((wordBands w hw Φ N hidem hδ).next^[n] (⟨c, i + 1⟩, true)).1
        ((wordBands w hw Φ N hidem hδ).carry n (⟨c, i + 1⟩, true) z))
      (endMap_apply Φ c i (i + 1) true false u)).trans ((ih (i + 1) _).trans ?_)
    refine congrArg (fun z => (wordBands w hw Φ N hidem hδ).single _ z)
      ((Matrix.mulVec_mulVec _ _ _).trans ?_)
    show ((Φ c ^ (((i + 1).val + n) / (k c + 1))).1 * (arcMatrix (Φ c) i).1).mulVec u = _
    rw [← Units.val_mul]
    refine congrArg (fun z : GL (Fin (rk c)) (ZMod 2) => z.1.mulVec u) ?_
    by_cases hl : i = Fin.last (k c)
    · subst hl
      rw [Fin.last_add_one, arcMatrix, if_pos rfl, ← pow_succ, Fin.val_zero, zero_add,
        Fin.val_last, show k c + (n + 1) = n + (k c + 1) by omega,
        Nat.add_div_right _ (Nat.succ_pos _)]
    · rw [arcMatrix, if_neg hl, mul_one, Fin.val_add_one_of_lt (Fin.val_lt_last hl)]
      congr 2
      omega

/-- The composed map along a strand that runs backwards is the inverse of the power of the local
system given by the number of passages through the last arc. -/
theorem carry_wordBands_false (c : Fin r) :
    ∀ (n : ℕ) (i : Fin (k c + 1)) (u : Fin (rk c) → ZMod 2),
    (wordBands w hw Φ N hidem hδ).single
        ((wordBands w hw Φ N hidem hδ).next^[n] (⟨c, i⟩, false)).1
        ((wordBands w hw Φ N hidem hδ).carry n (⟨c, i⟩, false) u) =
      (wordBands w hw Φ N hidem hδ).single ⟨c, (· - 1)^[n] i⟩
        (((Φ c)⁻¹ ^ ((n + (k c - i.val)) / (k c + 1))).1.mulVec u) := by
  intro n
  induction n with
  | zero =>
    intro i u
    rw [zero_add, Nat.div_eq_of_lt (Nat.lt_succ_of_le (Nat.sub_le _ _)), pow_zero]
    exact congrArg _ (Matrix.one_mulVec u).symm
  | succ n ih =>
    intro i u
    rw [Bands.carry]
    show (wordBands w hw Φ N hidem hδ).single
        ((wordBands w hw Φ N hidem hδ).next^[n] (⟨c, i - 1⟩, false)).1
        ((wordBands w hw Φ N hidem hδ).carry n (⟨c, i - 1⟩, false)
          (endMap Φ (⟨c, i⟩, false) (⟨c, i - 1⟩, true) u)) = _
    refine (congrArg (fun z => (wordBands w hw Φ N hidem hδ).single
        ((wordBands w hw Φ N hidem hδ).next^[n] (⟨c, i - 1⟩, false)).1
        ((wordBands w hw Φ N hidem hδ).carry n (⟨c, i - 1⟩, false) z))
      (endMap_apply Φ c i (i - 1) false true u)).trans ((ih (i - 1) _).trans ?_)
    refine congrArg (fun z => (wordBands w hw Φ N hidem hδ).single _ z)
      ((Matrix.mulVec_mulVec _ _ _).trans ?_)
    show (((Φ c)⁻¹ ^ ((n + (k c - (i - 1).val)) / (k c + 1))).1 *
      ((arcMatrix (Φ c) (i - 1))⁻¹).1).mulVec u = _
    rw [← Units.val_mul]
    refine congrArg (fun z : GL (Fin (rk c)) (ZMod 2) => z.1.mulVec u) ?_
    by_cases hz : i = 0
    · subst hz
      have h1 : (0 : Fin (k c + 1)) - 1 = Fin.last (k c) := by
        rw [sub_eq_iff_eq_add, Fin.last_add_one]
      rw [h1, arcMatrix, if_pos rfl, ← pow_succ, Fin.val_last, Nat.sub_self, add_zero,
        Fin.val_zero, Nat.sub_zero, show n + 1 + k c = n + (k c + 1) by omega,
        Nat.add_div_right _ (Nat.succ_pos _)]
    · have h1 : (i - 1).val + 1 = i.val := by
        have : 0 < i.val := Nat.pos_of_ne_zero fun h => hz (Fin.ext h)
        rw [Fin.val_sub_one_of_ne_zero hz]
        omega
      have hl : i - 1 ≠ Fin.last (k c) := fun h => by
        have := congrArg Fin.val h
        rw [Fin.val_last] at this
        have := i.isLt
        omega
      rw [arcMatrix, if_neg hl, inv_one, mul_one]
      congr 2
      have := i.isLt
      omega

/-- One turn forwards from any letter gives the local system. -/
theorem returns_wordBands_true (c : Fin r) (i : Fin (k c + 1)) :
    (wordBands w hw Φ N hidem hδ).Returns (k c + 1) (⟨c, i⟩, true)
      (Matrix.mulVecLin (Φ c).1) := by
  refine ⟨?_, fun u => ?_⟩
  · rw [next_iterate_true, add_one_iterate_period]
  · refine (carry_wordBands_true w hw Φ N hidem hδ c _ i u).trans ?_
    rw [add_one_iterate_period, Nat.add_div_right _ (Nat.succ_pos _),
      Nat.div_eq_of_lt i.isLt, pow_one]
    rfl

/-- One turn backwards from any letter gives the inverse of the local system. -/
theorem returns_wordBands_false (c : Fin r) (i : Fin (k c + 1)) :
    (wordBands w hw Φ N hidem hδ).Returns (k c + 1) (⟨c, i⟩, false)
      (Matrix.mulVecLin ((Φ c)⁻¹).1) := by
  refine ⟨?_, fun u => ?_⟩
  · rw [next_iterate_false, sub_one_iterate_period]
  · refine (carry_wordBands_false w hw Φ N hidem hδ c _ i u).trans ?_
    rw [sub_one_iterate_period, add_comm,
      Nat.add_div_right _ (Nat.succ_pos _),
      Nat.div_eq_of_lt (Nat.lt_succ_of_le (Nat.sub_le _ _)), pow_one]
    rfl

/-- Homotopy equivalent simple families of reduced words: every word of the first with a nonzero
local system is, up to rotation and reversal, a word of the second, with a conjugate local system. -/
theorem exists_word_of_isHomotopyEquivalent {r' : ℕ} {k' rk' : Fin r' → ℕ}
    (w' : ∀ c, Fin (k' c + 1) → ZMod 4) (hw' : ∀ c, IsReducedWord (w' c))
    (Φ' : ∀ c, GL (Fin (rk' c)) (ZMod 2))
    (N' : TypeD ((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))))
    (hidem' : ∀ x, N'.idem x = ((w' x.1 x.2.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = Matrix.blockDiagonal' fun c => wordArrows (w' c) (Φ' c))
    (hs : IsSimpleFamily w) (hs' : IsSimpleFamily w') (hrk : ∀ c, 0 < rk c) (hidem : ∀ x, N.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1)
    (hδ : N.δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c)) (hw : ∀ c, IsReducedWord (w c))
    (h : N.IsHomotopyEquivalent N') :
    ∀ c, ∃ (c' : Fin r'), k' c' = k c ∧ ∃ (i : Fin (k' c' + 1))
      (Λ : (Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin (rk' c') → ZMod 2)),
      ((∀ j, w c ((· + 1)^[j] 0) = w' c' ((· + 1)^[j] i)) ∧
          ∀ u, Λ ((Φ c).1.mulVec u) = (Φ' c').1.mulVec (Λ u)) ∨
        ((∀ j, w c ((· + 1)^[j] 0) = w' c' ((· - 1)^[j] i) + 2) ∧
          ∀ u, Λ ((Φ c).1.mulVec u) = ((Φ' c')⁻¹).1.mulVec (Λ u)) := by
  have k1 : ∀ p q : ZMod 4, outSide p = outSide q → p = q := by decide
  have k2 : ∀ p q : ZMod 4, inSide p = inSide q → p = q := by decide
  have k3 : ∀ p q : ZMod 4, inSide p = outSide q → p = q + 2 := by decide
  have k4 : ∀ p q : ZMod 4, outSide p = inSide q → p = q + 2 := by decide
  let B := wordBands w hw Φ N hidem hδ
  let B' := wordBands w' hw' Φ' N' hidem' hδ'
  have hB : B.IsSeparated := isSeparated_wordBands w hw Φ N hidem hδ hs
  have hB' : B'.IsSeparated := isSeparated_wordBands w' hw' Φ' N' hidem' hδ' hs'
  intro c
  obtain ⟨⟨⟨c', i⟩, b⟩, he', hr, Λ, hΛ⟩ :=
    B.exists_matching B' hB hB' h (⟨c, 0⟩, true) (hrk c)
  obtain ⟨hback, hconj⟩ := hΛ (k c + 1) _ (returns_wordBands_true w hw Φ N hidem hδ c 0)
  -- the second strand closes up after as many steps as the first
  have hper : ∀ p, B'.next^[p] (⟨c', i⟩, b) = (⟨c', i⟩, b) →
      B.next^[p] (⟨c, 0⟩, true) = (⟨c, 0⟩, true) := by
    intro p hp
    refine hB _ _ ?_ ?_
    · cases p with
      | zero => rfl
      | succ q =>
        rw [← he', ← hp, Function.iterate_succ_apply', Function.iterate_succ_apply',
          B'.side_next, B.side_next]
        exact congrArg (· + 2) (congrFun hr q).symm
    · funext j
      simp only [Bands.route, ← Function.iterate_add_apply]
      refine (congrFun hr _).symm.trans (Eq.trans ?_ (congrFun hr j))
      simp only [Bands.route, Function.iterate_add_apply, hp]
  have hdvd : ∀ {m : ℕ} (a : Fin (m + 1)) (p : ℕ), (· + 1)^[p] a = a → m + 1 ∣ p := by
    intro m a p hp
    have h1 := congrArg Fin.val hp
    rw [val_add_one_iterate] at h1
    have h2 : (a.val + p) % (m + 1) = (a.val + 0) % (m + 1) := by
      rw [h1, add_zero, Nat.mod_eq_of_lt a.isLt]
    exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' a.val h2)
  cases b with
  | true =>
    have hk : k' c' = k c := by
      have h1 : k' c' + 1 ∣ k c + 1 := hdvd i _ (by
        have := hback
        rw [next_iterate_true] at this
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj this).1).2)
      have h2 : k c + 1 ∣ k' c' + 1 := hdvd (0 : Fin (k c + 1)) _ (by
        have := hper _ (returns_wordBands_true w' hw' Φ' N' hidem' hδ' c' i).1
        rw [next_iterate_true] at this
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj this).1).2)
      have := Nat.dvd_antisymm h1 h2
      omega
    have hR : B'.Returns (k c + 1) (⟨c', i⟩, true)
        (Matrix.mulVecLin (Φ' c').1) :=
      (congrArg (fun p => B'.Returns (p + 1) (⟨c', i⟩, true)
          (Matrix.mulVecLin (Φ' c').1)) hk).mp
        (returns_wordBands_true w' hw' Φ' N' hidem' hδ' c' i)
    refine ⟨c', hk, i, Λ, Or.inl ⟨fun j => ?_, fun u => hconj _
      hR u⟩⟩
    exact match j with
      | 0 => (k2 _ _ he').symm
      | j + 1 => (k1 _ _ (by rw [← route_true, ← route_true]; exact congrFun hr j)).symm
  | false =>
    have hsub : ∀ p, (· - 1)^[p] i = i → (· + 1)^[p] i = i := fun p hp => by
      have h : Function.LeftInverse ((· + 1) : Fin (k' c' + 1) → Fin (k' c' + 1))^[p]
          ((· - 1) : Fin (k' c' + 1) → Fin (k' c' + 1))^[p] :=
        Function.LeftInverse.iterate (fun x => sub_add_cancel x 1) _
      simpa only [hp] using h i
    have hk : k' c' = k c := by
      have h1 : k' c' + 1 ∣ k c + 1 := hdvd i _ (hsub _ (by
        have := hback
        rw [next_iterate_false] at this
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj this).1).2))
      have h2 : k c + 1 ∣ k' c' + 1 := hdvd (0 : Fin (k c + 1)) _ (by
        have := hper _ (returns_wordBands_false w' hw' Φ' N' hidem' hδ' c' i).1
        rw [next_iterate_true] at this
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj this).1).2)
      have := Nat.dvd_antisymm h1 h2
      omega
    have hR : B'.Returns (k c + 1) (⟨c', i⟩, false)
        (Matrix.mulVecLin ((Φ' c')⁻¹).1) :=
      (congrArg (fun p => B'.Returns (p + 1) (⟨c', i⟩, false)
          (Matrix.mulVecLin ((Φ' c')⁻¹).1)) hk).mp
        (returns_wordBands_false w' hw' Φ' N' hidem' hδ' c' i)
    refine ⟨c', hk, i, Λ, Or.inr ⟨fun j => ?_, fun u => hconj _
      hR u⟩⟩
    exact match j with
      | 0 => k3 _ _ he'.symm
      | j + 1 => k4 _ _ (by rw [← route_true, ← route_false]; exact (congrFun hr j).symm)

omit Φ hδ hw hidem N in
/-- Two words of a simple family are equal if both are, up to rotation and reversal, one word. -/
theorem eq_of_common_word (hs : IsSimpleFamily w) {n : ℕ} (v : Fin (n + 1) → ZMod 4) {a b : Fin r}
    (hka : k a = n) (hkb : k b = n)
    (ha : ∃ i, (∀ j, w a ((· + 1)^[j] 0) = v ((· + 1)^[j] i)) ∨
      ∀ j, w a ((· + 1)^[j] 0) = v ((· - 1)^[j] i) + 2)
    (hb : ∃ i, (∀ j, w b ((· + 1)^[j] 0) = v ((· + 1)^[j] i)) ∨
      ∀ j, w b ((· + 1)^[j] 0) = v ((· - 1)^[j] i) + 2) :
    a = b := by
  -- all words read as periodic sequences on the natural numbers
  have hshift : ∀ {m : ℕ} (i : Fin (m + 1)) (j : ℕ),
      (· + 1)^[j] i = (· + 1)^[i.val + j] (0 : Fin (m + 1)) ∧
        (· - 1)^[j] i = (· + 1)^[i.val + j * m] (0 : Fin (m + 1)) := by
    intro m i j
    have h1 : ∀ j, (· + 1)^[j] i = (· + 1)^[i.val + j] (0 : Fin (m + 1)) := fun j =>
      Fin.ext (by rw [val_add_one_iterate, val_add_one_iterate, Fin.val_zero, zero_add])
    refine ⟨h1 j, ?_⟩
    have h : Function.LeftInverse ((· - 1) : Fin (m + 1) → Fin (m + 1))^[j]
        ((· + 1) : Fin (m + 1) → Fin (m + 1))^[j] :=
      Function.LeftInverse.iterate (fun x => add_sub_cancel_right x 1) _
    rw [← h1]
    conv_rhs => rw [← h ((· + 1)^[j * m] i)]
    congr 1
    rw [← Function.iterate_add_apply]
    refine Fin.ext ?_
    rw [val_add_one_iterate, show i.val + (j + j * m) = i.val + (m + 1) * j by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hcongr : ∀ {m : ℕ} (p q : ℕ), (p : ZMod (m + 1)) = q →
      (· + 1)^[p] (0 : Fin (m + 1)) = (· + 1)^[q] 0 := fun p q h => by
    refine Fin.ext ?_
    rw [val_add_one_iterate, val_add_one_iterate, Fin.val_zero, zero_add, zero_add]
    exact (ZMod.natCast_eq_natCast_iff' p q _).1 h
  have hn : (n : ZMod (n + 1)) = -1 := by
    have h := ZMod.natCast_self (n + 1)
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  let V : ℕ → ZMod 4 := fun p => v ((· + 1)^[p] 0)
  have hV : ∀ p q : ℕ, (p : ZMod (n + 1)) = q → V p = V q := fun p q h =>
    congrArg v (hcongr p q h)
  obtain ⟨i, ha⟩ := ha
  obtain ⟨i', hb⟩ := hb
  simp only [hshift i, hshift i'] at ha hb
  change (∀ j, _ = V (i.val + j)) ∨ ∀ j, _ = V (i.val + j * n) + 2 at ha
  change (∀ j, _ = V (i'.val + j)) ∨ ∀ j, _ = V (i'.val + j * n) + 2 at hb
  have h22 : ∀ x : ZMod 4, x + 2 + 2 = x := by decide
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · refine congrArg Sigma.fst
      (hs.1 ⟨a, (· + 1)^[i'.val + i.val * n] 0⟩ ⟨b, 0⟩ fun j => ?_)
    show w a ((· + 1)^[j] ((· + 1)^[i'.val + i.val * n] 0)) = w b ((· + 1)^[j] 0)
    rw [← Function.iterate_add_apply, ha, hb]
    exact hV _ _ (by push_cast; rw [hn]; ring)
  · refine absurd (fun j => ?_) (hs.2 ⟨b, 0⟩ ⟨a, (· + 1)^[i'.val + i.val * n] 0⟩)
    show w b ((· + 1)^[j] 0) = w a ((· - 1)^[j] ((· + 1)^[i'.val + i.val * n] 0)) + 2
    rw [(hshift _ j).2, ha, hb, val_add_one_iterate, Fin.val_zero, zero_add, hka]
    exact congrArg (· + 2) (hV _ _ (by push_cast [ZMod.natCast_mod]; rw [hn]; ring))
  · refine absurd (fun j => ?_) (hs.2 ⟨a, 0⟩ ⟨b, (· + 1)^[i.val + i'.val * n] 0⟩)
    show w a ((· + 1)^[j] 0) = w b ((· - 1)^[j] ((· + 1)^[i.val + i'.val * n] 0)) + 2
    rw [(hshift _ j).2, ha, hb, val_add_one_iterate, Fin.val_zero, zero_add, hkb]
    exact congrArg (· + 2) (hV _ _ (by push_cast [ZMod.natCast_mod]; rw [hn]; ring))
  · refine congrArg Sigma.fst
      (hs.1 ⟨a, (· + 1)^[i.val + i'.val * n] 0⟩ ⟨b, 0⟩ fun j => ?_)
    show w a ((· + 1)^[j] ((· + 1)^[i.val + i'.val * n] 0)) = w b ((· + 1)^[j] 0)
    rw [← Function.iterate_add_apply, ha, hb]
    refine congrArg (· + 2) (hV _ _ ?_)
    push_cast
    rw [hn]
    ring

/-- Two simple families of reduced words with nonzero local systems whose type D structures are
homotopy equivalent differ by a bijection of the words, rotations, reversals and conjugations. -/
theorem exists_equiv_of_isHomotopyEquivalent {r' : ℕ} {k' rk' : Fin r' → ℕ}
    (w' : ∀ c, Fin (k' c + 1) → ZMod 4) (hw' : ∀ c, IsReducedWord (w' c))
    (Φ' : ∀ c, GL (Fin (rk' c)) (ZMod 2))
    (N' : TypeD ((c : Fin r') × (Fin (k' c + 1) × Fin (rk' c))))
    (hidem' : ∀ x, N'.idem x = ((w' x.1 x.2.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = Matrix.blockDiagonal' fun c => wordArrows (w' c) (Φ' c))
    (hs : IsSimpleFamily w) (hs' : IsSimpleFamily w') (hrk : ∀ c, 0 < rk c)
    (hrk' : ∀ c, 0 < rk' c) (hidem : ∀ x, N.idem x = ((w x.1 x.2.1).val : ZMod 2) + 1)
    (hδ : N.δ = Matrix.blockDiagonal' fun c => wordArrows (w c) (Φ c))
    (hw : ∀ c, IsReducedWord (w c)) (h : N.IsHomotopyEquivalent N') :
    ∃ σ : Fin r ≃ Fin r', ∀ c, k' (σ c) = k c ∧ ∃ (i : Fin (k' (σ c) + 1))
      (Λ : (Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin (rk' (σ c)) → ZMod 2)),
      ((∀ j, w c ((· + 1)^[j] 0) = w' (σ c) ((· + 1)^[j] i)) ∧
          ∀ u, Λ ((Φ c).1.mulVec u) = (Φ' (σ c)).1.mulVec (Λ u)) ∨
        ((∀ j, w c ((· + 1)^[j] 0) = w' (σ c) ((· - 1)^[j] i) + 2) ∧
          ∀ u, Λ ((Φ c).1.mulVec u) = ((Φ' (σ c))⁻¹).1.mulVec (Λ u)) := by
  have hsymm : N'.IsHomotopyEquivalent N := by
    obtain ⟨f, g, p, q, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨g, f, q, p, h2, h1, h4, h3, h6, h5, h8, h7⟩
  choose σ hk i Λ hσ using exists_word_of_isHomotopyEquivalent w Φ N w' hw' Φ' N' hidem' hδ'
    hs hs' hrk hidem hδ hw h
  choose τ hk' i' Λ' hτ using exists_word_of_isHomotopyEquivalent w' Φ' N' w hw Φ N hidem hδ
    hs' hs hrk' hidem' hδ' hw' hsymm
  have hinj : Function.Injective σ := fun a b hab => by
    have hab' : k b = k' (σ a) := by rw [hab, hk b]
    refine eq_of_common_word w hs (w' (σ a)) (hk a).symm hab'
      ⟨i a, (hσ a).imp And.left And.left⟩ ?_
    rw [hab]
    exact ⟨i b, (hσ b).imp And.left And.left⟩
  have hinj' : Function.Injective τ := fun a b hab => by
    have hab' : k' b = k (τ a) := by rw [hab, hk' b]
    refine eq_of_common_word w' hs' (w (τ a)) (hk' a).symm hab'
      ⟨i' a, (hτ a).imp And.left And.left⟩ ?_
    rw [hab]
    exact ⟨i' b, (hτ b).imp And.left And.left⟩
  have hr : r = r' := le_antisymm (by simpa using Fintype.card_le_of_injective σ hinj)
    (by simpa using Fintype.card_le_of_injective τ hinj')
  have hbij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).2 ⟨hinj, by simp [hr]⟩
  exact ⟨Equiv.ofBijective σ hbij, fun c => ⟨hk c, i c, Λ c, hσ c⟩⟩

end BorderedFloer.CurveUniqueness
