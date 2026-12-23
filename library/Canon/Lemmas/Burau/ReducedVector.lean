import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Burau.Reduced

/-!
# Computing with reduced Burau matrices on integer coefficient lists

A row vector whose entries are polynomials in the parameter `x` with integer coefficients is
stored as a list of coefficient lists, lowest degree first. Right multiplication by the reduced
Burau matrix of a letter changes one entry by sums and shifts; for a negative letter the result
is multiplied by `x` so that it stays polynomial. This gives a computation that the kernel can
carry out on lists of integers, with a soundness theorem for the image of a braid word under
any homomorphism with the reduced Burau matrices as images of the generators.

* `Burau.polyAt`: the value of a coefficient list at `x`.
* `Burau.redRun`: the action of a word on a row vector, the first letter first.
* `Burau.pow_smul_vecMul_mk`: soundness of `redRun`.
-/

namespace Burau

open Matrix

variable {R : Type*} [CommRing R]

/-- The value at `x` of a list of integer coefficients, lowest degree first. -/
def polyAt (x : R) : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + x * polyAt x p

/-- The entrywise sum of two coefficient lists. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Whether two coefficient lists agree up to trailing zeros. -/
def polyEqv (p q : List ℤ) : Bool := (polyAdd p (q.map Neg.neg)).all (· == 0)

/-- The value of a sum of coefficient lists. -/
theorem polyAt_polyAdd (x : R) : ∀ p q : List ℤ, polyAt x (polyAdd p q) = polyAt x p + polyAt x q
  | [], _ => by simp [polyAdd, polyAt]
  | _ :: _, [] => by simp [polyAdd, polyAt]
  | a :: p, b :: q => by
    simp only [polyAdd, polyAt, polyAt_polyAdd x p q, Int.cast_add]
    ring

/-- The value of a negated coefficient list. -/
theorem polyAt_map_neg (x : R) (p : List ℤ) : polyAt x (p.map Neg.neg) = -polyAt x p := by
  induction p with
  | nil => simp [polyAt]
  | cons a p ih =>
    simp only [List.map_cons, polyAt, ih, Int.cast_neg]
    ring

/-- A list of zeros has the value zero. -/
theorem polyAt_eq_zero_of_forall (x : R) {p : List ℤ} (h : ∀ a ∈ p, a = 0) : polyAt x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp [polyAt, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Lists that agree up to trailing zeros have the same value. -/
theorem polyAt_eq_of_polyEqv (x : R) (p q : List ℤ) (h : polyEqv p q = true) :
    polyAt x p = polyAt x q := by
  have h1 := polyAt_eq_zero_of_forall x (p := polyAdd p (q.map Neg.neg))
    (by simpa [polyEqv] using h)
  rwa [polyAt_polyAdd, polyAt_map_neg, add_neg_eq_zero] at h1

/-- What a letter does to the entries that it does not change: a negative letter multiplies
them by `x`. -/
def redKeep (s : Bool) (a : List ℤ) : List ℤ := bif s then a else 0 :: a

/-- The new entry in the place of a letter from the entries before it, in it and after it. -/
def redNew (s : Bool) (prev a next : List ℤ) : List ℤ :=
  (polyAdd (polyAdd (0 :: prev) (bif s then 0 :: a else a)) next).map Neg.neg

/-- The action of the letter `(i, s)` on a row vector that is preceded by the entry `prev`. -/
def redAt (s : Bool) : List ℤ → ℕ → List (List ℤ) → List (List ℤ)
  | prev, 0, a :: l => redNew s prev a (l.headD []) :: l.map (redKeep s)
  | _, i + 1, a :: l => redKeep s a :: redAt s a i l
  | _, _, [] => []

/-- The action of a word on a row vector, the first letter first. -/
def redRun (w : List (ℕ × Bool)) (L : List (List ℤ)) : List (List ℤ) :=
  w.foldl (fun L a => redAt a.2 [] a.1 L) L

/-- A letter does not change the length of a row vector. -/
theorem length_redAt (s : Bool) :
    ∀ (prev : List ℤ) (i : ℕ) (L : List (List ℤ)), (redAt s prev i L).length = L.length
  | _, 0, _ :: _ => by simp [redAt]
  | _, 0, [] => rfl
  | _, _ + 1, [] => rfl
  | _, i + 1, a :: l => by simp [redAt, length_redAt s a i l]

/-- The value of an unchanged entry. -/
theorem polyAt_redKeep (x : R) (s : Bool) (a : List ℤ) :
    polyAt x (redKeep s a) = (bif s then 1 else x) * polyAt x a := by
  cases s <;> simp [redKeep, polyAt]

/-- The value of the changed entry. -/
theorem polyAt_redNew (x : R) (s : Bool) (prev a next : List ℤ) :
    polyAt x (redNew s prev a next) =
      -x * polyAt x prev - (bif s then x else 1) * polyAt x a - polyAt x next := by
  cases s <;> simp [redNew, polyAt, polyAt_map_neg, polyAt_polyAdd] <;> ring

/-- The values of the entries after the action of a letter. -/
theorem polyAt_getD_redAt (x : R) (s : Bool) :
    ∀ (prev : List ℤ) (i : ℕ) (L : List (List ℤ)), i < L.length → ∀ j : ℕ,
      polyAt x ((redAt s prev i L).getD j []) =
        if j = i then
          -x * polyAt x (if i = 0 then prev else L.getD (i - 1) []) -
            (bif s then x else 1) * polyAt x (L.getD i []) - polyAt x (L.getD (i + 1) [])
        else (bif s then 1 else x) * polyAt x (L.getD j [])
  | prev, 0, a :: l, _, j => by
    match j with
    | 0 =>
      simp only [redAt, List.getD_cons_zero, polyAt_redNew, if_true, List.getD_cons_succ]
      cases l <;> simp
    | j + 1 =>
      rcases lt_or_ge j l.length with hj | hj
      · simp [redAt, List.getD, hj, polyAt_redKeep]
      · simp [redAt, List.getD, hj, polyAt]
  | _, _, [], h, _ => by simp at h
  | prev, i + 1, a :: l, h, j => by
    have ih := polyAt_getD_redAt x s a i l (by simpa using h)
    match j with
    | 0 => simp [redAt, polyAt_redKeep]
    | j + 1 =>
      simp only [redAt, List.getD_cons_succ, ih j, Nat.add_right_cancel_iff]
      rcases i with _ | i <;> simp

variable {k : ℕ}

/-- The row vector with the entries given by a list of coefficient lists, padded by zeros. -/
def polyVec (x : R) (L : List (List ℤ)) : Fin k → R := fun j => polyAt x (L.getD j.val [])

/-- An entry of a row vector times the reduced Burau matrix of a generator. -/
theorem vecMul_reducedMat (x : R) (i j : Fin k) (v : Fin k → R) :
    (v ᵥ* reducedMat x i) j =
      if j = i then
        -x * (if h : i.val = 0 then 0 else v ⟨i.val - 1, by omega⟩) - x * v i -
          (if h : i.val + 1 < k then v ⟨i.val + 1, h⟩ else 0)
      else v j := by
  rw [Matrix.vecMul, dotProduct]
  rcases eq_or_ne j i with rfl | hji
  · rw [if_pos rfl]
    have h : ∀ l : Fin k, v l * reducedMat x j l j =
        (if l.val + 1 = j.val then -x * v l else 0) + (if l = j then -x * v l else 0) +
          (if l.val = j.val + 1 then -v l else 0) := by
      intro l
      simp only [reducedMat, Matrix.of_apply, if_true, Fin.ext_iff]
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    have h1 : ∑ l : Fin k, (if l.val + 1 = j.val then -x * v l else 0) =
        -x * (if h : j.val = 0 then 0 else v ⟨j.val - 1, by omega⟩) := by
      by_cases h0 : j.val = 0
      · rw [dif_pos h0, mul_zero]
        exact Finset.sum_eq_zero fun l _ => if_neg (by omega)
      · rw [dif_neg h0, Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · exact if_pos (show j.val - 1 + 1 = j.val by omega)
        · exact fun l _ hl => if_neg fun e => hl (Fin.ext (show l.val = j.val - 1 by omega))
        · simp
    have h2 : ∑ l : Fin k, (if l.val = j.val + 1 then -v l else 0) =
        -(if h : j.val + 1 < k then v ⟨j.val + 1, h⟩ else 0) := by
      by_cases h0 : j.val + 1 < k
      · rw [dif_pos h0, Finset.sum_eq_single ⟨j.val + 1, h0⟩]
        · exact if_pos rfl
        · exact fun l _ hl => if_neg fun e => hl (Fin.ext e)
        · simp
      · rw [dif_neg h0, neg_zero]
        exact Finset.sum_eq_zero fun l _ => if_neg (by have := l.isLt; omega)
    rw [h1, h2]
    ring
  · simp [reducedMat, hji]

/-- A row vector whose entries at and next to the place of a generator vanish is fixed by its
reduced Burau matrix. -/
theorem vecMul_reducedMat_of_eq_zero (x : R) (i : Fin k) (v : Fin k → R)
    (hv : ∀ l : Fin k, l.val ≤ i.val + 1 → v l = 0) : v ᵥ* reducedMat x i = v := by
  funext j
  rw [vecMul_reducedMat]
  by_cases hj : j = i
  · rw [if_pos hj, hj, hv i (by omega)]
    split_ifs with h0 h1 h1
    · rw [hv ⟨i.val + 1, h1⟩ le_rfl]
      ring
    · ring
    · rw [hv ⟨i.val + 1, h1⟩ le_rfl, hv ⟨i.val - 1, by omega⟩ (by simp only; omega)]
      ring
    · rw [hv ⟨i.val - 1, by omega⟩ (by simp only; omega)]
      ring
  · rw [if_neg hj]

/-- An entry beyond the end of a list is zero. -/
theorem polyAt_getD_of_length_le (x : R) (L : List (List ℤ)) {l : ℕ} (h : L.length ≤ l) :
    polyAt x (L.getD l []) = 0 := by
  simp [List.getD, List.getElem?_eq_none h, polyAt]

/-- A positive letter: one step of `redRun` is multiplication by the reduced Burau matrix. -/
theorem polyVec_redAt_true (x : R) (i : Fin k) (L : List (List ℤ)) (hi : i.val < L.length)
    (hL : L.length ≤ k) :
    polyVec x (redAt true [] i.val L) = (polyVec x L : Fin k → R) ᵥ* reducedMat x i := by
  funext j
  rw [vecMul_reducedMat]
  simp only [polyVec, polyAt_getD_redAt x true [] i.val L hi, cond_true, one_mul, Fin.ext_iff]
  by_cases hj : j.val = i.val
  · simp only [hj, if_true]
    split_ifs with h0 h1 h1
    · simp [polyAt]
    · rw [polyAt_getD_of_length_le x L (show L.length ≤ i.val + 1 by omega)]
      simp [polyAt]
    · rfl
    · rw [polyAt_getD_of_length_le x L (show L.length ≤ i.val + 1 by omega)]
  · simp [hj]

/-- A negative letter: one step of `redRun`, multiplied by the reduced Burau matrix of the
generator, gives back the vector times `x`. -/
theorem polyVec_redAt_false (x : R) (i : Fin k) (L : List (List ℤ)) (hi : i.val < L.length)
    (hL : L.length ≤ k) :
    (polyVec x (redAt false [] i.val L) : Fin k → R) ᵥ* reducedMat x i = x • polyVec x L := by
  funext j
  rw [vecMul_reducedMat]
  simp only [polyVec, polyAt_getD_redAt x false [] i.val L hi, cond_false, one_mul, Fin.ext_iff,
    Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val = i.val
  · simp only [hj, if_true]
    have hz : ¬i.val + 1 < k → polyAt x (L.getD (i.val + 1) []) = 0 := fun h =>
      polyAt_getD_of_length_le x L (by omega)
    split_ifs with h0 h1 h1 <;> first | omega | skip
    all_goals try simp only [polyAt, mul_zero, sub_zero]
    all_goals first | ring1 | (rw [hz (by assumption)]; ring1)
  · simp [hj]

variable {n : ℕ}

/-- The first letter of a word is the first factor of its braid. -/
theorem mk_mk_cons (i : Fin (n - 1)) (s : Bool) (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.mk n (FreeGroup.mk ((i, s) :: w)) =
      (bif s then Braid.BraidGroup.σ i else (Braid.BraidGroup.σ i)⁻¹) *
        Braid.BraidGroup.mk n (FreeGroup.mk w) := by
  have h : (FreeGroup.mk ((i, s) :: w) : FreeGroup (Fin (n - 1))) =
      FreeGroup.mk [(i, s)] * FreeGroup.mk w := rfl
  rw [h, map_mul]
  cases s <;> rfl

/-- **Soundness of `redRun`.** For a homomorphism sending the generators to reduced Burau
matrices, a row vector times the image of the braid of a word, times `x` to the number of
negative letters, is computed by `redRun`. -/
theorem pow_smul_vecMul_mk (x : R)
    (ρ : Braid.BraidGroup n →* (Matrix (Fin (n - 1)) (Fin (n - 1)) R)ˣ)
    (hρ : ∀ i : Fin (n - 1), (ρ (Braid.BraidGroup.σ i)).val = reducedMat x i)
    (w : List (Fin (n - 1) × Bool)) (L : List (List ℤ)) (hL : L.length ≤ n - 1)
    (hw : ∀ a ∈ w, a.1.val < L.length) :
    (x ^ w.countP (fun a => !a.2)) •
        ((polyVec x L : Fin (n - 1) → R) ᵥ* (ρ (Braid.BraidGroup.mk n (FreeGroup.mk w))).val) =
      polyVec x (redRun (w.map fun a => (a.1.val, a.2)) L) := by
  induction w generalizing L with
  | nil =>
    have h : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
    simp [redRun, h]
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    have hi : i.val < L.length := hw (i, s) List.mem_cons_self
    have hrun : redRun (((i, s) :: w).map fun a => (a.1.val, a.2)) L =
        redRun (w.map fun a => (a.1.val, a.2)) (redAt s [] i.val L) := rfl
    rw [hrun, ← ih (redAt s [] i.val L) (by rw [length_redAt]; exact hL)
      fun b hb => by rw [length_redAt]; exact hw b (List.mem_cons_of_mem _ hb),
      mk_mk_cons, map_mul, Units.val_mul, ← Matrix.vecMul_vecMul]
    cases s
    · have h2 : (ρ (Braid.BraidGroup.σ i)).val * (ρ (Braid.BraidGroup.σ i)⁻¹).val = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have h1 : (polyVec x (redAt false [] i.val L) : Fin (n - 1) → R) =
          x • ((polyVec x L : Fin (n - 1) → R) ᵥ* (ρ (Braid.BraidGroup.σ i)⁻¹).val) := by
        rw [← Matrix.smul_vecMul, ← polyVec_redAt_false x i L hi hL, ← hρ, Matrix.vecMul_vecMul,
          h2, Matrix.vecMul_one]
      simp only [cond_false, List.countP_cons, Bool.not_false, if_true, pow_succ, mul_smul]
      rw [h1, Matrix.smul_vecMul]
    · simp only [cond_true, List.countP_cons, Bool.not_true, Bool.false_eq_true, if_false,
        add_zero]
      rw [polyVec_redAt_true x i L hi hL, hρ]

end Burau
