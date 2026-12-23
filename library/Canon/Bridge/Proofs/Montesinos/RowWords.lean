/-
Rows of rational tangle words and their closures.
-/
import Canon.Bridge.Proofs.Montesinos.RationalWords
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Rotate
import Mathlib.Data.Rat.Floor

/-!
# Rows of rational tangle words

A row of rational tangles is the same as the row of the fractional parts of their fractions with
one horizontal band, of as many crossings as the integral parts add up to, on the right.  Closed
up, the row may be shifted cyclically and read backwards.

## Main definitions

* `Canon.UnorientedWord.IsRowOf`: a row of tangles of given fractions.

## Main results

* `Canon.UnorientedWord.same_closeWord_rows`: closed rows with matching invariants are the same.
-/

namespace Canon.UnorientedWord

open UnorientedSlicedTangle

/-- The sum of a list of tangle words. -/
def rowWord (As : List (List UnorientedSlice)) : List UnorientedSlice :=
  As.foldr addWord (platOf [])

/-- A word from the empty line to four ends is a tangle of the fraction `x`. -/
def IsTangleOf (x : ℚ) (A : List UnorientedSlice) : Prop :=
  IsPath 0 A 4 ∧ IsRational (x.den, x.num) A

/-- The word `A` is a row of tangles of the fractions `r`. -/
def IsRowOf (r : List ℚ) (A : List UnorientedSlice) : Prop :=
  ∃ As, List.Forall₂ IsTangleOf r As ∧ A = rowWord As

/-- A horizontal band of crossings. -/
def bandWord (n : ℤ) : List UnorientedSlice :=
  (fun A => addWord A (platOf [(1, decide (n < 0))]))^[n.natAbs] (platOf [])

theorem isPath_rowWord : ∀ {r : List ℚ} {As : List (List UnorientedSlice)},
    List.Forall₂ IsTangleOf r As → IsPath 0 (rowWord As) 4
  | _, _, .nil => isPath_platOf []
  | _, _, .cons h hs => isPath_addWord h.1 (isPath_rowWord hs)

theorem IsRowOf.isPath {r : List ℚ} {A : List UnorientedSlice} (h : IsRowOf r A) :
    IsPath 0 A 4 :=
  let ⟨_, hs, e⟩ := h
  e ▸ isPath_rowWord hs

theorem isPath_bandWord (n : ℤ) : IsPath 0 (bandWord n) 4 := by
  rw [bandWord]
  generalize n.natAbs = k
  induction k with
  | zero => exact isPath_platOf []
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isPath_addWord ih (isPath_platOf _)

/-- A band on either side of a rational tangle moves its fraction by its length. -/
theorem IsRational.addWord_bandWord {q p : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A)
    (hA : IsPath 0 A 4) (n : ℤ) :
    IsRational (q, p + n * q) (addWord A (bandWord n)) ∧
      IsRational (q, p + n * q) (addWord (bandWord n) A) := by
  obtain ⟨o, k, hn, hB⟩ : ∃ (o : Bool) (k : ℕ), (n = (bif o then -(k : ℤ) else k)) ∧
      bandWord n = (fun A => addWord A (platOf [(1, o)]))^[k] (platOf []) := by
    refine ⟨decide (n < 0), n.natAbs, ?_, rfl⟩
    rcases lt_or_ge n 0 with hn | hn
    · simp [hn, abs_of_neg hn]
    · simp [not_lt.2 hn, abs_of_nonneg hn]
  rw [hB, hn]
  clear hn hB n
  induction k generalizing p A with
  | zero =>
    cases o <;> simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, cond_true,
      cond_false, zero_mul, add_zero] <;>
      exact ⟨h.of_same (same_addWord_right_zero hA).symm, h.of_same (same_addWord_left_zero hA).symm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hI : IsPath 0 ((fun A => UnorientedWord.addWord A (platOf [(1, o)]))^[k] (platOf [])) 4 := by
      clear ih
      induction k with
      | zero => exact isPath_platOf []
      | succ k ih' =>
        rw [Function.iterate_succ_apply']
        exact isPath_addWord ih' (isPath_platOf _)
    obtain ⟨h₁, -⟩ := ih h hA
    obtain ⟨h₂, h₃⟩ := h₁.addWord_crossing (isPath_addWord hA hI) o
    obtain ⟨h₄, h₅⟩ := h.addWord_crossing hA o
    obtain ⟨-, h₆⟩ := ih h₅ (isPath_addWord (isPath_platOf _) hA)
    have e : (p + (bif o then -((k + 1 : ℕ) : ℤ) else ((k + 1 : ℕ) : ℤ)) * q) =
        bif o then (p + (bif o then -(k : ℤ) else k) * q) - q
        else (p + (bif o then -(k : ℤ) else k) * q) + q := by
      cases o <;> push_cast <;> simp <;> ring
    have e' : (p + (bif o then -((k + 1 : ℕ) : ℤ) else ((k + 1 : ℕ) : ℤ)) * q) =
        (bif o then p - q else p + q) + (bif o then -(k : ℤ) else k) * q := by
      cases o <;> push_cast <;> simp <;> ring
    refine ⟨?_, ?_⟩
    · rw [e]
      exact h₂.of_same (same_addWord_assoc hA hI (isPath_platOf _))
    · rw [e']
      exact h₆.of_same (same_addWord_assoc hI (isPath_platOf _) hA).symm

/-- A band is the tangle of an integer. -/
theorem isTangleOf_bandWord (n : ℤ) : IsTangleOf n (bandWord n) := by
  refine ⟨isPath_bandWord n, ?_⟩
  have h := (isRational_zero.addWord_bandWord (isPath_platOf []) n).1.of_same
    (same_addWord_left_zero (isPath_bandWord n))
  simpa using h

/-- Two minima side by side are the tangle of zero. -/
theorem isTangleOf_zero : IsTangleOf 0 (platOf []) :=
  ⟨isPath_platOf [], isRational_zero⟩

theorem IsTangleOf.same {x : ℚ} {A B : List UnorientedSlice} (hA : IsTangleOf x A)
    (hB : IsTangleOf x B) : Same 4 A B :=
  hA.2.same hB.2

/-- A band added to the tangle of `x` on either side gives the tangle of `x + n`. -/
theorem IsTangleOf.add_band {x : ℚ} {A : List UnorientedSlice} (h : IsTangleOf x A) (n : ℤ) :
    IsTangleOf (x + n) (addWord A (bandWord n)) ∧
      IsTangleOf (x + n) (addWord (bandWord n) A) := by
  have e : (((x + n).den : ℤ), (x + n).num) = ((x.den : ℤ), x.num + n * x.den) := by
    have h : (((x + n).num : ℤ) : ℚ) = ((x.num + n * x.den : ℤ) : ℚ) := by
      rw [← Rat.mul_den_eq_num, Rat.add_intCast_den, add_mul, Rat.mul_den_eq_num]
      push_cast
      rfl
    rw [Rat.add_intCast_den, Int.cast_inj.1 h]
  obtain ⟨h₁, h₂⟩ := h.2.addWord_bandWord h.1 n
  exact ⟨⟨isPath_addWord h.1 (isPath_bandWord n), e ▸ h₁⟩,
    ⟨isPath_addWord (isPath_bandWord n) h.1, e ▸ h₂⟩⟩

/-- A tangle of `x` is one of its fractional part with a band of its integral part. -/
theorem IsTangleOf.exists_fract {x : ℚ} {A : List UnorientedSlice} (h : IsTangleOf x A) :
    ∃ B, IsTangleOf (Int.fract x) B ∧ Same 4 A (addWord B (bandWord ⌊x⌋)) := by
  refine ⟨addWord A (bandWord (-⌊x⌋)), ?_, ?_⟩
  · simpa [Int.fract, sub_eq_add_neg] using (h.add_band (-⌊x⌋)).1
  · refine h.same ?_
    have := (((h.add_band (-⌊x⌋)).1).add_band ⌊x⌋).1
    simpa using this

/-- Rows of one list of fractions are the same. -/
theorem IsRowOf.same {r : List ℚ} {A B : List UnorientedSlice} (hA : IsRowOf r A)
    (hB : IsRowOf r B) : Same 4 A B := by
  obtain ⟨As, hAs, rfl⟩ := hA
  obtain ⟨Bs, hBs, rfl⟩ := hB
  induction hAs generalizing Bs with
  | nil => cases hBs; exact .refl _ _
  | cons h hs ih =>
    cases hBs with
    | cons h' hs' => exact Same.addWord (h.same h') (ih _ hs') h'.1 (isPath_rowWord hs)

theorem IsRowOf.cons {x : ℚ} {r : List ℚ} {A B : List UnorientedSlice} (hA : IsTangleOf x A)
    (hB : IsRowOf r B) : IsRowOf (x :: r) (addWord A B) :=
  let ⟨As, hAs, e⟩ := hB
  ⟨A :: As, .cons hA hAs, by rw [e]; rfl⟩

theorem isRowOf_nil : IsRowOf [] (platOf []) := ⟨[], .nil, rfl⟩

theorem IsRowOf.exists_cons {x : ℚ} {r : List ℚ} {C : List UnorientedSlice}
    (h : IsRowOf (x :: r) C) : ∃ A B, IsTangleOf x A ∧ IsRowOf r B ∧ C = addWord A B := by
  obtain ⟨As, hAs, rfl⟩ := h
  cases hAs with
  | cons hA hs => exact ⟨_, _, hA, ⟨_, hs, rfl⟩, rfl⟩

/-- Rows put side by side make a row. -/
theorem IsRowOf.append : ∀ {r s : List ℚ} {A B : List UnorientedSlice}, IsRowOf r A →
    IsRowOf s B → ∃ C, IsRowOf (r ++ s) C ∧ Same 4 (addWord A B) C
  | [], s, A, B, hA, hB => by
    obtain ⟨As, hAs, rfl⟩ := hA
    cases hAs
    exact ⟨B, hB, same_addWord_left_zero hB.isPath⟩
  | x :: r, s, A, B, hA, hB => by
    obtain ⟨A₁, A₂, h₁, h₂, rfl⟩ := hA.exists_cons
    obtain ⟨C, hC, hs⟩ := h₂.append hB
    exact ⟨_, hC.cons h₁, (same_addWord_assoc h₁.1 h₂.isPath hB.isPath).trans
      (Same.addWord (.refl _ _) hs h₁.1 (isPath_addWord h₂.isPath hB.isPath))⟩

/-- A band passes through a row. -/
theorem IsRowOf.comm_band : ∀ {r : List ℚ} {A : List UnorientedSlice}, IsRowOf r A → ∀ n : ℤ,
    Same 4 (addWord (bandWord n) A) (addWord A (bandWord n))
  | [], A, hA, n => by
    obtain ⟨As, hAs, rfl⟩ := hA
    cases hAs
    exact (same_addWord_right_zero (isPath_bandWord n)).trans
      (same_addWord_left_zero (isPath_bandWord n)).symm
  | x :: r, A, hA, n => by
    obtain ⟨A₁, A₂, h₁, h₂, rfl⟩ := hA.exists_cons
    have pI := isPath_bandWord n
    refine (same_addWord_assoc pI h₁.1 h₂.isPath).symm.trans ?_
    refine (Same.addWord ((h₁.add_band n).2.same (h₁.add_band n).1) (.refl _ _)
      (isPath_addWord h₁.1 pI) h₂.isPath).trans ?_
    refine (same_addWord_assoc h₁.1 pI h₂.isPath).trans ?_
    refine (Same.addWord (.refl _ _) (h₂.comm_band n) h₁.1 (isPath_addWord pI h₂.isPath)).trans ?_
    exact (same_addWord_assoc h₁.1 h₂.isPath pI).symm

/-- A row is the row of the fractional parts with a band of the integral parts on the right. -/
theorem IsRowOf.exists_fract : ∀ {r : List ℚ} {A : List UnorientedSlice}, IsRowOf r A →
    ∃ B, IsRowOf (r.map Int.fract) B ∧
      Same 4 A (addWord B (bandWord (r.map Int.floor).sum))
  | [], A, hA => by
    obtain ⟨As, hAs, rfl⟩ := hA
    cases hAs
    exact ⟨_, isRowOf_nil, (same_addWord_right_zero (isPath_platOf [])).symm⟩
  | x :: r, A, hA => by
    obtain ⟨A₁, A₂, h₁, h₂, rfl⟩ := hA.exists_cons
    obtain ⟨F, hF, hxF⟩ := h₁.exists_fract
    obtain ⟨R, hR, hrR⟩ := h₂.exists_fract
    refine ⟨_, hR.cons hF, ?_⟩
    set k := ⌊x⌋ with hk
    set m := (r.map Int.floor).sum with hm
    have pk := isPath_bandWord k
    have pm := isPath_bandWord m
    refine (Same.addWord hxF hrR (isPath_addWord hF.1 pk) h₂.isPath).trans ?_
    refine (same_addWord_assoc hF.1 pk (isPath_addWord hR.isPath pm)).trans ?_
    have h₃ : Same 4 (addWord (bandWord k) (addWord R (bandWord m)))
        (addWord R (bandWord ((x :: r).map Int.floor).sum)) := by
      refine (same_addWord_assoc pk hR.isPath pm).symm.trans ?_
      refine (Same.addWord (hR.comm_band k) (.refl _ _) (isPath_addWord hR.isPath pk) pm).trans ?_
      refine (same_addWord_assoc hR.isPath pk pm).trans ?_
      refine Same.addWord (.refl _ _) ?_ hR.isPath (isPath_addWord pk pm)
      refine (((isTangleOf_bandWord m).add_band k).2).same ?_
      have := isTangleOf_bandWord ((x :: r).map Int.floor).sum
      simpa [hm, hk, add_comm] using this
    refine (Same.addWord (.refl _ _) h₃ hF.1 (isPath_addWord pk (isPath_addWord hR.isPath pm))).trans
      (same_addWord_assoc hF.1 hR.isPath (isPath_bandWord _)).symm

/-- A half turn reverses a row. -/
theorem IsRowOf.exists_reverse : ∀ {r : List ℚ} {A : List UnorientedSlice}, IsRowOf r A →
    ∃ B, IsRowOf r.reverse B ∧ Same 4 (turnWord (turnWord A)) B
  | [], A, hA => by
    obtain ⟨As, hAs, rfl⟩ := hA
    cases hAs
    exact ⟨_, isRowOf_nil, (isRational_zero.turnWord.turnWord.neg).same (by simpa using isRational_zero)⟩
  | x :: r, A, hA => by
    obtain ⟨A₁, A₂, h₁, h₂, rfl⟩ := hA.exists_cons
    obtain ⟨R, hR, hrR⟩ := h₂.exists_reverse
    have t₁ : IsTangleOf x (turnWord (turnWord A₁)) :=
      ⟨isPath_turnWord (isPath_turnWord h₁.1), by simpa using h₁.2.turnWord.turnWord.neg⟩
    have hs : IsRowOf [x] (addWord (turnWord (turnWord A₁)) (platOf [])) :=
      isRowOf_nil.cons t₁
    obtain ⟨C, hC, hRC⟩ := hR.append hs
    refine ⟨C, by simpa using hC, (same_turnWord_turnWord_addWord h₁.1 h₂.isPath).trans
      ((Same.addWord hrR (same_addWord_right_zero t₁.1).symm hR.isPath t₁.1).trans hRC)⟩

/-- A closed row with a band may be shifted cyclically. -/
theorem same_closeWord_rotate {r : List ℚ} {A B : List UnorientedSlice} (n : ℤ) (k : ℕ)
    (hA : IsRowOf r A) (hB : IsRowOf (r.rotate k) B) :
    Same 0 (closeWord (addWord A (bandWord n))) (closeWord (addWord B (bandWord n))) := by
  induction k generalizing B with
  | zero =>
    rw [List.rotate_zero] at hB
    exact (Same.addWord (hA.same hB) (.refl _ _) hB.isPath (isPath_bandWord n)).closeWord
  | succ k ih =>
    rcases hr : r.rotate k with - | ⟨x, s⟩
    · obtain rfl : r = [] := List.rotate_eq_nil_iff.1 hr
      rw [List.rotate_nil] at hB
      exact (Same.addWord (hA.same hB) (.refl _ _) hB.isPath (isPath_bandWord n)).closeWord
    rw [← List.rotate_rotate, hr, List.rotate_cons_succ, List.rotate_zero] at hB
    obtain ⟨T, hT⟩ : ∃ T, IsTangleOf x T := by
      have : x ∈ r := List.mem_rotate.1 (hr ▸ List.mem_cons_self)
      obtain ⟨As, hAs, -⟩ := hA
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem this
      exact ⟨_, (List.forall₂_iff_get.1 hAs).2 j hj (hAs.length_eq ▸ hj)⟩
    obtain ⟨S, hS⟩ : ∃ S, IsRowOf s S := by
      obtain ⟨As, hAs, -⟩ := hA
      refine ⟨_, ((As.rotate k).tail), ?_, rfl⟩
      have h : List.Forall₂ IsTangleOf (r.rotate k) (As.rotate k) := by
        rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod,
          ← hAs.length_eq]
        exact List.rel_append (List.forall₂_drop _ hAs) (List.forall₂_take _ hAs)
      rw [hr] at h
      cases hv : As.rotate k with
      | nil => rw [hv] at h; cases h
      | cons a as => rw [hv] at h; cases h with | cons _ h' => exact h'
    refine (ih (B := addWord T S) (hr ▸ hS.cons hT)).trans ?_
    have pI := isPath_bandWord n
    obtain ⟨C, hC, hSC⟩ := hS.append (isRowOf_nil.cons hT)
    refine ((same_addWord_assoc hT.1 hS.isPath pI).closeWord).trans ?_
    refine (same_closeWord_addWord_comm hT.1 (isPath_addWord hS.isPath pI)).trans ?_
    refine ((same_addWord_assoc hS.isPath pI hT.1).closeWord).trans ?_
    refine ((Same.addWord (.refl _ _) ((hT.add_band n).2.same (hT.add_band n).1) hS.isPath
      (isPath_addWord pI hT.1)).closeWord).trans ?_
    refine ((same_addWord_assoc hS.isPath hT.1 pI).symm.closeWord).trans ?_
    refine (Same.addWord ?_ (.refl _ _) hB.isPath pI).closeWord
    exact ((Same.addWord (.refl _ _) (same_addWord_right_zero hT.1).symm hS.isPath hT.1).trans
      hSC).trans (hC.same hB)

/-- A closed row with a band may be read backwards. -/
theorem same_closeWord_reverse {r : List ℚ} {A : List UnorientedSlice} (n : ℤ)
    (hA : IsRowOf r A) : ∃ B, IsRowOf r.reverse B ∧
      Same 0 (closeWord (addWord A (bandWord n))) (closeWord (addWord B (bandWord n))) := by
  obtain ⟨B, hB, hAB⟩ := hA.exists_reverse
  have pI := isPath_bandWord n
  have hI : Same 4 (turnWord (turnWord (bandWord n))) (bandWord n) :=
    IsRational.same (by simpa using (isTangleOf_bandWord n).2.turnWord.turnWord.neg)
      (by simpa using (isTangleOf_bandWord n).2)
  refine ⟨B, hB, (same_closeWord_turnWord_turnWord (isPath_addWord hA.isPath pI)).symm.trans ?_⟩
  refine (((same_turnWord_turnWord_addWord hA.isPath pI).trans
    (Same.addWord hI hAB pI (isPath_turnWord (isPath_turnWord hA.isPath)))).closeWord).trans ?_
  exact same_closeWord_addWord_comm pI hB.isPath

private theorem sum_floor_add_sum_fract : ∀ l : List ℚ,
    ((l.map Int.floor).sum : ℚ) + (l.map Int.fract).sum = l.sum
  | [] => by simp
  | x :: l => by
    have := sum_floor_add_sum_fract l
    have hx := Int.floor_add_fract x
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    linarith

/-- **Closed rows with matching invariants are the same.** -/
theorem same_closeWord_rows {e e' : ℤ} {r r' : List ℚ} {A A' : List UnorientedSlice}
    (hA : IsRowOf (r ++ [(e : ℚ)]) A) (hA' : IsRowOf (r' ++ [(e' : ℚ)]) A')
    (hsum : (e : ℚ) + r.sum = (e' : ℚ) + r'.sum)
    (hσ : (r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract)) :
    Same 0 (closeWord A) (closeWord A') := by
  have norm : ∀ {e : ℤ} {r : List ℚ} {A : List UnorientedSlice}, IsRowOf (r ++ [(e : ℚ)]) A →
      ∃ B, IsRowOf (r.map Int.fract) B ∧
        Same 0 (closeWord A) (closeWord (addWord B (bandWord (e + (r.map Int.floor).sum)))) := by
    intro e r A hA
    obtain ⟨C, hC, hAC⟩ := hA.exists_fract
    have hC' : IsRowOf (r.map Int.fract ++ [0]) C := by simpa using hC
    obtain ⟨Cs, hCs, rfl⟩ := hC'
    obtain ⟨Fs, Zs, hFs, hZs, rfl⟩ : ∃ Fs Zs, List.Forall₂ IsTangleOf (r.map Int.fract) Fs ∧
        List.Forall₂ IsTangleOf [0] Zs ∧ Cs = Fs ++ Zs :=
      ⟨Cs.take (r.map Int.fract).length, Cs.drop (r.map Int.fract).length,
        by simpa using List.forall₂_take (r.map Int.fract).length hCs,
        by simpa using List.forall₂_drop (r.map Int.fract).length hCs,
        (List.take_append_drop _ _).symm⟩
    have hF : IsRowOf (r.map Int.fract) (rowWord Fs) := ⟨_, hFs, rfl⟩
    obtain ⟨D, hD, hFD⟩ := hF.append (isRowOf_nil.cons isTangleOf_zero)
    refine ⟨_, hF, (Same.closeWord (hAC.trans ?_))⟩
    have e₁ : Same 4 (rowWord (Fs ++ Zs)) (rowWord Fs) :=
      (IsRowOf.same ⟨_, hCs, rfl⟩ hD).trans (hFD.symm.trans
        ((Same.addWord (.refl _ _) (same_addWord_right_zero (isPath_platOf [])) hF.isPath
          (isPath_addWord (isPath_platOf []) (isPath_platOf []))).trans
          (same_addWord_right_zero hF.isPath)))
    simpa [add_comm] using Same.addWord e₁ (.refl _ _) hF.isPath (isPath_bandWord _)
  obtain ⟨B, hB, hAB⟩ := norm hA
  obtain ⟨B', hB', hAB'⟩ := norm hA'
  have hperm : (r.map Int.fract).Perm (r'.map Int.fract) :=
    hσ.elim List.IsRotated.perm fun h => (List.reverse_perm _).symm.trans h.perm
  have hE : e + (r.map Int.floor).sum = e' + (r'.map Int.floor).sum := by
    have h₁ := sum_floor_add_sum_fract r
    have h₂ := sum_floor_add_sum_fract r'
    have h₃ := hperm.sum_eq
    have : ((e + (r.map Int.floor).sum : ℤ) : ℚ) = ((e' + (r'.map Int.floor).sum : ℤ) : ℚ) := by
      rw [Int.cast_add, Int.cast_add]
      linarith
    exact_mod_cast this
  rw [← hE] at hAB'
  refine hAB.trans (Same.trans ?_ hAB'.symm)
  rcases hσ with h | h
  · obtain ⟨k, hk⟩ := h
    exact same_closeWord_rotate _ k hB (hk ▸ hB')
  · obtain ⟨k, hk⟩ := h
    obtain ⟨R, hR, hBR⟩ := same_closeWord_reverse (e + (r.map Int.floor).sum) hB
    exact hBR.trans (same_closeWord_rotate _ k hR (hk ▸ hB'))

end Canon.UnorientedWord
