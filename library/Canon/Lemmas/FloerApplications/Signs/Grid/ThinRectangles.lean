/-
Products of a function on empty rectangles around the thin annuli of a toroidal grid.
-/
import Canon.Lemmas.Grid.Gauge
import Canon.Lemmas.Grid.Juxt
import Mathlib.GroupTheory.Perm.Sign

/-!
# Thin annuli of a function that respects squares

Let `T` attach a unit to every empty rectangle so that the products along the two decompositions
of a domain agree.  Left multiplication by a transposition of adjacent rows and right
multiplication by a transposition of adjacent columns commute, so the product of `T` around a thin
annulus does not depend on the state, and the products over all the columns and over all the rows
agree.  This is why the two systems of signs of a torus diagram differ by a function on the cells
(compare Manolescu, Ozsváth, Szabó and Thurston, Section 4, and Sarkar, *A note on sign
conventions in link Floer homology*).

## Main definitions

* `FarFloer.Signs.IsSquareFlat`: the products along the two decompositions of a domain agree.
* `FarFloer.Signs.colValue`, `FarFloer.Signs.rowValue`: the products around the thin annuli.

## Main results

* `FarFloer.Signs.IsSquareFlat.mul_colPair`, `FarFloer.Signs.IsSquareFlat.mul_rowPair`: they do
  not depend on the state.
* `FarFloer.Signs.IsSquareFlat.prod_colValue_eq_prod_rowValue`: their products agree.
-/

namespace FarFloer.Signs

open Equiv Grid

variable {n : ℕ}

/-- A function on empty rectangles respects squares when its products along the two
decompositions of a domain agree. -/
def IsSquareFlat (T : EmptyRectB n → ℤˣ) : Prop :=
  ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
    r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
    juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup → T r₁ * T r₂ = T r₁' * T r₂'

variable (hn : 2 ≤ n)

/-- The rectangle from `x` of width one to the right of the vertical circle `i`. -/
abbrev colRect (x : Perm (Fin n)) (i : Fin n) : EmptyRectB n :=
  (colPair hn x i).1

/-- The rectangle from `x` of height one above the horizontal circle `c`. -/
abbrev rowRect (x : Perm (Fin n)) (c : Fin n) : EmptyRectB n :=
  (rowPair hn x c).1

/-- The final state of a rectangle of height one. -/
theorem rowRect_tgt (x : Perm (Fin n)) (c : Fin n) :
    (rowRect hn x c).tgt = swap c (finRotate n c) * x := by
  show x * swap (x.symm c) (x.symm (finRotate n c)) = _
  rw [Grid.mul_swap_eq_swap_mul, apply_symm_apply, apply_symm_apply]

/-- The second rectangle of a row is of height one as well. -/
theorem rowPair_snd (x : Perm (Fin n)) (c : Fin n) :
    (rowPair hn x c).2 = rowRect hn (swap c (finRotate n c) * x) c := by
  refine EmptyRectB.ext_cols (rowRect_tgt hn x c) ?_ ?_
  · show x.symm (finRotate n c) = (swap c (finRotate n c) * x).symm c
    simp [Equiv.eq_symm_apply]
  · show x.symm c = (swap c (finRotate n c) * x).symm (finRotate n c)
    simp [Equiv.eq_symm_apply]

/-- A rectangle that is one cell is the one of width one and the one of height one. -/
theorem colRect_eq_rowRect {x : Perm (Fin n)} {i c : Fin n} (h : x i = c)
    (h' : x (finRotate n i) = finRotate n c) : colRect hn x i = rowRect hn x c := by
  refine EmptyRectB.ext_cols rfl ?_ ?_
  · show i = x.symm c
    rw [← h, symm_apply_apply]
  · show finRotate n i = x.symm (finRotate n c)
    rw [← h', symm_apply_apply]

/-- Exchanging two adjacent points changes the indicator of an arc with other ends at one cell. -/
theorem arcInd_swap (hn : 2 ≤ n) {a b c : Fin n}
    (h : ¬ (a = c ∧ b = finRotate n c)) (h' : ¬ (a = finRotate n c ∧ b = c)) (l : Fin n) :
    arcInd (swap c (finRotate n c) a) (swap c (finRotate n c) b) l =
      arcInd a b l + arcInd c (finRotate n c) l *
        ((if b = c then 1 else 0) - (if b = finRotate n c then 1 else 0) -
          (if a = c then 1 else 0) + (if a = finRotate n c then 1 else 0)) := by
  have hv := coe_finRotate_eq c
  have hne := (finRotate_ne_self hn (a := c)).symm
  generalize finRotate n c = d at *
  simp only [swap_apply_def, arcInd, InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff] at *
  split_ifs at hv ⊢ <;> omega

section

variable {hn} {T : EmptyRectB n → ℤˣ}

/-- The steps by a column and by a row commute. -/
theorem IsSquareFlat.comm (hT : IsSquareFlat T) {x : Perm (Fin n)} {i c : Fin n}
    (hne : x * swap i (finRotate n i) ≠ swap c (finRotate n c) * x) :
    T (colRect hn x i) * T (rowRect hn (x * swap i (finRotate n i)) c) =
      T (rowRect hn x c) * T (colRect hn (swap c (finRotate n c) * x) i) := by
  set i' := finRotate n i with hi'
  set c' := finRotate n c with hc'
  have hii : i ≠ i' := (finRotate_ne_self hn).symm
  have hcc : c ≠ c' := (finRotate_ne_self hn).symm
  have h1 : ¬ (x i = c ∧ x i' = c') := fun ⟨e, e'⟩ =>
    hne (by rw [← e, ← e', ← Grid.mul_swap_eq_swap_mul])
  have h2 : ¬ (x i = c' ∧ x i' = c) := fun ⟨e, e'⟩ =>
    hne (by rw [← e, ← e', swap_comm (x i'), ← Grid.mul_swap_eq_swap_mul])
  have hp : ¬ (x.symm c = i ∧ x.symm c' = i') := fun ⟨e, e'⟩ =>
    h1 ⟨((symm_apply_eq x).1 e).symm, ((symm_apply_eq x).1 e').symm⟩
  have hp' : ¬ (x.symm c = i' ∧ x.symm c' = i) := fun ⟨e, e'⟩ =>
    h2 ⟨((symm_apply_eq x).1 e').symm, ((symm_apply_eq x).1 e).symm⟩
  refine hT _ _ _ _ rfl (rowRect_tgt hn x c) rfl ?_ ?_ ?_
  · rw [rowRect_tgt]
    exact (mul_assoc _ _ _).symm
  · funext p
    have hA := arcInd_swap hn h1 h2 p.2
    have hB := arcInd_swap hn hp hp' p.1
    simp only [symm_apply_eq, @eq_comm _ c, @eq_comm _ c', ← hi', ← hc'] at hA hB
    simp only [juxt, Pi.add_apply, RectB.chain_apply]
    show arcInd i i' p.1 * arcInd (x i) (x i') p.2 +
      arcInd ((x * swap i i').symm c) ((x * swap i i').symm c') p.1 *
        arcInd ((x * swap i i') ((x * swap i i').symm c))
          ((x * swap i i') ((x * swap i i').symm c')) p.2 =
      arcInd (x.symm c) (x.symm c') p.1 * arcInd (x (x.symm c)) (x (x.symm c')) p.2 +
        arcInd i i' p.1 * arcInd ((swap c c' * x) i) ((swap c c' * x) i') p.2
    have e : ∀ d, (x * swap i i').symm d = swap i i' (x.symm d) := fun d => by
      rw [symm_apply_eq]; simp
    simp only [apply_symm_apply, e, Perm.mul_apply, swap_apply_self]
    rw [hA, hB]
    ring
  · have hxs := ne_mul_swap x hii
    have hxt : x ≠ swap c c' * x := by
      intro h
      have h0 := DFunLike.congr_fun h (x.symm c)
      simp only [Perm.mul_apply, apply_symm_apply, swap_apply_left] at h0
      exact hcc h0
    refine nodup_of_ne ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun h => hxs (congrArg EmptyRectB.src h)
    · exact fun h => hne ((congrArg EmptyRectB.tgt h).trans (rowRect_tgt hn x c))
    · exact fun h => hxt (congrArg EmptyRectB.src h)
    · exact fun h => hxs (congrArg EmptyRectB.src h).symm
    · exact fun h => hne (congrArg EmptyRectB.src h)
    · exact fun h => hxt (congrArg EmptyRectB.src h)

/-- A function on permutations unchanged by the transpositions of adjacent elements on the left is
constant. -/
theorem apply_eq_apply_one {α : Type*} (f : Perm (Fin n) → α)
    (h : ∀ x c, f (swap c (finRotate n c) * x) = f x) (x : Perm (Fin n)) : f x = f 1 := by
  cases n with
  | zero => rw [Subsingleton.elim x 1]
  | succ m =>
    induction x using Submonoid.induction_of_closure_eq_top_left
      (Perm.mclosure_swap_castSucc_succ m) with
    | one => rfl
    | mul_left s hs y hy =>
      obtain ⟨k, rfl⟩ := hs
      have e : finRotate (m + 1) k.castSucc = k.succ := by
        ext
        rw [coe_finRotate_eq, if_neg (by simp; omega)]
        simp
      have := h y k.castSucc
      rw [e] at this
      exact this.trans hy

variable (hn T) in
/-- The product of `T` around the column to the right of `i`, at the identity. -/
def colValue (i : Fin n) : ℤˣ :=
  T (colPair hn 1 i).1 * T (colPair hn 1 i).2

variable (hn T) in
/-- The product of `T` around the row above `c`, at the identity. -/
def rowValue (c : Fin n) : ℤˣ :=
  T (rowPair hn 1 c).1 * T (rowPair hn 1 c).2

/-- Two commuting squares of units. -/
theorem units_mul_eq_of_mul_eq {a a' b b' d d' : ℤˣ} (h : a * b = b' * d) (h' : a' * b' = b * d') :
    d * d' = a * a' := by
  revert a a' b b' d d'; decide

/-- The product around a column does not depend on the state. -/
theorem IsSquareFlat.mul_colPair (hT : IsSquareFlat T) (x : Perm (Fin n)) (i : Fin n) :
    T (colPair hn x i).1 * T (colPair hn x i).2 = colValue hn T i := by
  refine apply_eq_apply_one (fun x => T (colPair hn x i).1 * T (colPair hn x i).2)
    (fun x c => ?_) x
  show T (colRect hn (swap c (finRotate n c) * x) i) *
      T (colRect hn (swap c (finRotate n c) * x * swap i (finRotate n i)) i) =
    T (colRect hn x i) * T (colRect hn (x * swap i (finRotate n i)) i)
  by_cases h : x * swap i (finRotate n i) = swap c (finRotate n c) * x
  · rw [← h, mul_assoc, swap_mul_self, mul_one, mul_comm]
  · have h1 := hT.comm (hn := hn) h
    have h2 := hT.comm (hn := hn) (x := x * swap i (finRotate n i)) (i := i) (c := c) (by
      rw [mul_assoc, swap_mul_self, mul_one]
      intro e
      apply h
      conv_rhs => rw [e, swap_mul_self_mul])
    rw [mul_assoc x, swap_mul_self, mul_one, ← mul_assoc] at h2
    exact units_mul_eq_of_mul_eq h1 h2

/-- The product around a row does not depend on the state. -/
theorem IsSquareFlat.mul_rowPair (hT : IsSquareFlat T) (x : Perm (Fin n)) (c : Fin n) :
    T (rowPair hn x c).1 * T (rowPair hn x c).2 = rowValue hn T c := by
  have key := apply_eq_apply_one
    (fun x : Perm (Fin n) => T (rowPair hn x⁻¹ c).1 * T (rowPair hn x⁻¹ c).2) (fun y i => ?_) x⁻¹
  · simpa [rowValue] using key
  · obtain ⟨x, rfl⟩ : ∃ x, y = x⁻¹ := ⟨y⁻¹, (inv_inv y).symm⟩
    simp only [mul_inv_rev, inv_inv, swap_inv, rowPair_snd]
    show T (rowRect hn (x * swap i (finRotate n i)) c) * _ = T (rowRect hn x c) * _
    by_cases h : x * swap i (finRotate n i) = swap c (finRotate n c) * x
    · rw [h, swap_mul_self_mul, mul_comm]
    · have h1 := hT.comm (hn := hn) h
      have h2 := hT.comm (hn := hn) (x := swap c (finRotate n c) * x) (i := i) (c := c) (by
        rw [swap_mul_self_mul]
        intro e
        apply h
        nth_rw 1 [← e]
        rw [mul_assoc, swap_mul_self, mul_one])
      rw [swap_mul_self_mul, mul_assoc (swap c _)] at h2
      refine units_mul_eq_of_mul_eq (b := T (colRect hn (swap c (finRotate n c) * x) i))
        (b' := T (colRect hn x i)) ?_ ?_
      · rw [← h1]
      · rw [h2, mul_comm]

/-! ### Moving one point along its column -/

/-- The value at `j` is moved up by `k` rows, the ones passed are moved down by one. -/
def movedState (j : Fin n) : ℕ → Perm (Fin n)
  | 0 => 1
  | k + 1 => swap ((finRotate n)^[k] j) ((finRotate n)^[k + 1] j) * movedState j k

/-- The iterates of the cyclic successor. -/
theorem coe_iterate_finRotate (j : Fin n) : ∀ k ≤ n,
    (((finRotate n)^[k] j : Fin n) : ℕ) = if (j : ℕ) + k < n then (j : ℕ) + k else j + k - n := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have := j.isLt
    rw [Function.iterate_succ_apply', coe_finRotate_eq, ih (Nat.le_of_succ_le hk)]
    split_ifs <;> omega

/-- Different small iterates differ. -/
theorem iterate_finRotate_ne (j : Fin n) {k m : ℕ} (hkm : k < m) (hm : m < n) :
    (finRotate n)^[k] j ≠ (finRotate n)^[m] j := fun h => by
  have h0 := congrArg Fin.val h
  rw [coe_iterate_finRotate j k (by omega), coe_iterate_finRotate j m hm.le] at h0
  have := j.isLt
  split_ifs at h0 <;> omega

/-- The moved point. -/
theorem movedState_apply_self (j : Fin n) : ∀ k, movedState j k j = (finRotate n)^[k] j
  | 0 => rfl
  | k + 1 => by rw [movedState, Perm.mul_apply, movedState_apply_self j k, swap_apply_left]

/-- The points not yet passed stay. -/
theorem movedState_apply_iterate (j : Fin n) {k m : ℕ} (hkm : k < m) (hm : m < n) :
    movedState j k ((finRotate n)^[m] j) = (finRotate n)^[m] j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [movedState, Perm.mul_apply, ih (by omega), swap_apply_of_ne_of_ne
      (iterate_finRotate_ne j (by omega) hm).symm (iterate_finRotate_ne j hkm hm).symm]

/-- Starting one column earlier is one step along the columns. -/
theorem movedState_succ (i : Fin n) : ∀ k,
    movedState i (k + 1) = movedState (finRotate n i) k * swap i (finRotate n i)
  | 0 => by simp [movedState]
  | k + 1 => by
    rw [movedState, movedState_succ i k, movedState.eq_2 (finRotate n i) k, mul_assoc]
    rfl

/-- The cyclic successor has order `n`. -/
theorem iterate_finRotate_self (i : Fin n) : (finRotate n)^[n] i = i := by
  refine Fin.ext ?_
  rw [coe_iterate_finRotate i n le_rfl, if_neg (by omega), Nat.add_sub_cancel]

include hn in
/-- The cyclic shift does not depend on the column from which it is built. -/
theorem movedState_sub_one (i : Fin n) :
    movedState i (n - 1) = movedState (finRotate n i) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : (finRotate (m + 2))^[m + 1] (finRotate (m + 2) i) = i := iterate_finRotate_self i
  have h' : movedState (finRotate (m + 2) i) m i = i := by
    conv_lhs => arg 2; rw [← h]
    rw [movedState_apply_iterate _ (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1)), h]
  show movedState i (m + 1) = movedState (finRotate (m + 2) i) (m + 1)
  rw [movedState_succ, Grid.mul_swap_eq_swap_mul, h', movedState_apply_self, swap_comm, movedState,
    h]

/-- A product of products of neighbours telescopes. -/
theorem units_prod_range_mul_succ (P : ℕ → ℤˣ) : ∀ m,
    ∏ k ∈ Finset.range m, P k * P (k + 1) = P 0 * P m
  | 0 => by simp [Int.units_mul_self]
  | m + 1 => by
    rw [Finset.prod_range_succ, units_prod_range_mul_succ P m, mul_assoc, ← mul_assoc (P m),
      Int.units_mul_self, one_mul]

variable (hn T) in
/-- The rectangles of height one met while a point is moved up. -/
def stepValue (j : Fin n) (k : ℕ) : ℤˣ :=
  T (rowRect hn (movedState j k) ((finRotate n)^[k] j))

/-- Moving the right end of a rectangle of width one up by `K` rows. -/
theorem IsSquareFlat.colRect_movedState (hT : IsSquareFlat T) (i : Fin n) {K : ℕ}
    (hK : K + 2 ≤ n) :
    T (colRect hn (movedState (finRotate n i) K) i) = T (colRect hn 1 i) *
      ∏ k ∈ Finset.range K, stepValue hn T (finRotate n i) k * stepValue hn T i (k + 1) := by
  induction K with
  | zero => simp [movedState]
  | succ K ih =>
    set j := finRotate n i
    set c := (finRotate n)^[K] j
    set x := movedState j K
    have hlast : (finRotate n)^[n - 1] j = i := by
      rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, iterate_finRotate_self]
    have hxi : x i = i := by
      conv_lhs => arg 2; rw [← hlast]
      rw [movedState_apply_iterate j (by omega) (by omega), hlast]
    have hne : x * swap i (finRotate n i) ≠ swap c (finRotate n c) * x := by
      intro e
      have h0 := DFunLike.congr_fun e i
      have h1 : i ≠ c := by
        rw [← hlast]; exact (iterate_finRotate_ne j (by omega) (by omega)).symm
      have h2 : i ≠ finRotate n c := by
        rw [← hlast, show finRotate n c = (finRotate n)^[K + 1] j from
          (Function.iterate_succ_apply' _ K j).symm]
        exact (iterate_finRotate_ne j (by omega) (by omega)).symm
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, hxi,
        swap_apply_of_ne_of_ne h1 h2, movedState_apply_self] at h0
      exact h1 h0.symm
    have h := hT.comm (hn := hn) hne
    rw [← movedState_succ] at h
    have e : movedState j (K + 1) = swap c (finRotate n c) * x := by
      rw [movedState, Function.iterate_succ_apply']
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega), e, mul_left_comm, stepValue,
      stepValue, Function.iterate_succ_apply, h, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **The products over all the columns and over all the rows agree.** -/
theorem IsSquareFlat.prod_colValue_eq_prod_rowValue (hT : IsSquareFlat T) :
    ∏ i, colValue hn T i = ∏ c, rowValue hn T c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set ν := finRotate (m + 2)
  set A := stepValue hn T
  set C : Fin (m + 2) → ℤˣ := fun i => T (colRect hn (movedState i (m + 1)) i)
  have hcol : ∀ i, colValue hn T i =
      A i 0 * (∏ k ∈ Finset.range m, A (ν i) k * A i (k + 1)) * C i := fun i => by
    rw [← hT.mul_colPair (movedState (ν i) m) i]
    show T (colRect hn (movedState (ν i) m) i) *
      T (colRect hn (movedState (ν i) m * swap i (ν i)) i) = _
    rw [← movedState_succ, hT.colRect_movedState i le_rfl,
      colRect_eq_rowRect hn (x := 1) (i := i) (c := i) rfl rfl]
    rfl
  have hrow : ∀ i, rowValue hn T (ν^[m] (ν i)) = A (ν i) m * C i := fun i => by
    rw [← hT.mul_rowPair (movedState (ν i) m) (ν^[m] (ν i)), rowPair_snd,
      ← Function.iterate_succ_apply' ν m]
    have hsub : movedState i (m + 1) = movedState (ν i) (m + 1) := movedState_sub_one (hn := hn) i
    have hcell : colRect hn (movedState i (m + 1)) i =
        rowRect hn (movedState i (m + 1)) (ν^[m] (ν i)) := by
      refine colRect_eq_rowRect hn (movedState_apply_self i (m + 1)) ?_
      rw [hsub, movedState_apply_self, Function.iterate_succ_apply']
    show T (rowRect hn (movedState (ν i) m) (ν^[m] (ν i))) *
      T (rowRect hn (movedState (ν i) (m + 1)) (ν^[m] (ν i))) = _
    rw [← hsub, ← hcell]
    rfl
  have hA : ∀ k, ∏ i, A (ν i) k = ∏ i, A i k := fun k => Equiv.prod_comp ν (A · k)
  have hbij : Function.Bijective fun i => ν^[m] (ν i) :=
    (ν.bijective.iterate m).comp ν.bijective
  rw [← Function.Bijective.prod_comp hbij (rowValue hn T)]
  simp only [hcol, hrow, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (t := Finset.range m), Finset.prod_comm (t := Finset.range m),
    ← Finset.prod_mul_distrib]
  simp only [hA]
  rw [units_prod_range_mul_succ fun k => ∏ i, A i k, ← mul_assoc, Int.units_mul_self, one_mul]

end

end FarFloer.Signs
