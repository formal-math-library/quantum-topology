/-
The determinant of a square matrix of integers, computed in polynomial time by fraction-free
elimination.
-/
import Canon.Lemmas.Complexity.PolyTime.NatDiff
import Canon.Lemmas.Complexity.PolyTime.TakeWhile
import Canon.Lemmas.Matrix.Bareiss
import Mathlib.Data.List.TakeWhile

/-!
# The determinant of an integer matrix in polynomial time

`Complexity.intDet` takes the list of the rows of a square matrix of integers, each integer
written with two natural numbers `(a, b)` that stand for `a - b` (`Complexity.NatDiff`), and
returns its determinant in normal form.  It runs as many rounds of fraction-free elimination
(Bareiss) as the matrix has rows: in a round the first row with a nonzero first entry `p` is
taken out, and an entry `b` of another row, with first entry `h`, under the entry `a` of that
row becomes `(p * b - h * a) / d`, where `d` is the pivot of the round before; the sign of the
result changes when an odd number of rows stand before the pivot row.  The divisions are exact
and all numbers stay polynomially long, because every entry of every round is a minor of the
matrix (`Canon/Lemmas/Matrix/Bareiss.lean`); so the rounds run in polynomial time
(`Complexity.PolyTime`).  A list that is not the list of the rows of a square matrix is first
made square.

* `Complexity.intDet`: the function.
* `Complexity.intDet_ofFn`: its value on the rows of a matrix is the determinant.
* `Complexity.polyTime_intDet`: it is computed in polynomial time.
-/

namespace Complexity

open PCode

variable {α : Type} [PCode α]

namespace IntDet

open NatDiff Bareiss

/-- The first entry of a row of integers, `0` for the empty row. -/
def rowHead (r : List NatDiff) : NatDiff :=
  r.head?.getD (0, 0)

/-- A row `r` after a round of fraction-free elimination with the pivot row `prow`, the pivot
`p` and the previous pivot `d`: the first entries are dropped, and an entry `b` of `r` under the
entry `a` of the pivot row becomes `(p * b - h * a) / d`, with `h` the first entry of `r`. -/
def newRow (d p : NatDiff) (prow r : List NatDiff) : List NatDiff :=
  List.zipWith (fun a b => quot (mulSub p b (rowHead r) a) d) prow.tail r.tail

/-- One round of fraction-free elimination on a sign, the previous pivot and the list of the
rows.  The first row with a nonzero first entry is the pivot row; it is taken out, the sign
changes when an odd number of rows stand before it, and the other rows are replaced by
`newRow`.  If every first entry vanishes, the rows are dropped and the pivot is set to `0`; if
there is no row left, nothing changes. -/
def round (s : Bool × NatDiff × List (List NatDiff)) : Bool × NatDiff × List (List NatDiff) :=
  bif (s.2.2.dropWhile fun r => isZero (rowHead r)).isEmpty then
    (s.1, bif s.2.2.isEmpty then s.2.1 else (0, 0), [])
  else
    (bif decide ((s.2.2.takeWhile fun r => isZero (rowHead r)).length % 2 = 1) then !s.1 else s.1,
      rowHead ((s.2.2.dropWhile fun r => isZero (rowHead r)).head?.getD []),
      ((s.2.2.takeWhile fun r => isZero (rowHead r)) ++
        (s.2.2.dropWhile fun r => isZero (rowHead r)).tail).map
        (newRow s.2.1 (rowHead ((s.2.2.dropWhile fun r => isZero (rowHead r)).head?.getD []))
          ((s.2.2.dropWhile fun r => isZero (rowHead r)).head?.getD [])))

/-- The list of rows made square: every row is cut or filled with zeros to the number of rows,
and every entry is put in normal form. -/
def square (rows : List (List NatDiff)) : List (List NatDiff) :=
  rows.map fun r => ((r ++ List.replicate rows.length (0, 0)).take rows.length).map norm

/-- The determinant of a square matrix of integers, given as the list of its rows, each integer
written with two natural numbers `(a, b)` that stand for `a - b`: as many rounds of fraction-free
elimination as there are rows, on the list made square; the result is the last pivot with the
sign of the row exchanges, written with two natural numbers of which one vanishes. -/
def _root_.Complexity.intDet (rows : List (List NatDiff)) : NatDiff :=
  bif (round^[rows.length] (false, (1, 0), square rows)).1 then
    NatDiff.neg (round^[rows.length] (false, (1, 0), square rows)).2.1
  else (round^[rows.length] (false, (1, 0), square rows)).2.1

/-- The first entry of a row is computed in polynomial time. -/
theorem polyTime_rowHead : PolyTime rowHead := by
  unfold rowHead
  fun_prop

/-- The first entry of a row computed in polynomial time is computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.rowHead {f : α → List NatDiff} (hf : PolyTime f) :
    PolyTime fun a => rowHead (f a) :=
  polyTime_rowHead.comp hf

/-- A row after a round is computed in polynomial time from the two pivots, the pivot row and
the row. -/
theorem polyTime_newRow : PolyTime fun x : NatDiff × NatDiff × List NatDiff × List NatDiff =>
    newRow x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold newRow
  fun_prop

/-- A row after a round is computed in polynomial time when the two pivots, the pivot row and
the row are. -/
@[fun_prop]
theorem PolyTime.newRow {d p : α → NatDiff} {prow r : α → List NatDiff} (hd : PolyTime d)
    (hp : PolyTime p) (hprow : PolyTime prow) (hr : PolyTime r) :
    PolyTime fun a => newRow (d a) (p a) (prow a) (r a) :=
  polyTime_newRow.comp (g := fun a => (d a, p a, prow a, r a)) (by fun_prop)

/-- A round of the elimination is computed in polynomial time. -/
theorem polyTime_round : PolyTime round := by
  unfold round
  fun_prop

/-- The list of rows made square is computed in polynomial time. -/
theorem polyTime_square : PolyTime square := by
  unfold square
  fun_prop

/-- The array of the integers of a list of rows, `0` outside the rows. -/
def arrZ (rows : List (List NatDiff)) (i j : ℕ) : ℤ :=
  ((rows.getD i []).getD j (0, 0)).val

/-- The array of the integers of a list of rows as rational numbers, `0` outside the rows. -/
def arr (rows : List (List NatDiff)) (i j : ℕ) : ℚ :=
  arrZ rows i j

/-- The member at the place `i` of a list without its member `x` is the member of the list at
the place to which bringing `x` to the front sends `i + 1`. -/
theorem getD_append_toFront {β : Type*} (pre post : List β) (x d : β) (i : ℕ) :
    (pre ++ post).getD i d = (pre ++ x :: post).getD (toFront pre.length (i + 1)) d := by
  rw [toFront_succ]
  by_cases h : i < pre.length
  · rw [if_pos h, List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (not_lt.1 h),
      List.getD_append_right _ _ _ _ (by omega)]
    have e : i + 1 - pre.length = (i - pre.length) + 1 := by omega
    rw [e, List.getD_cons_succ]

/-- The member of `pre ++ x :: post` at the place `pre.length` is `x`. -/
theorem getD_append_length {β : Type*} (pre post : List β) (x d : β) :
    (pre ++ x :: post).getD pre.length d = x := by
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

/-- The first entry of a row is its member at the place `0`, or `0`. -/
theorem rowHead_eq_getD (r : List NatDiff) : rowHead r = r.getD 0 (0, 0) := by
  cases r <;> rfl

/-- The member at the place `j` of the rest of a list is the member at the place `j + 1`. -/
theorem getD_tail {β : Type*} (l : List β) (j : ℕ) (d : β) :
    l.tail.getD j d = l.getD (j + 1) d := by
  cases l <;> simp

/-- The empty row stays empty in a round. -/
theorem newRow_nil (d p : NatDiff) (prow : List NatDiff) : newRow d p prow [] = [] := by
  simp [newRow]

/-- The length of a row after a round. -/
theorem length_newRow (d p : NatDiff) (prow r : List NatDiff) :
    (newRow d p prow r).length = min (prow.length - 1) (r.length - 1) := by
  simp [newRow]

/-- The entries of a row after a round. -/
theorem getD_newRow (d p : NatDiff) (prow r : List NatDiff) (j : ℕ) (h1 : j + 1 < prow.length)
    (h2 : j + 1 < r.length) :
    (newRow d p prow r).getD j (0, 0) =
      quot (mulSub p (r.getD (j + 1) (0, 0)) (r.getD 0 (0, 0)) (prow.getD (j + 1) (0, 0))) d := by
  have hj : j < (newRow d p prow r).length := by
    rw [length_newRow]
    omega
  rw [List.getD_eq_getElem _ _ hj]
  simp only [newRow, List.getElem_zipWith, rowHead_eq_getD]
  rw [← List.getD_eq_getElem _ (0, 0), ← List.getD_eq_getElem _ (0, 0), getD_tail, getD_tail]

/-- Either every row has a vanishing first entry, or the list of rows splits at the first row
whose first entry does not vanish. -/
theorem exists_split (rows : List (List NatDiff)) :
    (∀ r ∈ rows, isZero (rowHead r) = true) ∨
      ∃ pre prow post, rows = pre ++ prow :: post ∧ (∀ r ∈ pre, isZero (rowHead r) = true) ∧
        ¬ isZero (rowHead prow) = true := by
  induction rows with
  | nil => exact Or.inl (by simp)
  | cons r rs ih =>
    by_cases hr : isZero (rowHead r) = true
    · rcases ih with h | ⟨pre, prow, post, rfl, hpre, hprow⟩
      · exact Or.inl (by simpa [hr] using h)
      · exact Or.inr ⟨r :: pre, prow, post, rfl, by simpa [hr] using hpre, hprow⟩
    · exact Or.inr ⟨[], r, rs, rfl, by simp, hr⟩

/-- A round on rows whose first entries all vanish. -/
theorem round_of_forall (sg : Bool) (d : NatDiff) (rows : List (List NatDiff))
    (h : ∀ r ∈ rows, isZero (rowHead r) = true) :
    round (sg, d, rows) = (sg, bif rows.isEmpty then d else (0, 0), []) := by
  have hdw : rows.dropWhile (fun r => isZero (rowHead r)) = [] :=
    List.dropWhile_eq_nil_iff.2 h
  simp [round, hdw]

/-- A round on rows split at the first row whose first entry does not vanish. -/
theorem round_of_split (sg : Bool) (d : NatDiff) (pre post : List (List NatDiff))
    (prow : List NatDiff) (hpre : ∀ r ∈ pre, isZero (rowHead r) = true)
    (hprow : ¬ isZero (rowHead prow) = true) :
    round (sg, d, pre ++ prow :: post) =
      (bif decide (pre.length % 2 = 1) then !sg else sg, rowHead prow,
        (pre ++ post).map (newRow d (rowHead prow) prow)) := by
  have htw : (pre ++ prow :: post).takeWhile (fun r => isZero (rowHead r)) = pre := by
    rw [List.takeWhile_append_of_pos hpre,
      List.takeWhile_cons_of_neg (p := fun r => isZero (rowHead r)) hprow, List.append_nil]
  have hdw : (pre ++ prow :: post).dropWhile (fun r => isZero (rowHead r)) = prow :: post := by
    rw [List.dropWhile_append_of_pos hpre,
      List.dropWhile_cons_of_neg (p := fun r => isZero (rowHead r)) hprow]
  simp [round, htw, hdw]

/-- The state of the elimination after `l` rounds on the square list of rows `M`: the rows form
a square of the right size, all integers are in normal form, the pivot does not vanish, the
state is that of `l` rounds without search for a pivot on `M` with its rows rearranged, and the
determinant of `M` is read off the state. -/
structure Good (M : List (List NatDiff)) (l : ℕ)
    (s : Bool × NatDiff × List (List NatDiff)) : Prop where
  /-- There are `M.length - l` rows left. -/
  length : s.2.2.length = M.length - l
  /-- Each row has `M.length - l` entries. -/
  rowLength : ∀ r ∈ s.2.2, r.length = M.length - l
  /-- The pivot is in normal form. -/
  normD : s.2.1 = ofInt s.2.1.val
  /-- The entries are in normal form. -/
  normE : ∀ r ∈ s.2.2, ∀ e ∈ r, e = ofInt e.val
  /-- The pivot does not vanish. -/
  ne : s.2.1.val ≠ 0
  /-- The pivot and the entries are those of `l` rounds without search for a pivot, with
  non-vanishing pivots, on the array of `M` with its rows rearranged by some map. -/
  run : ∃ σ : ℕ → ℕ,
    (∀ l' < l, (step^[l'] ((1 : ℚ), fun i j => arr M (σ i) j)).2 0 0 ≠ 0) ∧
    (step^[l] ((1 : ℚ), fun i j => arr M (σ i) j)).1 = s.2.1.val ∧
    ∀ i j, i < M.length - l → j < M.length - l →
      (step^[l] ((1 : ℚ), fun i j => arr M (σ i) j)).2 i j = arr s.2.2 i j
  /-- The sign, the pivot `d` and the determinant of the rows give the determinant of `M`
  times a power of `d`. -/
  det : (if s.1 = true then -1 else 1 : ℚ) * s.2.1.val * (corner (arr s.2.2) (M.length - l)).det =
    (corner (arr M) M.length).det * (s.2.1.val : ℚ) ^ (M.length - l)

/-- The row of the array of `pre ++ prow :: post` at the index `pre.length` is `prow`. -/
theorem arr_append_length (pre post : List (List NatDiff)) (prow : List NatDiff) (j : ℕ) :
    arr (pre ++ prow :: post) pre.length j = ((prow.getD j (0, 0)).val : ℚ) := by
  simp only [arr, arrZ, getD_append_length]

/-- The entries of the array of `pre ++ prow :: post` with the row `prow` brought to the front
are, after the first row, those of `pre ++ post`. -/
theorem arr_append_toFront (pre post : List (List NatDiff)) (prow : List NatDiff) (i j : ℕ) :
    arr (pre ++ prow :: post) (toFront pre.length (i + 1)) j =
      ((((pre ++ post).getD i []).getD j (0, 0)).val : ℚ) := by
  simp only [arr, arrZ, ← getD_append_toFront]

/-- A round of the elimination keeps the invariant, or finds that the determinant vanishes. -/
theorem Good.round {M : List (List NatDiff)} {l : ℕ} {s : Bool × NatDiff × List (List NatDiff)}
    (h : Good M l s) (hl : l < M.length) :
    Good M (l + 1) (round s) ∨
      ((round s).2.2 = [] ∧ (round s).2.1 = (0, 0) ∧ (corner (arr M) M.length).det = 0) := by
  obtain ⟨sg, d, rows⟩ := s
  obtain ⟨m, hm⟩ : ∃ m, M.length - l = m + 1 := ⟨M.length - l - 1, by omega⟩
  have hm' : M.length - (l + 1) = m := by omega
  obtain ⟨hlen, hrow, hnD, hnE, hne, ⟨σ, hpiv, hfst, hsnd⟩, hdet⟩ := h
  dsimp only at hlen hrow hnD hnE hne hfst hsnd hdet
  rw [hm] at hlen hrow hsnd hdet
  have hneQ : (d.val : ℚ) ≠ 0 := Int.cast_ne_zero.2 hne
  rcases exists_split rows with hall | ⟨pre, prow, post, rfl, hpre, hprow⟩
  · right
    have hrows : rows.isEmpty = false := by
      cases rows with
      | nil => simp at hlen
      | cons _ _ => rfl
    rw [round_of_forall sg d rows hall, hrows]
    refine ⟨rfl, rfl, ?_⟩
    have hcol : ∀ i : Fin (m + 1), corner (arr rows) (m + 1) i 0 = 0 := by
      intro i
      have hi : (i : ℕ) < rows.length := by rw [hlen]; exact i.2
      have hz := hall _ (List.getElem_mem hi)
      rw [isZero_iff, rowHead_eq_getD] at hz
      simp only [corner, Matrix.of_apply, arr, arrZ, List.getD_eq_getElem _ _ hi]
      simpa using hz
    have hdet0 := Matrix.det_eq_zero_of_column_eq_zero (0 : Fin (m + 1)) hcol
    rw [hdet0, mul_zero] at hdet
    exact (mul_eq_zero.1 hdet.symm).resolve_right (pow_ne_zero _ hneQ)
  · left
    set z := pre.length with hz
    have hzm : z ≤ m := by
      simp only [List.length_append, List.length_cons] at hlen
      omega
    have hprowlen : prow.length = m + 1 := hrow prow (by simp)
    have hp : (rowHead prow).val ≠ 0 := fun h0 => hprow ((isZero_iff _).2 h0)
    rw [round_of_split sg d pre post prow hpre hprow]
    have hpQ : ((rowHead prow).val : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
    have hlen' : (pre ++ post).length = m := by
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    have hrow' : ∀ r ∈ pre ++ post, r.length = m + 1 := by
      intro r hr
      apply hrow
      rcases List.mem_append.1 hr with h1 | h1
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
    set A₀ : ℕ → ℕ → ℚ := fun i j => arr M (σ i) j with hA₀
    set σ' : ℕ → ℕ := fun i => σ (shift^[l] (toFront z) i) with hσ'
    set X : ℕ → ℕ → ℚ := fun i j => arr (pre ++ prow :: post) (toFront z i) j with hX
    have hA₀' : (fun i j => arr M (σ' i) j) =
        fun i j => A₀ (shift^[l] (toFront z) i) (shift^[l] id j) := by
      funext i j
      rw [iterate_shift_id]
      rfl
    have hR1 : step^[l] ((1 : ℚ), fun i j => arr M (σ' i) j) =
        ((d.val : ℚ), fun i j => (step^[l] ((1 : ℚ), A₀)).2 (toFront z i) j) := by
      rw [hA₀', iterate_step_comp_shift, hfst]
      rfl
    have hpiv' : ∀ l' < l + 1,
        (step^[l'] ((1 : ℚ), fun i j => arr M (σ' i) j)).2 0 0 ≠ 0 := by
      intro l' hl'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h1 | rfl
      · rw [hA₀', iterate_step_comp_shift_pivot l l' h1]
        exact hpiv l' h1
      · rw [hR1]
        simp only [toFront_zero]
        rw [hsnd z 0 (by omega) (by omega), arr_append_length, ← rowHead_eq_getD]
        exact hpQ
    have hR3 : ∀ i j, i < m → j < m →
        (step^[l + 1] ((1 : ℚ), fun i j => arr M (σ' i) j)).2 i j =
          (step ((d.val : ℚ), X)).2 i j := by
      intro i j hi hj
      have ht := toFront_succ_le z i
      rw [Function.iterate_succ_apply', hR1]
      change ((step^[l] ((1 : ℚ), A₀)).2 (toFront z 0) 0 *
          (step^[l] ((1 : ℚ), A₀)).2 (toFront z (i + 1)) (j + 1) -
        (step^[l] ((1 : ℚ), A₀)).2 (toFront z (i + 1)) 0 *
          (step^[l] ((1 : ℚ), A₀)).2 (toFront z 0) (j + 1)) / (d.val : ℚ) =
        (X 0 0 * X (i + 1) (j + 1) - X (i + 1) 0 * X 0 (j + 1)) / (d.val : ℚ)
      rw [toFront_zero, hsnd z 0 (by omega) (by omega),
        hsnd (toFront z (i + 1)) (j + 1) (by omega) (by omega),
        hsnd (toFront z (i + 1)) 0 (by omega) (by omega), hsnd z (j + 1) (by omega) (by omega)]
      rfl
    have hXval : ∀ i j, (step ((d.val : ℚ), X)).2 i j =
        (((prow.getD 0 (0, 0)).val : ℚ) *
            ((((pre ++ post).getD i []).getD (j + 1) (0, 0)).val : ℚ) -
          ((((pre ++ post).getD i []).getD 0 (0, 0)).val : ℚ) *
            ((prow.getD (j + 1) (0, 0)).val : ℚ)) / (d.val : ℚ) := by
      intro i j
      change (X 0 0 * X (i + 1) (j + 1) - X (i + 1) 0 * X 0 (j + 1)) / (d.val : ℚ) = _
      simp only [hX, toFront_zero, hz, arr_append_length, arr_append_toFront]
    have hentry : ∀ i j, i < m → j < m → ∃ w : ℤ,
        (((pre ++ post).map (newRow d (rowHead prow) prow)).getD i []).getD j (0, 0) = ofInt w ∧
          (step^[l + 1] ((1 : ℚ), fun i j => arr M (σ' i) j)).2 i j = w := by
      intro i j hi hj
      obtain ⟨w, hw, -⟩ := exists_int_iterate_step_snd (l + 1) (fun a b => arrZ M (σ' a) b)
        hpiv' i j
      refine ⟨w, ?_, hw⟩
      have hri : ((pre ++ post).getD i []).length = m + 1 := by
        rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact hi)]
        exact hrow' _ (List.getElem_mem _)
      rw [← newRow_nil d (rowHead prow) prow, List.getD_map,
        getD_newRow d (rowHead prow) prow _ j (by omega) (by omega)]
      apply quot_eq_ofInt _ _ _ hne
      rw [val_mulSub]
      have h2 := hR3 i j hi hj
      rw [hXval] at h2
      have h4 : ((w : ℚ)) * (d.val : ℚ) = ((rowHead prow).val : ℚ) *
          ((((pre ++ post).getD i []).getD (j + 1) (0, 0)).val : ℚ) -
          ((((pre ++ post).getD i []).getD 0 (0, 0)).val : ℚ) *
            ((prow.getD (j + 1) (0, 0)).val : ℚ) := by
        have h5 : (step^[l + 1] ((1 : ℚ), fun i j => arr M (σ' i) j)).2 i j = (w : ℚ) := hw
        rw [h2] at h5
        rw [← h5, rowHead_eq_getD]
        field_simp
      exact_mod_cast h4.symm
    have hsign : (if (bif decide (z % 2 = 1) then !sg else sg) = true then (-1 : ℚ) else 1) =
        (if sg = true then -1 else 1) * (-1) ^ z := by
      rcases Nat.even_or_odd z with he | ho
      · have h2 : ¬ z % 2 = 1 := by
          rw [Nat.even_iff] at he
          omega
        rw [he.neg_one_pow]
        simp [h2]
      · have h2 : z % 2 = 1 := Nat.odd_iff.1 ho
        rw [ho.neg_one_pow]
        cases sg <;> simp [h2]
    refine ⟨?_, ?_, ?_, ?_, hp, ⟨σ', hpiv', ?_, ?_⟩, ?_⟩
    · change ((pre ++ post).map _).length = M.length - (l + 1)
      rw [List.length_map, hlen', hm']
    · intro r hr
      change r ∈ (pre ++ post).map _ at hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      rw [length_newRow, hprowlen, hrow' r₀ hr₀, hm']
      simp
    · change rowHead prow = ofInt (rowHead prow).val
      have hmem : rowHead prow ∈ prow := by
        rw [rowHead_eq_getD, List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      exact hnE prow (by simp) _ hmem
    · intro r hr e he
      change r ∈ (pre ++ post).map _ at hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hi' : i < m := by rwa [List.length_map, hlen'] at hi
      have hj' : j < m := by
        have hrl : (((pre ++ post).map (newRow d (rowHead prow) prow))[i]).length = m := by
          rw [List.getElem_map, length_newRow, hprowlen, hrow' _ (List.getElem_mem _)]
          simp
        omega
      obtain ⟨w, hw, -⟩ := hentry i j hi' hj'
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hw
      rw [hw, val_ofInt]
    · change (step^[l + 1] _).1 = ((rowHead prow).val : ℚ)
      rw [Function.iterate_succ_apply', hR1]
      change (step^[l] ((1 : ℚ), A₀)).2 (toFront z 0) 0 = _
      rw [toFront_zero, hsnd z 0 (by omega) (by omega), arr_append_length, ← rowHead_eq_getD]
    · intro i j hi hj
      rw [hm'] at hi hj
      obtain ⟨w, hw1, hw2⟩ := hentry i j hi hj
      rw [hw2]
      change (w : ℚ) = ((((((pre ++ post).map (newRow d (rowHead prow) prow)).getD i []).getD j
        (0, 0)).val : ℤ) : ℚ)
      rw [hw1, val_ofInt]
    · change (if (bif decide (z % 2 = 1) then !sg else sg) = true then (-1 : ℚ) else 1) *
          ((rowHead prow).val : ℚ) *
          (corner (arr ((pre ++ post).map (newRow d (rowHead prow) prow)))
            (M.length - (l + 1))).det =
        (corner (arr M) M.length).det * ((rowHead prow).val : ℚ) ^ (M.length - (l + 1))
      rw [hm', hsign]
      have hcorner : corner (arr ((pre ++ post).map (newRow d (rowHead prow) prow))) m =
          corner (step ((d.val : ℚ), X)).2 m := by
        ext i j
        obtain ⟨w, hw1, hw2⟩ := hentry i j i.2 j.2
        change ((((((pre ++ post).map (newRow d (rowHead prow) prow)).getD i []).getD j
          (0, 0)).val : ℤ) : ℚ) = (step ((d.val : ℚ), X)).2 i j
        rw [hw1, val_ofInt, ← hw2, hR3 i j i.2 j.2]
      rw [hcorner]
      have hsd := step_det (d.val : ℚ) hneQ X m
      have hX00 : X 0 0 = ((rowHead prow).val : ℚ) := by
        simp only [hX, toFront_zero, hz, arr_append_length, ← rowHead_eq_getD]
      rw [hX00] at hsd
      have htf : (corner X (m + 1)).det =
          (-1) ^ z * (corner (arr (pre ++ prow :: post)) (m + 1)).det :=
        det_corner_toFront (arr (pre ++ prow :: post)) m z hzm
      have hsq : ((-1 : ℚ) ^ z) * (-1) ^ z = 1 := by
        rw [← mul_pow]
        simp
      apply mul_right_cancel₀ (pow_ne_zero (m + 1) hneQ)
      linear_combination ((if sg = true then (-1 : ℚ) else 1) * (-1) ^ z * d.val) * hsd +
        ((if sg = true then (-1 : ℚ) else 1) * (-1) ^ z * d.val * ((rowHead prow).val : ℚ) ^ m) *
          htf +
        ((if sg = true then (-1 : ℚ) else 1) * d.val * ((rowHead prow).val : ℚ) ^ m *
          (corner (arr (pre ++ prow :: post)) (m + 1)).det) * hsq +
        ((rowHead prow).val : ℚ) ^ m * hdet

/-- The invariant holds at the start, on a square list of rows of integers in normal form. -/
theorem good_zero (M : List (List NatDiff)) (hlen : ∀ r ∈ M, r.length = M.length)
    (hnorm : ∀ r ∈ M, ∀ e ∈ r, e = ofInt e.val) : Good M 0 (false, (1, 0), M) where
  length := rfl
  rowLength := hlen
  normD := rfl
  normE := hnorm
  ne := by simp [val]
  run := ⟨id, fun _ h => absurd h (Nat.not_lt_zero _), by simp [val], fun _ _ _ _ => rfl⟩
  det := by simp [val]

/-- A round does nothing to a state without rows. -/
theorem round_nil (sg : Bool) (d : NatDiff) : round (sg, d, []) = (sg, d, []) :=
  round_of_forall sg d [] (by simp)

/-- After `i` rounds the invariant holds, or the rows are gone, the pivot is `0` and the
determinant vanishes. -/
theorem good_or_iterate (M : List (List NatDiff)) (hlen : ∀ r ∈ M, r.length = M.length)
    (hnorm : ∀ r ∈ M, ∀ e ∈ r, e = ofInt e.val) (i : ℕ) (hi : i ≤ M.length) :
    Good M i (round^[i] (false, (1, 0), M)) ∨
      ((round^[i] (false, (1, 0), M)).2.2 = [] ∧ (round^[i] (false, (1, 0), M)).2.1 = (0, 0) ∧
        (corner (arr M) M.length).det = 0) := by
  induction i with
  | zero => exact Or.inl (good_zero M hlen hnorm)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih (by omega) with h | ⟨h1, h2, h3⟩
    · exact h.round (by omega)
    · right
      generalize round^[i] (false, (1, 0), M) = s at h1 h2 ⊢
      obtain ⟨sg, d, rows⟩ := s
      change rows = [] at h1
      change d = (0, 0) at h2
      subst h1 h2
      rw [round_nil]
      exact ⟨rfl, rfl, h3⟩

/-- The list of rows made square has as many rows. -/
theorem length_square (rows : List (List NatDiff)) : (square rows).length = rows.length := by
  simp [square]

/-- Each row of the list made square is as long as the list. -/
theorem length_of_mem_square {rows : List (List NatDiff)} {r : List NatDiff}
    (hr : r ∈ square rows) : r.length = (square rows).length := by
  rw [length_square]
  obtain ⟨r₀, -, rfl⟩ := List.mem_map.1 hr
  simp

/-- An entry of the list made square is the normal form of `0` or of an entry of the list. -/
theorem exists_of_mem_square {rows : List (List NatDiff)} {r : List NatDiff}
    (hr : r ∈ square rows) {e : NatDiff} (he : e ∈ r) :
    ∃ x : NatDiff, e = norm x ∧ (x = (0, 0) ∨ ∃ r₀ ∈ rows, x ∈ r₀) := by
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  refine ⟨x, rfl, ?_⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hx) with h | h
  · exact Or.inr ⟨r₀, hr₀, h⟩
  · exact Or.inl (List.eq_of_mem_replicate h)

/-- The entries of the list made square are in normal form. -/
theorem norm_of_mem_square {rows : List (List NatDiff)} {r : List NatDiff}
    (hr : r ∈ square rows) {e : NatDiff} (he : e ∈ r) : e = ofInt e.val := by
  obtain ⟨x, rfl, -⟩ := exists_of_mem_square hr he
  rw [norm_eq_ofInt, val_ofInt]

/-- The value of the elimination on a square list of rows of integers in normal form: the last
pivot with the sign of the row exchanges is the determinant, and it is in normal form. -/
theorem val_iterate_round (M : List (List NatDiff)) (hlen : ∀ r ∈ M, r.length = M.length)
    (hnorm : ∀ r ∈ M, ∀ e ∈ r, e = ofInt e.val) :
    (bif (round^[M.length] (false, (1, 0), M)).1 then
        neg (round^[M.length] (false, (1, 0), M)).2.1
      else (round^[M.length] (false, (1, 0), M)).2.1) =
      ofInt (Matrix.of fun i j : Fin M.length => arrZ M i j).det := by
  have hD : (corner (arr M) M.length).det =
      (((Matrix.of fun i j : Fin M.length => arrZ M i j).det : ℤ) : ℚ) := by
    rw [Int.cast_det]
    rfl
  rcases good_or_iterate M hlen hnorm M.length le_rfl with h | ⟨-, h2, h3⟩
  · generalize round^[M.length] (false, (1, 0), M) = s at h ⊢
    obtain ⟨sg, d, rows⟩ := s
    have hdet := h.det
    have hnD : d = ofInt d.val := h.normD
    dsimp only at hdet
    rw [Nat.sub_self, pow_zero, mul_one, hD] at hdet
    have h0 : (corner (arr rows) 0).det = 1 := Matrix.det_isEmpty
    rw [h0, mul_one] at hdet
    cases sg with
    | false =>
      have h1 : d.val = (Matrix.of fun i j : Fin M.length => arrZ M i j).det := by
        have h5 : ((d.val : ℤ) : ℚ) =
            (((Matrix.of fun i j : Fin M.length => arrZ M i j).det : ℤ) : ℚ) := by
          simpa using hdet
        exact_mod_cast h5
      change d = _
      rw [← h1]
      exact hnD
    | true =>
      have h1 : -d.val = (Matrix.of fun i j : Fin M.length => arrZ M i j).det := by
        have h5 : ((-d.val : ℤ) : ℚ) =
            (((Matrix.of fun i j : Fin M.length => arrZ M i j).det : ℤ) : ℚ) := by
          simpa using hdet
        exact_mod_cast h5
      change neg d = _
      rw [← h1, hnD, neg_ofInt, val_ofInt]
  · have h4 : (Matrix.of fun i j : Fin M.length => arrZ M i j).det = 0 := by
      rw [hD] at h3
      exact_mod_cast h3
    rw [h2, h4]
    cases (round^[M.length] (false, (1, 0), M)).1 <;> rfl

/-- The determinant computed by `intDet` is that of the array of the list of rows made
square. -/
theorem intDet_eq (rows : List (List NatDiff)) :
    intDet rows =
      ofInt (Matrix.of fun i j : Fin rows.length => arrZ (square rows) i j).det := by
  have h := val_iterate_round (square rows) (fun r hr => length_of_mem_square hr)
    (fun r hr e he => norm_of_mem_square hr he)
  rw [length_square] at h
  exact h

/-- The size of the code of an integer written with two natural numbers. -/
theorem size_natDiff (x : NatDiff) : PCode.size x = Nat.size x.1 + Nat.size x.2 := by
  rw [size_prod, size_nat, size_nat]

/-- The size of the code of the normal form of an integer of absolute value at most `W`. -/
theorem size_ofInt_le (z : ℤ) (W : ℕ) (h : |z| ≤ W) : PCode.size (ofInt z) ≤ 2 * Nat.size W := by
  rw [size_natDiff]
  have h1 : (ofInt z).1 ≤ W := by
    simp only [ofInt]
    have := abs_le.1 h
    omega
  have h2 : (ofInt z).2 ≤ W := by
    simp only [ofInt]
    have := abs_le.1 h
    omega
  have := Nat.size_le_size h1
  have := Nat.size_le_size h2
  omega

/-- The size of the code of a list whose members have codes of size at most `t`. -/
theorem size_list_le {β : Type} [PCode β] (l : List β) (t : ℕ) (h : ∀ a ∈ l, PCode.size a ≤ t) :
    PCode.size l ≤ l.length * (t + 1) := by
  induction l with
  | nil => simp [size_nil]
  | cons a l ih =>
    rw [size_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h3 : (l.length + 1) * (t + 1) = l.length * (t + 1) + (t + 1) := by ring
    omega

/-- The size of a state with the invariant, when the integers of the square list of rows have
absolute value at most `B`. -/
theorem Good.size_le {M : List (List NatDiff)} {l : ℕ} {s : Bool × NatDiff × List (List NatDiff)}
    (h : Good M l s) (hl : l ≤ M.length) (B : ℕ) (hB : ∀ a b, |arrZ M a b| ≤ B) (hB1 : 1 ≤ B) :
    PCode.size s ≤ 1 + 2 * Nat.size (M.length.factorial * B ^ M.length) +
      M.length * (M.length * (2 * Nat.size (M.length.factorial * B ^ M.length) + 1) + 1) := by
  obtain ⟨sg, d, rows⟩ := s
  obtain ⟨hlen, hrow, hnD, hnE, hne, ⟨σ, hpiv, hfst, hsnd⟩, -⟩ := h
  dsimp only at hlen hrow hnD hnE hne hfst hsnd
  set W := M.length.factorial * B ^ M.length with hW
  have hmono : ∀ k ≤ M.length, k.factorial * B ^ k ≤ W := fun k hk =>
    Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right hB1 hk)
  have hN : ∀ a b, |arrZ M (σ a) b| ≤ B := fun a b => hB _ _
  have hd : PCode.size d ≤ 2 * Nat.size W := by
    obtain ⟨z, hz, hzb⟩ := exists_int_iterate_step_fst l (fun a b => arrZ M (σ a) b) hpiv
    have hz' : z = d.val := by
      have h1 : (z : ℚ) = (d.val : ℚ) := hz.symm.trans hfst
      exact_mod_cast h1
    rw [hnD]
    apply size_ofInt_le
    rw [← hz']
    have h2 := hzb B hN
    have h3 := hmono l hl
    have h4 : ((l.factorial * B ^ l : ℕ) : ℤ) ≤ (W : ℤ) := by exact_mod_cast h3
    push_cast at h4
    exact h2.trans h4
  have he : ∀ r ∈ rows, ∀ e ∈ r, PCode.size e ≤ 2 * Nat.size W := by
    intro r hr e he
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem he
    have hb' : b < M.length - l := by
      rw [← hrow _ (List.getElem_mem ha)]
      exact hb
    have ha' : a < M.length - l := by rwa [hlen] at ha
    obtain ⟨z, hz, hzb⟩ := exists_int_iterate_step_snd l (fun a b => arrZ M (σ a) b) hpiv a b
    have harr : arr rows a b = ((rows[a][b]).val : ℚ) := by
      simp only [arr, arrZ, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    have hz' : z = (rows[a][b]).val := by
      have h1 : (z : ℚ) = ((rows[a][b]).val : ℚ) := by
        rw [← harr, ← hsnd a b ha' hb']
        exact hz.symm
      exact_mod_cast h1
    rw [hnE _ (List.getElem_mem ha) _ (List.getElem_mem hb)]
    apply size_ofInt_le
    rw [← hz']
    have h2 := hzb B hN
    have h3 := hmono (l + 1) (by omega)
    have h4 : (((l + 1).factorial * B ^ (l + 1) : ℕ) : ℤ) ≤ (W : ℤ) := by exact_mod_cast h3
    push_cast at h4
    exact h2.trans h4
  have hrows : PCode.size rows ≤ M.length * (M.length * (2 * Nat.size W + 1) + 1) := by
    have h1 := size_list_le rows (M.length * (2 * Nat.size W + 1)) fun r hr => by
      have h2 := size_list_le r (2 * Nat.size W) (he r hr)
      rw [hrow r hr] at h2
      exact h2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    rw [hlen] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hb : PCode.size sg = 1 := rfl
  rw [size_prod, size_prod]
  dsimp only
  omega

/-- The integers of a list of rows made square have absolute value below `2 ^ size`. -/
theorem abs_arrZ_square_le (c : List (List NatDiff)) (a b : ℕ) :
    |arrZ (square c) a b| ≤ ((2 ^ PCode.size c : ℕ) : ℤ) := by
  unfold arrZ
  by_cases ha : a < (square c).length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : b < ((square c)[a]).length
    · rw [List.getD_eq_getElem _ _ hb]
      obtain ⟨x, hx, hx'⟩ := exists_of_mem_square (List.getElem_mem ha) (List.getElem_mem hb)
      rw [hx, val_norm]
      rcases hx' with rfl | ⟨r₀, hr₀, hxr⟩
      · simp [val]
      · have h1 : PCode.size x ≤ PCode.size c := (size_le_of_mem hxr).trans (size_le_of_mem hr₀)
        rw [size_natDiff] at h1
        have h2 := Nat.lt_size_self x.1
        have h3 := Nat.lt_size_self x.2
        have h4 : 2 ^ x.1.size ≤ 2 ^ PCode.size c := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : 2 ^ x.2.size ≤ 2 ^ PCode.size c := Nat.pow_le_pow_right (by norm_num) (by omega)
        unfold val
        rw [abs_le]
        constructor <;> omega
    · rw [List.getD_eq_default _ _ (not_lt.1 hb)]
      simp [val]
  · rw [List.getD_eq_default _ _ (not_lt.1 ha)]
    simp [val]

/-- The bound on the numbers that occur in the elimination has polynomial size. -/
theorem size_factorial_mul_pow_le (n t : ℕ) (hn : n ≤ t) :
    Nat.size (n.factorial * (2 ^ t) ^ n) ≤ 2 * t ^ 2 + 1 := by
  rw [Nat.size_le]
  have h1 : n.factorial ≤ 2 ^ (t * t) := by
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ t) ^ n := Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) n
      _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_right Nat.one_le_two_pow hn
      _ = 2 ^ (t * t) := (pow_mul 2 t t).symm
  have h2 : (2 ^ t) ^ n ≤ 2 ^ (t * t) := by
    calc (2 ^ t) ^ n ≤ (2 ^ t) ^ t := Nat.pow_le_pow_right Nat.one_le_two_pow hn
      _ = 2 ^ (t * t) := (pow_mul 2 t t).symm
  calc n.factorial * (2 ^ t) ^ n ≤ 2 ^ (t * t) * 2 ^ (t * t) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * t ^ 2) := by rw [← pow_add]; ring_nf
    _ < 2 ^ (2 * t ^ 2 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The determinant of an integer matrix is computed in polynomial time**, from the list of
its rows, each integer written with two natural numbers. -/
theorem _root_.Complexity.polyTime_intDet : PolyTime intDet := by
  have hiter : PolyTime fun c : List (List NatDiff) =>
      round^[c.length] (false, ((1, 0) : NatDiff), square c) := by
    refine PolyTime.iterate (f := fun (_ : List (List NatDiff)) s => round s)
      (init := fun c => (false, ((1, 0) : NatDiff), square c)) (n := fun c => c.length)
      (polyTime_round.comp (g := fun p : List (List NatDiff) × _ => p.2) (by fun_prop)) ?_
      (by fun_prop)
      (1 + 2 * (2 * Polynomial.X ^ 2 + 1) +
        Polynomial.X * (Polynomial.X * (2 * (2 * Polynomial.X ^ 2 + 1) + 1) + 1)) ?_
    · have h := polyTime_square
      fun_prop
    · intro c i hi
      have hq : Polynomial.eval (PCode.size c) (1 + 2 * (2 * Polynomial.X ^ 2 + 1) +
          Polynomial.X * (Polynomial.X * (2 * (2 * Polynomial.X ^ 2 + 1) + 1) + 1) :
            Polynomial ℕ) = 1 + 2 * (2 * PCode.size c ^ 2 + 1) +
          PCode.size c * (PCode.size c * (2 * (2 * PCode.size c ^ 2 + 1) + 1) + 1) := by
        simp
      rw [hq]
      have hn : (square c).length ≤ PCode.size c := by
        rw [length_square]
        exact length_le_size c
      rcases good_or_iterate (square c) (fun r hr => length_of_mem_square hr)
        (fun r hr e he => norm_of_mem_square hr he) i (by rw [length_square]; exact hi) with
        h | ⟨h1, h2, -⟩
      · have h3 := h.size_le (by rw [length_square]; exact hi) (2 ^ PCode.size c)
          (abs_arrZ_square_le c) Nat.one_le_two_pow
        have hw := size_factorial_mul_pow_le (square c).length (PCode.size c) hn
        refine h3.trans ?_
        gcongr
      · generalize round^[i] (false, ((1, 0) : NatDiff), square c) = s at h1 h2
        obtain ⟨sg, d, rows⟩ := s
        change rows = [] at h1
        change d = (0, 0) at h2
        subst h1 h2
        have h4 : PCode.size (sg, ((0, 0) : NatDiff), ([] : List (List NatDiff))) = 1 := by
          rw [size_prod, size_prod, size_natDiff, size_nil]
          rfl
        rw [h4]
        omega
  exact PolyTime.bif hiter.fst (PolyTime.natDiffNeg hiter.snd.fst) hiter.snd.fst

/-- **The value of `intDet`.**  On the list of the rows of a square matrix of integers, each
written with two natural numbers `(a, b)` that stand for `a - b`, `intDet` returns the determinant
of the matrix, written with two natural numbers of which one vanishes. -/
theorem _root_.Complexity.intDet_ofFn {n : ℕ} (A : Fin n → Fin n → NatDiff) :
    intDet (List.ofFn fun i => List.ofFn fun j => A i j) =
      NatDiff.ofInt (Matrix.of fun i j => (A i j).val).det := by
  have hL : (List.ofFn fun i => List.ofFn fun j => A i j).length = n := List.length_ofFn
  have key : ∀ (F : ℕ → ℕ → ℤ) (a b : ℕ), a = b →
      (Matrix.of fun i j : Fin a => F i j).det = (Matrix.of fun i j : Fin b => F i j).det := by
    intro F a b h
    subst h
    rfl
  rw [intDet_eq, key _ _ n hL]
  congr 2
  ext i j
  have hi : (i : ℕ) < (square (List.ofFn fun i => List.ofFn fun j => A i j)).length := by
    rw [length_square, hL]
    exact i.2
  have hrow : (square (List.ofFn fun i => List.ofFn fun j => A i j))[(i : ℕ)] =
      List.ofFn fun j => NatDiff.norm (A i j) := by
    simp only [square, List.getElem_map, List.getElem_ofFn, hL]
    rw [List.take_left' (by simp)]
    simp only [List.map_ofFn]
    rfl
  simp only [Matrix.of_apply, arrZ, List.getD_eq_getElem _ _ hi, hrow]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, NatDiff.val_norm]

end IntDet

end Complexity
