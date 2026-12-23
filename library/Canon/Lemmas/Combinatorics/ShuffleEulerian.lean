import Canon.Lemmas.Combinatorics.WordsSwap
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shuffle identity for the Eulerian coefficients

For two words `a` and `b` whose letters are all distinct, the sum of the Eulerian coefficients
`eul (|a| + |b| + 1) (des s)` over the shuffles `s` of `a` and `b` is
`(-1) ^ |a| * eul (|a| + |b| + 1) (|a| - des a + des b)`.

The difference of the two sides, `shuffleDefect a b`, depends only on the relative order of the
letters.  It vanishes when `a` is decreasing, `b` is increasing and every letter of `a` is
smaller than every letter of `b`: then every shuffle has `|a| - 1` or `|a|` descents, and the
identity is a relation between binomial coefficients.  It does not change when two letters that
are neighbours in value are exchanged: the exchange alters the number of descents of a shuffle
only when the two letters are consecutive in it, the difference of consecutive Eulerian
coefficients is an Eulerian coefficient of smaller length, and the shuffles in which the two
letters are consecutive are counted by induction on the words.  Since the exchanges of
neighbouring values generate all permutations of the letters, the defect vanishes always.

## Main definitions

* `EulerianWords.adj`: the number of places at which a letter is immediately followed by another.
* `EulerianWords.sgn`: the signed count of the places at which two letters are consecutive.
* `EulerianWords.shuffleDefect`: the difference of the two sides of the shuffle identity.

## Main results

* `EulerianWords.eul_des_map_swap_sub`: the change of the Eulerian coefficient of a word when
  two letters that are neighbours in value are exchanged.
* `EulerianWords.sum_shuffles_sgn`: the sum over shuffles of the signed count of consecutive
  occurrences of two letters.
* `EulerianWords.shuffleDefect_eq_zero_of_sorted`: the shuffle identity for a decreasing word and
  an increasing word of larger letters.
* `EulerianWords.shuffleDefect_map_swap`: the defect is unchanged by the exchange of two letters
  that are neighbours in value.
* `EulerianWords.sum_shuffles_eul`: the shuffle identity for the Eulerian coefficients.
-/

namespace EulerianWords

variable {α : Type*}

/-! ### Shuffles -/

/-- A shuffle of two words is an arrangement of their letters. -/
private theorem perm_of_mem_shuffles : ∀ (a b : List α) (s : List α), s ∈ shuffles a b →
    s.Perm (a ++ b) := by
  intro a
  induction a with
  | nil => intro b s hs; simp at hs; subst hs; simp
  | cons x a iha =>
    intro b
    induction b with
    | nil => intro s hs; simp at hs; subst hs; simp
    | cons y b ihb =>
      intro s hs
      rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (iha (y :: b) t ht).cons x
      · have h1 := (ihb t ht).cons y
        refine h1.trans ?_
        simpa using (List.perm_middle (a := y) (l₁ := x :: a) (l₂ := b)).symm

/-- A sum over the shuffles of two nonempty words, by the first letter of the shuffle. -/
theorem sum_map_shuffles_cons_cons {M : Type*} [AddCommMonoid M] (x y : α) (a b : List α)
    (Ψ : List α → M) :
    ((shuffles (x :: a) (y :: b)).map Ψ).sum =
      ((shuffles a (y :: b)).map fun t => Ψ (x :: t)).sum +
        ((shuffles (x :: a) b).map fun t => Ψ (y :: t)).sum := by
  rw [shuffles_cons_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

/-! ### Adjacent letters -/

section adj

variable [DecidableEq α]

/-- The number of places of a word at which the letter `x` is immediately followed by the
letter `y`. -/
def adj (x y : α) : List α → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: l => (if u = x ∧ v = y then 1 else 0) + adj x y (v :: l)

@[simp]
theorem adj_nil (x y : α) : adj x y [] = 0 := rfl

@[simp]
theorem adj_singleton (x y u : α) : adj x y [u] = 0 := rfl

/-- The count of `x y` in a word with at least two letters. -/
theorem adj_cons_cons (x y u v : α) (l : List α) :
    adj x y (u :: v :: l) = (if u = x ∧ v = y then 1 else 0) + adj x y (v :: l) := rfl

/-- The count of `x y` in a word with a new first letter. -/
theorem adj_cons (x y u : α) (w : List α) :
    adj x y (u :: w) = (if u = x ∧ w.head? = some y then 1 else 0) + adj x y w := by
  cases w with
  | nil => simp
  | cons v l => simp [adj_cons_cons]

/-- A word without the letter `x` has no place at which `x` is followed by `y`. -/
theorem adj_eq_zero_of_notMem_left {x y : α} : ∀ (w : List α), x ∉ w → adj x y w = 0
  | [], _ => rfl
  | u :: w, h => by
    rw [List.mem_cons, not_or] at h
    rw [adj_cons, adj_eq_zero_of_notMem_left w h.2, if_neg (fun h' => h.1 h'.1.symm)]

/-- A word without the letter `y` has no place at which `x` is followed by `y`. -/
theorem adj_eq_zero_of_notMem_right {x y : α} : ∀ (w : List α), y ∉ w → adj x y w = 0
  | [], _ => rfl
  | u :: w, h => by
    rw [List.mem_cons, not_or] at h
    rw [adj_cons, adj_eq_zero_of_notMem_right w h.2, if_neg]
    rintro ⟨-, h'⟩
    exact h.2 (List.mem_of_mem_head? h')

/-- In a word without repetitions two distinct letters are consecutive at most once. -/
theorem adj_add_adj_le_one {x y : α} (hxy : x ≠ y) :
    ∀ (w : List α), w.Nodup → adj x y w + adj y x w ≤ 1
  | [], _ => by simp
  | u :: w, h => by
    rw [List.nodup_cons] at h
    have ih := adj_add_adj_le_one hxy w h.2
    rw [adj_cons, adj_cons]
    by_cases hux : u = x
    · subst hux
      have e : (if u = y ∧ w.head? = some u then 1 else 0) = 0 := if_neg (fun h' => hxy h'.1)
      rw [adj_eq_zero_of_notMem_left w h.1, adj_eq_zero_of_notMem_right w h.1, e]
      split_ifs <;> omega
    · by_cases huy : u = y
      · subst huy
        have e : (if u = x ∧ w.head? = some u then 1 else 0) = 0 := if_neg (fun h' => hux h'.1)
        rw [adj_eq_zero_of_notMem_left w h.1, adj_eq_zero_of_notMem_right w h.1, e]
        split_ifs <;> omega
      · have e1 : (if u = x ∧ w.head? = some y then 1 else 0) = 0 := if_neg (fun h' => hux h'.1)
        have e2 : (if u = y ∧ w.head? = some x then 1 else 0) = 0 := if_neg (fun h' => huy h'.1)
        rw [e1, e2]
        omega

end adj

/-- The difference of two consecutive Eulerian coefficients, for any length. -/
theorem eul_succ_sub_eul_succ {n d : ℕ} (hd : d < n) :
    eul (n + 1) d - eul (n + 1) (d + 1) = eul n d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact eul_sub_eul_succ (by omega)

/-! ### Exchanging two letters that are neighbours in value -/

section swap

variable [LinearOrder α]

/-- A letter other than `x < x'` that is not strictly between them compares with `x` as it does
with `x'`. -/
private theorem lt_iff_lt_of_not_between {x x' t : α} (hxx' : x < x') (ht : ¬(x < t ∧ t < x'))
    (htx : t ≠ x) (htx' : t ≠ x') : (t < x ↔ t < x') ∧ (x < t ↔ x' < t) := by
  refine ⟨⟨fun h => h.trans hxx', fun h => ?_⟩, ⟨fun h => ?_, fun h => hxx'.trans h⟩⟩
  · exact lt_of_le_of_ne (not_lt.mp fun h' => ht ⟨h', h⟩) htx
  · exact lt_of_le_of_ne (not_lt.mp fun h' => ht ⟨h, h'⟩) (Ne.symm htx')

/-- Exchanging two letters `x < x'` that are neighbours in value changes the number of descents
of a word by the number of places with `x x'` minus the number of places with `x' x`. -/
theorem des_map_swap_add_adj {x x' : α} (hxx' : x < x') :
    ∀ (w : List α), (∀ t ∈ w, ¬(x < t ∧ t < x')) →
      des (w.map (Equiv.swap x x')) + adj x' x w = des w + adj x x' w
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: l, h => by
    have ih := des_map_swap_add_adj hxx' (v :: l) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hu := h u (by simp)
    have hv := h v (by simp)
    simp only [List.map_cons] at ih ⊢
    rw [des_cons_cons, des_cons_cons, adj_cons_cons, adj_cons_cons]
    have key : (if Equiv.swap x x' v < Equiv.swap x x' u then 1 else 0) +
        (if u = x' ∧ v = x then 1 else 0) =
        (if v < u then 1 else 0) + (if u = x ∧ v = x' then 1 else 0) := by
      by_cases h1 : u = x ∧ v = x'
      · rw [h1.1, h1.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        simp [hxx', hxx'.not_gt, hxx'.ne, hxx'.ne']
      · by_cases h2 : u = x' ∧ v = x
        · rw [h2.1, h2.2, Equiv.swap_apply_left, Equiv.swap_apply_right]
          simp [hxx', hxx'.not_gt, hxx'.ne, hxx'.ne']
        · rw [if_neg h1, if_neg h2]
          simp only [swap_lt_swap_iff hxx' hu hv h1 h2]
    omega

/-- If `x < x'` are neighbours in value and consecutive in a word without repetitions, removing
`x'` lowers the number of descents by the number of places with `x' x`. -/
theorem des_erase_of_adj {x x' : α} (hxx' : x < x') :
    ∀ (w : List α), w.Nodup → (∀ t ∈ w, ¬(x < t ∧ t < x')) →
      0 < adj x x' w + adj x' x w → des (w.erase x') + adj x' x w = des w
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | u :: v :: l, hnd, hc, h => by
    have hnd' : (v :: l).Nodup := (List.nodup_cons.mp hnd).2
    have hu_notin : u ∉ v :: l := (List.nodup_cons.mp hnd).1
    have hc' : ∀ t ∈ v :: l, ¬(x < t ∧ t < x') := fun t ht => hc t (List.mem_cons_of_mem _ ht)
    have ih := des_erase_of_adj hxx' (v :: l) hnd' hc'
    by_cases hux' : u = x'
    · -- the first letter is `x'`
      subst hux'
      have e1 : adj x u (u :: v :: l) = 0 := by
        rw [adj_cons_cons, adj_eq_zero_of_notMem_right _ hu_notin, if_neg]
        rintro ⟨h', -⟩; exact hxx'.ne h'.symm
      have e2 : adj u x (v :: l) = 0 := adj_eq_zero_of_notMem_left _ hu_notin
      rw [e1, adj_cons_cons, e2] at h
      have hv : v = x := by
        by_contra hv
        rw [if_neg (fun h' => hv h'.2)] at h
        omega
      subst hv
      rw [List.erase_cons_head, adj_cons_cons, e2, des_cons_cons, if_pos ⟨rfl, rfl⟩, if_pos hxx']
      omega
    · rw [List.erase_cons_tail (by simpa using hux')]
      by_cases hux : u = x
      · -- the first letter is `x`
        subst hux
        have e1 : adj x' u (u :: v :: l) = 0 := by
          rw [adj_cons_cons, adj_eq_zero_of_notMem_right _ hu_notin, if_neg]
          rintro ⟨h', -⟩; exact hux' h'
        have e2 : adj u x' (v :: l) = 0 := adj_eq_zero_of_notMem_left _ hu_notin
        rw [e1, adj_cons_cons, e2] at h
        have hv : v = x' := by
          by_contra hv
          rw [if_neg (fun h' => hv h'.2)] at h
          omega
        subst hv
        rw [List.erase_cons_head, e1, des_cons_cons, if_neg hxx'.not_gt]
        cases l with
        | nil => simp
        | cons t l =>
          have ht : ¬(u < t ∧ t < v) := hc t (by simp)
          have htu : t ≠ u := by
            rintro rfl; exact hu_notin (by simp)
          have htv : t ≠ v := by
            rintro rfl; exact (List.nodup_cons.mp hnd').1 (by simp)
          rw [des_cons_cons, des_cons_cons]
          simp only [(lt_iff_lt_of_not_between hxx' ht htu htv).1]
          omega
      · -- the first letter is another one
        have e1 : adj x x' (u :: v :: l) = adj x x' (v :: l) := by
          rw [adj_cons_cons, if_neg (fun h' => hux h'.1), zero_add]
        have e2 : adj x' x (u :: v :: l) = adj x' x (v :: l) := by
          rw [adj_cons_cons, if_neg (fun h' => hux' h'.1), zero_add]
        rw [e1, e2] at h
        have ih' := ih h
        rw [e2, des_cons_cons]
        have huc := hc u (by simp)
        by_cases hvx' : v = x'
        · subst hvx'
          have hv_notin : v ∉ l := (List.nodup_cons.mp hnd').1
          have e3 : adj x v (v :: l) = 0 := by
            cases l with
            | nil => rfl
            | cons t l =>
              rw [adj_cons_cons, adj_eq_zero_of_notMem_right _ hv_notin, if_neg]
              rintro ⟨h', -⟩; exact hxx'.ne h'.symm
          rw [e3, zero_add] at h
          cases l with
          | nil => simp at h
          | cons t l =>
            have e4 : adj v x (t :: l) = 0 := adj_eq_zero_of_notMem_left _ hv_notin
            rw [adj_cons_cons, e4] at h
            have ht : t = x := by
              by_contra ht
              rw [if_neg (fun h' => ht h'.2)] at h
              omega
            subst ht
            rw [List.erase_cons_head] at ih' ⊢
            rw [des_cons_cons]
            simp only [(lt_iff_lt_of_not_between hxx' huc hux hux').2]
            omega
        · rw [List.erase_cons_tail (by simpa using hvx')] at ih' ⊢
          rw [des_cons_cons]
          omega

/-- The change of the Eulerian coefficient of a word without repetitions under the exchange of
two letters `x < x'` that are neighbours in value: the signed count of the places at which they
are consecutive, times the Eulerian coefficient of the word without `x'`. -/
theorem eul_des_map_swap_sub {x x' : α} (hxx' : x < x') (s : List α) (hs : s.Nodup)
    (hc : ∀ t ∈ s, ¬(x < t ∧ t < x')) (hne : s ≠ []) :
    eul (s.length + 1) (des (s.map (Equiv.swap x x'))) - eul (s.length + 1) (des s) =
      ((adj x' x s : ℚ) - adj x x' s) * eul s.length (des (s.erase x')) := by
  have h1 := des_map_swap_add_adj hxx' s hc
  have h2 := adj_add_adj_le_one hxx'.ne s hs
  have h3 := des_erase_of_adj hxx' s hs hc
  have h4 : des s < s.length := by
    have h5 := des_le_length_sub_one s
    have h6 := List.length_pos_iff.mpr hne
    omega
  rcases Nat.eq_zero_or_pos (adj x x' s) with hp | hp
  · rcases Nat.eq_zero_or_pos (adj x' x s) with hq | hq
    · have : des (s.map (Equiv.swap x x')) = des s := by omega
      rw [this, hp, hq]; simp
    · have hq1 : adj x' x s = 1 := by omega
      have h3' := h3 (by omega)
      have e : des s = des (s.erase x') + 1 := by omega
      have e' : des (s.map (Equiv.swap x x')) = des (s.erase x') := by omega
      rw [e', e, hp, hq1, eul_succ_sub_eul_succ (by omega)]
      simp
  · have hp1 : adj x x' s = 1 := by omega
    have hq : adj x' x s = 0 := by omega
    have h3' := h3 (by omega)
    have e : des (s.erase x') = des s := by omega
    have e' : des (s.map (Equiv.swap x x')) = des s + 1 := by omega
    rw [e', e, hp1, hq, ← eul_succ_sub_eul_succ h4]
    push_cast
    ring

end swap

/-! ### The signed count of neighbours over shuffles -/

section sgn

variable [DecidableEq α]

/-- The signed count of the places of a word at which the letters `x` and `x'` are neighbours:
`x' x` counts `1` and `x x'` counts `-1`. -/
def sgn (x x' : α) (w : List α) : ℚ := (adj x' x w : ℚ) - adj x x' w

/-- A new first letter other than `x` and `x'` does not change the signed count. -/
theorem sgn_cons_of_ne {x x' u : α} (hux : u ≠ x) (hux' : u ≠ x') (w : List α) :
    sgn x x' (u :: w) = sgn x x' w := by
  unfold sgn
  rw [adj_cons, adj_cons, if_neg (fun h => hux' h.1), if_neg (fun h => hux h.1)]
  simp

/-- The signed count vanishes on a word without the letter `x`. -/
theorem sgn_eq_zero_of_notMem_left {x x' : α} {w : List α} (h : x ∉ w) : sgn x x' w = 0 := by
  unfold sgn
  rw [adj_eq_zero_of_notMem_left w h, adj_eq_zero_of_notMem_right w h]
  simp

/-- The signed count vanishes on a word without the letter `x'`. -/
theorem sgn_eq_zero_of_notMem_right {x x' : α} {w : List α} (h : x' ∉ w) : sgn x x' w = 0 := by
  unfold sgn
  rw [adj_eq_zero_of_notMem_left w h, adj_eq_zero_of_notMem_right w h]
  simp

/-- The signed count of a word beginning with its only `x`. -/
theorem sgn_cons_left {x x' : α} (hxx' : x ≠ x') {w : List α} (h : x ∉ w) :
    sgn x x' (x :: w) = -(if w.head? = some x' then 1 else 0) := by
  unfold sgn
  rw [adj_cons, adj_cons, adj_eq_zero_of_notMem_left w h, adj_eq_zero_of_notMem_right w h,
    if_neg (fun h' => hxx' h'.1)]
  split_ifs <;> simp_all

/-- The signed count of a word beginning with its only `x'`. -/
theorem sgn_cons_right {x x' : α} (hxx' : x ≠ x') {w : List α} (h : x' ∉ w) :
    sgn x x' (x' :: w) = if w.head? = some x then 1 else 0 := by
  unfold sgn
  have e : (if x' = x ∧ w.head? = some x' then 1 else 0) = 0 :=
    if_neg (fun h' => hxx' h'.1.symm)
  rw [adj_cons, adj_cons, adj_eq_zero_of_notMem_left w h, adj_eq_zero_of_notMem_right w h, e]
  split_ifs <;> simp_all

/-- The sum of the negatives. -/
private theorem sum_map_neg' {ι : Type*} (l : List ι) (f : ι → ℚ) :
    (l.map fun t => -f t).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

/-- A sum of terms that all carry the same condition. -/
private theorem sum_map_ite_const {ι : Type*} (l : List ι) (c : Prop) [Decidable c] (f : ι → ℚ) :
    (l.map fun t => if c then f t else 0).sum = if c then (l.map f).sum else 0 := by
  split_ifs <;> simp

/-- The shuffles that begin with a given letter. -/
theorem sum_shuffles_head (v : α) (Ψ : List α → ℚ) (a b : List α) :
    ((shuffles a b).map fun s => if s.head? = some v then Ψ s.tail else 0).sum =
      (if a.head? = some v then ((shuffles a.tail b).map Ψ).sum else 0) +
        (if b.head? = some v then ((shuffles a b.tail).map Ψ).sum else 0) := by
  cases a with
  | nil =>
    cases b with
    | nil => simp
    | cons y b => simp
  | cons x a =>
    cases b with
    | nil => simp
    | cons y b =>
      rw [sum_map_shuffles_cons_cons]
      simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
      rw [sum_map_ite_const, sum_map_ite_const]

/-- One branch of the induction for `sum_shuffles_sgn`: the shuffles with a given first letter
`u`. -/
private theorem branch_sum {x x' : α} (hxx' : x ≠ x') (u : α) (c d : List α)
    (hnd : (u :: (c ++ d)).Nodup) (Φ : List α → ℚ)
    (hU : ∀ Φ' : List α → ℚ,
      ((shuffles c d).map fun t => sgn x x' t * Φ' (t.erase x')).sum =
        sgn x x' c * ((shuffles (c.erase x') d).map Φ').sum +
          sgn x x' d * ((shuffles c (d.erase x')).map Φ').sum) :
    ((shuffles c d).map fun t => sgn x x' (u :: t) * Φ ((u :: t).erase x')).sum =
      if u = x then
        -((if c.head? = some x' then ((shuffles c.tail d).map fun t => Φ (x :: t)).sum else 0) +
          (if d.head? = some x' then ((shuffles c d.tail).map fun t => Φ (x :: t)).sum else 0))
      else if u = x' then
        (if c.head? = some x then ((shuffles c.tail d).map fun t => Φ (x :: t)).sum else 0) +
          (if d.head? = some x then ((shuffles c d.tail).map fun t => Φ (x :: t)).sum else 0)
      else
        sgn x x' c * ((shuffles (c.erase x') d).map fun t => Φ (u :: t)).sum +
          sgn x x' d * ((shuffles c (d.erase x')).map fun t => Φ (u :: t)).sum := by
  have hu : ∀ t ∈ shuffles c d, u ∉ t := fun t ht h =>
    (List.nodup_cons.mp hnd).1 ((perm_of_mem_shuffles c d t ht).mem_iff.mp h)
  by_cases hux : u = x
  · rw [if_pos hux]
    have e : ∀ t ∈ shuffles c d, sgn x x' (u :: t) * Φ ((u :: t).erase x') =
        -(if t.head? = some x' then Φ (x :: t.tail) else 0) := by
      intro t ht
      have hxt : x ∉ t := hux ▸ hu t ht
      rw [hux, sgn_cons_left hxx' hxt, List.erase_cons_tail (by simpa using hxx')]
      cases t with
      | nil => simp
      | cons v t =>
        by_cases hv : v = x'
        · simp [hv]
        · simp [hv]
    rw [List.map_congr_left e, sum_map_neg', sum_shuffles_head x' (fun t => Φ (x :: t))]
  · rw [if_neg hux]
    by_cases hux' : u = x'
    · rw [if_pos hux']
      have e : ∀ t ∈ shuffles c d, sgn x x' (u :: t) * Φ ((u :: t).erase x') =
          if t.head? = some x then Φ (x :: t.tail) else 0 := by
        intro t ht
        have hxt : x' ∉ t := hux' ▸ hu t ht
        rw [hux', sgn_cons_right hxx' hxt, List.erase_cons_head]
        cases t with
        | nil => simp
        | cons v t =>
          by_cases hv : v = x
          · simp [hv]
          · simp [hv]
      rw [List.map_congr_left e, sum_shuffles_head x (fun t => Φ (x :: t))]
    · rw [if_neg hux']
      have e : ∀ t ∈ shuffles c d, sgn x x' (u :: t) * Φ ((u :: t).erase x') =
          sgn x x' t * Φ (u :: t.erase x') := by
        intro t _
        rw [sgn_cons_of_ne hux hux', List.erase_cons_tail (by simpa using hux')]
      rw [List.map_congr_left e]
      exact hU fun t => Φ (u :: t)

omit [DecidableEq α] in
/-- A word does not begin with a letter that it does not have. -/
private theorem head?_ne_of_notMem {w : List α} {v : α} (h : v ∉ w) : ¬(w.head? = some v) :=
  fun h' => h (List.mem_of_mem_head? h')

/-- The sum over the shuffles of two words of the signed count of neighbouring `x`, `x'`. -/
theorem sum_shuffles_sgn {x x' : α} (hxx' : x ≠ x') : ∀ (a b : List α), (a ++ b).Nodup →
    ∀ Φ : List α → ℚ,
      ((shuffles a b).map fun s => sgn x x' s * Φ (s.erase x')).sum =
        sgn x x' a * ((shuffles (a.erase x') b).map Φ).sum +
          sgn x x' b * ((shuffles a (b.erase x')).map Φ).sum := by
  intro a
  induction a with
  | nil =>
    intro b _ Φ
    simp [sgn]
  | cons u a iha =>
    intro b
    induction b with
    | nil =>
      intro _ Φ
      simp [sgn]
    | cons y b ihb =>
      intro hnd Φ
      have hnd1 : (a ++ y :: b).Nodup := (List.nodup_cons.mp hnd).2
      have hnd2 : (u :: a ++ b).Nodup := hnd.sublist (by simp)
      have hnd3 : (y :: (u :: a ++ b)).Nodup :=
        (List.perm_middle (a := y) (l₁ := u :: a) (l₂ := b)).nodup_iff.mp hnd
      have hu : u ∉ a ++ y :: b := (List.nodup_cons.mp hnd).1
      have hy : y ∉ u :: a ++ b := (List.nodup_cons.mp hnd3).1
      have hu_a : u ∉ a := fun h => hu (List.mem_append_left _ h)
      have huy : u ≠ y := fun h => hu (List.mem_append_right _ (by simp [h]))
      have hu_b : u ∉ b := fun h => hu (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hy_a : y ∉ a := fun h => hy (List.mem_append_left _ (List.mem_cons_of_mem _ h))
      have hy_b : y ∉ b := fun h => hy (List.mem_append_right _ h)
      have T1 := branch_sum hxx' u a (y :: b) hnd Φ (iha (y :: b) hnd1)
      have T2 := branch_sum hxx' y (u :: a) b hnd3 Φ (ihb hnd2)
      rw [sum_map_shuffles_cons_cons, T1, T2]
      clear T1 T2 iha ihb
      by_cases hux : u = x
      · obtain rfl : x = u := hux.symm
        have hyx : y ≠ x := fun h => huy h.symm
        rw [if_pos rfl, if_neg hyx]
        by_cases hyx' : y = x'
        · obtain rfl : x' = y := hyx'.symm
          rw [if_pos rfl, if_neg (head?_ne_of_notMem hy_a), if_neg (head?_ne_of_notMem hu_b),
            sgn_cons_left hxx' hu_a, sgn_cons_right hxx' hy_b,
            if_neg (head?_ne_of_notMem hy_a), if_neg (head?_ne_of_notMem hu_b)]
          simp
        · have e : ¬((y :: b).head? = some x') := by simpa using hyx'
          rw [if_neg hyx', sgn_cons_of_ne hyx hyx', sgn_eq_zero_of_notMem_left hu_b,
            if_neg e, List.erase_cons_tail (by simpa using hxx'),
            sum_map_shuffles_cons_cons, sgn_cons_left hxx' hu_a]
          cases a with
          | nil => simp
          | cons h a =>
            by_cases hh : h = x'
            · subst hh
              simp only [List.head?_cons, List.tail_cons, List.erase_cons_head, if_true]
              ring
            · simp [hh]
      · by_cases hux' : u = x'
        · obtain rfl : x' = u := hux'.symm
          rw [if_neg hux, if_pos rfl]
          by_cases hyx : y = x
          · obtain rfl : x = y := hyx.symm
            rw [if_pos rfl, if_neg (head?_ne_of_notMem hy_a), if_neg (head?_ne_of_notMem hu_b),
              sgn_cons_right hxx' hu_a, sgn_cons_left hxx' hy_b,
              if_neg (head?_ne_of_notMem hy_a), if_neg (head?_ne_of_notMem hu_b)]
            simp
          · have hyx' : y ≠ x' := fun h => huy h.symm
            have e : ¬((y :: b).head? = some x) := by simpa using hyx
            rw [if_neg hyx, if_neg hyx', sgn_cons_of_ne hyx hyx', sgn_eq_zero_of_notMem_right hu_b,
              if_neg e, List.erase_cons_head, sgn_cons_right hxx' hu_a]
            cases a with
            | nil => simp
            | cons h a =>
              by_cases hh : h = x
              · subst hh
                simp only [List.head?_cons, List.tail_cons, if_true]
                rw [sum_map_shuffles_cons_cons]
                ring
              · simp [hh]
        · have eu : (u :: a).erase x' = u :: a.erase x' :=
            List.erase_cons_tail (by simpa using hux')
          rw [if_neg hux, if_neg hux', sgn_cons_of_ne hux hux' a, eu]
          by_cases hyx : y = x
          · obtain rfl : x = y := hyx.symm
            have e : ¬((u :: a).head? = some x') := by simpa using hux'
            have ey : (x :: b).erase x' = x :: b.erase x' :=
              List.erase_cons_tail (by simpa using hxx')
            rw [if_pos rfl, if_neg e, sgn_eq_zero_of_notMem_left hy_a, ey,
              sgn_cons_left hxx' hy_b]
            simp only [zero_mul, zero_add]
            cases b with
            | nil => simp
            | cons h b =>
              by_cases hh : h = x'
              · subst hh
                simp only [List.head?_cons, List.tail_cons, List.erase_cons_head, if_true]
                rw [sum_map_shuffles_cons_cons]
                ring
              · simp [hh]
          · by_cases hyx' : y = x'
            · obtain rfl : x' = y := hyx'.symm
              have e : ¬((u :: a).head? = some x) := by simpa using hux
              rw [if_neg hyx, if_pos rfl, if_neg e,
                sgn_eq_zero_of_notMem_right hy_a, List.erase_cons_head, sgn_cons_right hxx' hy_b]
              simp only [zero_mul, zero_add]
              cases b with
              | nil => simp
              | cons h b =>
                by_cases hh : h = x
                · subst hh
                  simp only [List.head?_cons, List.tail_cons, if_true]
                  rw [sum_map_shuffles_cons_cons]
                  ring
                · simp [hh]
            · have ey : (y :: b).erase x' = y :: b.erase x' :=
                List.erase_cons_tail (by simpa using hyx')
              rw [if_neg hyx, if_neg hyx', sgn_cons_of_ne hyx hyx' b,
                ey, sum_map_shuffles_cons_cons u y (a.erase x') b Φ,
                sum_map_shuffles_cons_cons u y a (b.erase x') Φ]
              ring

end sgn

/-! ### Invariance under the exchange of two neighbouring values -/

private theorem swap_arith (A B j j' l l' pa qa pb qb ea eb : ℕ)
    (h1 : j' + qa = j + pa) (h2 : l' + qb = l + pb) (h3 : pa + qa ≤ 1) (h4 : pb + qb ≤ 1)
    (h5 : 0 < pa + qa → ea + qa = j) (h6 : 0 < pb + qb → eb + qb = l)
    (h7 : 0 < pa + qa → pb + qb = 0)
    (hA : (A = 0 ∧ j = 0 ∧ j' = 0 ∧ pa + qa = 0) ∨ (j < A ∧ j' < A))
    (hB : (B = 0 ∧ l = 0 ∧ l' = 0 ∧ pb + qb = 0) ∨ (l < B ∧ l' < B)) :
    ((qa : ℚ) - pa) * ((-1) ^ (A - 1) * eul (A + B) (A - 1 - ea + l)) +
        ((qb : ℚ) - pb) * ((-1) ^ A * eul (A + B) (A - j + eb)) =
      (-1) ^ A * eul (A + B + 1) (A - j' + l') - (-1) ^ A * eul (A + B + 1) (A - j + l) := by
  have hcases : (pa = 0 ∧ qa = 0 ∧ pb = 0 ∧ qb = 0) ∨ (pa = 1 ∧ qa = 0 ∧ pb = 0 ∧ qb = 0) ∨
      (pa = 0 ∧ qa = 1 ∧ pb = 0 ∧ qb = 0) ∨ (pa = 0 ∧ qa = 0 ∧ pb = 1 ∧ qb = 0) ∨
      (pa = 0 ∧ qa = 0 ∧ pb = 0 ∧ qb = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have e1 : j' = j := by omega
    have e2 : l' = l := by omega
    subst e1 e2
    simp
  · -- `x x'` are neighbours in `a`
    obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    have e1 : A + 1 - j' + l' = A + 1 - 1 - ea + l := by omega
    have e2 : A + 1 - j + l = (A + 1 - 1 - ea + l) + 1 := by omega
    have hd : A + 1 - 1 - ea + l < A + 1 + B := by omega
    rw [e1, e2, ← eul_succ_sub_eul_succ hd]
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  · -- `x' x` are neighbours in `a`
    obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    have e1 : A + 1 - j' + l' = (A + 1 - 1 - ea + l) + 1 := by omega
    have e2 : A + 1 - j + l = A + 1 - 1 - ea + l := by omega
    have hd : A + 1 - 1 - ea + l < A + 1 + B := by omega
    rw [e1, e2, ← eul_succ_sub_eul_succ hd]
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring
  · -- `x x'` are neighbours in `b`
    have e1 : A - j' + l' = (A - j + eb) + 1 := by omega
    have e2 : A - j + l = A - j + eb := by omega
    have hd : A - j + eb < A + B := by omega
    rw [e1, e2, ← eul_succ_sub_eul_succ hd]
    push_cast
    ring
  · -- `x' x` are neighbours in `b`
    have e1 : A - j' + l' = A - j + eb := by omega
    have e2 : A - j + l = (A - j + eb) + 1 := by omega
    have hd : A - j + eb < A + B := by omega
    rw [e1, e2, ← eul_succ_sub_eul_succ hd]
    push_cast
    ring

/-! ### The defect of the shuffle identity -/

section defect

variable [LinearOrder α]

/-- The defect of the shuffle identity for the Eulerian coefficients: the sum of the coefficients
over the shuffles of `a` and `b`, minus the signed coefficient of the word `a` reversed followed
by `b`. -/
def shuffleDefect (a b : List α) : ℚ :=
  ((shuffles a b).map fun s => eul (a.length + b.length + 1) (des s)).sum -
    (-1) ^ a.length * eul (a.length + b.length + 1) (a.length - des a + des b)

omit [LinearOrder α] in
/-- Shuffling commutes with renaming the letters. -/
theorem shuffles_map {β : Type*} (f : α → β) (a b : List α) :
    shuffles (a.map f) (b.map f) = (shuffles a b).map (List.map f) := by
  induction a generalizing b with
  | nil => simp
  | cons x a iha =>
    induction b with
    | nil => simp
    | cons y b ihb =>
      have h1 := iha (y :: b)
      simp only [List.map_cons] at h1 ihb ⊢
      rw [shuffles_cons_cons, shuffles_cons_cons, h1, ihb]
      simp [List.map_append, List.map_map, Function.comp_def]

omit [LinearOrder α] in
/-- A shuffle of two words has their letters. -/
theorem length_of_mem_shuffles {a b s : List α} (h : s ∈ shuffles a b) :
    s.length = a.length + b.length := by
  induction a generalizing b s with
  | nil => simp at h; simp [h]
  | cons x a iha =>
    induction b generalizing s with
    | nil => simp at h; simp [h]
    | cons y b ihb =>
      rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map] at h
      rcases h with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
      · rw [List.length_cons, iha hs']; simp; omega
      · rw [List.length_cons, ihb hs']; simp; omega

omit [LinearOrder α] in
/-- The number of shuffles of two words is a binomial coefficient. -/
theorem length_shuffles (a b : List α) :
    (shuffles a b).length = (a.length + b.length).choose a.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a iha =>
    induction b with
    | nil => simp
    | cons y b ihb =>
      rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, iha, ihb]
      simp only [List.length_cons]
      have e : a.length + 1 + (b.length + 1) = (a.length + b.length + 1) + 1 := by omega
      have e1 : a.length + (b.length + 1) = a.length + b.length + 1 := by omega
      have e2 : a.length + 1 + b.length = a.length + b.length + 1 := by omega
      rw [e, e1, e2]
      exact (Nat.choose_succ_succ _ _).symm

omit [LinearOrder α] in
/-- A shuffle of two words begins as one of them does. -/
theorem head?_of_mem_shuffles {a b s : List α} (h : s ∈ shuffles a b) :
    s.head? = a.head? ∨ s.head? = b.head? := by
  cases a with
  | nil => simp at h; right; rw [h]
  | cons x a =>
    cases b with
    | nil => simp at h; left; rw [h]
    | cons y b =>
      rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map] at h
      rcases h with ⟨s', -, rfl⟩ | ⟨s', -, rfl⟩
      · left; rfl
      · right; rfl

/-- A strictly monotone renaming of the letters keeps the number of descents. -/
theorem des_map_strictMono {β : Type*} [LinearOrder β] {f : α → β} (hf : StrictMono f)
    (w : List α) : des (w.map f) = des w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      simp only [List.map_cons, des_cons_cons] at ih ⊢
      rw [ih]
      simp only [hf.lt_iff_lt]

/-- A strictly monotone renaming of the letters keeps the defect. -/
theorem shuffleDefect_map_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (a b : List α) :
    shuffleDefect (a.map f) (b.map f) = shuffleDefect a b := by
  unfold shuffleDefect
  rw [shuffles_map, List.map_map]
  simp only [List.length_map, des_map_strictMono hf, Function.comp_def]

/-- A decreasing word has a descent at every place. -/
theorem des_of_pairwise_gt {a : List α} (ha : a.Pairwise (· > ·)) : des a = a.length - 1 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases a with
    | nil => rfl
    | cons y a =>
      have hyx : y < x := (List.pairwise_cons.1 ha).1 y (by simp)
      rw [des_cons_cons, if_pos hyx, ih ha.of_cons]
      simp; omega

/-- An increasing word has no descent. -/
theorem des_of_pairwise_lt {b : List α} (hb : b.Pairwise (· < ·)) : des b = 0 := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hxy : x < y := (List.pairwise_cons.1 hb).1 y (by simp)
      rw [des_cons_cons, if_neg (not_lt.2 hxy.le), ih hb.of_cons]

/-- Descents of the shuffles of a decreasing word `a` and an increasing word `b` of greater
letters: every letter of `a` other than the first letter of the shuffle follows a greater one. -/
theorem des_of_mem_shuffles_of_sorted : ∀ (a b : List α), a.Pairwise (· > ·) →
    b.Pairwise (· < ·) → (∀ u ∈ a, ∀ v ∈ b, u < v) → ∀ s ∈ shuffles a b,
      des s = a.length - (if s.head? = a.head? then 1 else 0)
  | [], b, _, hb, _, s, hs => by
    simp only [shuffles_nil_left, List.mem_singleton] at hs
    subst hs
    simp [des_of_pairwise_lt hb]
  | x :: a, [], ha, _, _, s, hs => by
    simp only [shuffles_nil_right, List.mem_singleton] at hs
    subst hs
    simp [des_of_pairwise_gt ha]
  | x :: a, y :: b, ha, hb, hab, s, hs => by
    rw [shuffles_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hs
    have hxy : x < y := hab x (by simp) y (by simp)
    rcases hs with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
    · have ih := des_of_mem_shuffles_of_sorted a (y :: b) ha.of_cons hb
        (fun u hu v hv => hab u (List.mem_cons_of_mem _ hu) v hv) s' hs'
      have hhead := head?_of_mem_shuffles hs'
      have hlen := length_of_mem_shuffles hs'
      cases s' with
      | nil => simp at hlen
      | cons t s'' =>
        simp only [List.head?_cons] at hhead ih ⊢
        rw [des_cons_cons, ih]
        rcases a with _ | ⟨t', a''⟩
        · simp only [List.head?_nil, reduceCtorEq, false_or, Option.some.injEq] at hhead
          subst hhead
          simp [not_lt.2 hxy.le]
        · by_cases htt : t = t'
          · subst htt
            have htx : t < x := (List.pairwise_cons.1 ha).1 t (by simp)
            simp [htx]
            omega
          · have hty : t = y := by simpa [htt] using hhead
            subst hty
            simp [htt, not_lt.2 hxy.le]
    · have ih := des_of_mem_shuffles_of_sorted (x :: a) b ha hb.of_cons
        (fun u hu v hv => hab u hu v (List.mem_cons_of_mem _ hv)) s' hs'
      have hhead := head?_of_mem_shuffles hs'
      have hlen := length_of_mem_shuffles hs'
      cases s' with
      | nil => simp at hlen; omega
      | cons t s'' =>
        simp only [List.head?_cons] at hhead ih ⊢
        rw [des_cons_cons, ih]
        have hyx : y ≠ x := hxy.ne'
        by_cases htx : t = x
        · subst htx
          simp [hxy, hyx]
          omega
        · rcases b with _ | ⟨t', b''⟩
          · simp [htx] at hhead
          · have htt : t = t' := by simpa [htx] using hhead
            subst htt
            have hyt : y < t := (List.pairwise_cons.1 hb).1 t (by simp)
            simp [htx, hyx, not_lt.2 hyt.le]
  termination_by a b => a.length + b.length

/-- The defect vanishes when the first word is empty. -/
theorem shuffleDefect_nil_left (b : List α) : shuffleDefect [] b = 0 := by
  simp [shuffleDefect]

/-- The Eulerian coefficients of `d` and of `n - d` descents agree up to the sign `(-1) ^ n`. -/
theorem eul_succ_sub {n d : ℕ} (h : d ≤ n) : eul (n + 1) (n - d) = (-1) ^ n * eul (n + 1) d := by
  unfold eul
  have e : n + 1 - 1 = n := rfl
  rw [e, Nat.choose_symm h]
  have hs : (-1 : ℚ) ^ (n - d) = (-1) ^ n * (-1) ^ d := by
    have h1 : (-1 : ℚ) ^ n = (-1) ^ (n - d) * (-1) ^ d := by rw [← pow_add, Nat.sub_add_cancel h]
    have h2 : ((-1 : ℚ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    rw [h1, mul_assoc, h2, mul_one]
  rw [hs, mul_div_assoc]

/-- The defect vanishes when the second word is empty. -/
theorem shuffleDefect_nil_right (a : List α) : shuffleDefect a [] = 0 := by
  have h : des a ≤ a.length := (des_le_length_sub_one a).trans (Nat.sub_le _ _)
  simp only [shuffleDefect, shuffles_nil_right, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, List.length_nil, des_nil]
  rw [eul_succ_sub h, ← mul_assoc, ← mul_pow]
  simp

/-- The identity of binomial coefficients behind the base case. -/
theorem eul_base_identity (p q : ℕ) :
    ((p + (q + 1)).choose p : ℚ) * eul (p + 1 + (q + 1) + 1) p +
        ((p + 1 + q).choose (p + 1) : ℚ) * eul (p + 1 + (q + 1) + 1) (p + 1) -
      (-1) ^ (p + 1) * eul (p + 1 + (q + 1) + 1) (p + 1 - (p + 1 - 1) + 0) = 0 := by
  have e0 : p + 1 - (p + 1 - 1) + 0 = 1 := by omega
  have e1 : p + 1 + (q + 1) + 1 - 1 = p + q + 2 := by omega
  have e2 : p + (q + 1) = p + q + 1 := by omega
  have e3 : p + 1 + q = p + q + 1 := by omega
  rw [e0, e2, e3]
  unfold eul
  rw [e1, Nat.choose_one_right]
  have c1 := Nat.choose_mul_succ_eq (p + q + 1) p
  have c2 := Nat.choose_mul_succ_eq (p + q + 1) (p + 1)
  have e4 : p + q + 1 + 1 - p = q + 2 := by omega
  have e5 : p + q + 1 + 1 - (p + 1) = q + 1 := by omega
  rw [e4] at c1
  rw [e5] at c2
  have hA : (0 : ℚ) < ((p + q + 2).choose p : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hB : (0 : ℚ) < ((p + q + 2).choose (p + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hC1 : ((p + q + 1).choose p : ℚ) = ((p + q + 2).choose p : ℚ) * (q + 2) / (p + q + 2) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast c1
  have hC2 : ((p + q + 1).choose (p + 1) : ℚ) =
      ((p + q + 2).choose (p + 1) : ℚ) * (q + 1) / (p + q + 2) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast c2
  rw [hC1, hC2]
  push_cast
  field_simp
  ring

/-- The base case: the defect vanishes for a decreasing word `a` and an increasing word `b` of
greater letters. -/
theorem shuffleDefect_eq_zero_of_sorted {a b : List α} (ha : a.Pairwise (· > ·))
    (hb : b.Pairwise (· < ·)) (hab : ∀ u ∈ a, ∀ v ∈ b, u < v) : shuffleDefect a b = 0 := by
  rcases a with _ | ⟨x, a⟩
  · exact shuffleDefect_nil_left b
  rcases b with _ | ⟨y, b⟩
  · exact shuffleDefect_nil_right _
  have hxy : x < y := hab x (by simp) y (by simp)
  have hdes := des_of_mem_shuffles_of_sorted (x :: a) (y :: b) ha hb hab
  set K := (x :: a).length + (y :: b).length + 1 with hK
  have h1 : ((shuffles a (y :: b)).map (x :: ·)).map (fun s => eul K (des s)) =
      List.replicate ((a.length + (b.length + 1)).choose a.length) (eul K a.length) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [length_shuffles], ?_⟩
    intro c hc
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hc
    obtain ⟨s', hs', rfl⟩ := hc
    rw [hdes (x :: s') (by rw [shuffles_cons_cons]; simp [hs'])]
    simp
  have h2 : ((shuffles (x :: a) b).map (y :: ·)).map (fun s => eul K (des s)) =
      List.replicate ((a.length + 1 + b.length).choose (a.length + 1)) (eul K (a.length + 1)) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [length_shuffles], ?_⟩
    intro c hc
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hc
    obtain ⟨s', hs', rfl⟩ := hc
    rw [hdes (y :: s') (by rw [shuffles_cons_cons]; simp [hs'])]
    simp [hxy.ne']
  unfold shuffleDefect
  rw [← hK, shuffles_cons_cons, List.map_append, List.sum_append, h1, h2, List.sum_replicate,
    List.sum_replicate, des_of_pairwise_gt ha, des_of_pairwise_lt hb]
  simp only [hK, List.length_cons, nsmul_eq_mul]
  exact eul_base_identity a.length b.length

/-- The sum of the Eulerian coefficients over the shuffles of two words after the exchange of two
letters `x < x'` that are neighbours in value: the sum before the exchange, corrected by the sums
over the shuffles of the words without `x'`. -/
theorem sum_shuffles_map_swap {x x' : α} (hxx' : x < x') (a b : List α) (h : (a ++ b).Nodup)
    (hc : ∀ t ∈ a ++ b, ¬(x < t ∧ t < x')) (hN : 0 < a.length + b.length) :
    ((shuffles (a.map (Equiv.swap x x')) (b.map (Equiv.swap x x'))).map fun s =>
        eul (a.length + b.length + 1) (des s)).sum =
      ((shuffles a b).map fun s => eul (a.length + b.length + 1) (des s)).sum +
        (sgn x x' a *
            ((shuffles (a.erase x') b).map fun s => eul (a.length + b.length) (des s)).sum +
          sgn x x' b *
            ((shuffles a (b.erase x')).map fun s => eul (a.length + b.length) (des s)).sum) := by
  rw [shuffles_map, List.map_map,
    ← sum_shuffles_sgn hxx'.ne a b h fun s => eul (a.length + b.length) (des s),
    ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  have hp := perm_of_mem_shuffles a b s hs
  have hlen : s.length = a.length + b.length := by rw [hp.length_eq, List.length_append]
  have hne : s ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp only [List.length_nil] at hlen
    omega
  have key := eul_des_map_swap_sub hxx' s (hp.nodup_iff.mpr h)
    (fun t ht => hc t (hp.mem_iff.mp ht)) hne
  rw [hlen] at key
  simp only [Function.comp_apply]
  unfold sgn
  linarith

/-- Exchanging two letters `x < x'` that are neighbours in value keeps the defect, if the defect
vanishes for all shorter pairs of words. -/
theorem shuffleDefect_map_swap (a b : List α) (h : (a ++ b).Nodup) {x x' : α}
    (hx : x ∈ a ++ b) (hx' : x' ∈ a ++ b) (hlt : x < x')
    (hadj : ∀ t ∈ a ++ b, ¬(x < t ∧ t < x'))
    (ih : ∀ a' b' : List α, (a' ++ b').Nodup → a'.length + b'.length < a.length + b.length →
      shuffleDefect a' b' = 0) :
    shuffleDefect (a.map (Equiv.swap x x')) (b.map (Equiv.swap x x')) = shuffleDefect a b := by
  have hN : 0 < a.length + b.length := by
    rw [← List.length_append]
    exact List.length_pos_of_mem hx
  have hnd := List.nodup_append.mp h
  have hca : ∀ t ∈ a, ¬(x < t ∧ t < x') := fun t ht => hadj t (List.mem_append_left _ ht)
  have hcb : ∀ t ∈ b, ¬(x < t ∧ t < x') := fun t ht => hadj t (List.mem_append_right _ ht)
  -- the two sums over the shuffles of the words without `x'`, by the hypothesis
  have Ta : sgn x x' a *
      ((shuffles (a.erase x') b).map fun s => eul (a.length + b.length) (des s)).sum =
      sgn x x' a * ((-1) ^ (a.length - 1) *
        eul (a.length + b.length) (a.length - 1 - des (a.erase x') + des b)) := by
    by_cases hx'a : x' ∈ a
    · have hlen : (a.erase x').length = a.length - 1 := List.length_erase_of_mem hx'a
      have hpos : 0 < a.length := List.length_pos_of_mem hx'a
      have h0 := ih (a.erase x') b (h.sublist (List.erase_sublist.append_right b))
        (by rw [hlen]; omega)
      unfold shuffleDefect at h0
      have e : (a.erase x').length + b.length + 1 = a.length + b.length := by rw [hlen]; omega
      rw [e, hlen] at h0
      rw [sub_eq_zero.mp h0]
    · rw [sgn_eq_zero_of_notMem_right hx'a]
      simp
  have Tb : sgn x x' b *
      ((shuffles a (b.erase x')).map fun s => eul (a.length + b.length) (des s)).sum =
      sgn x x' b * ((-1) ^ a.length *
        eul (a.length + b.length) (a.length - des a + des (b.erase x'))) := by
    by_cases hx'b : x' ∈ b
    · have hlen : (b.erase x').length = b.length - 1 := List.length_erase_of_mem hx'b
      have hpos : 0 < b.length := List.length_pos_of_mem hx'b
      have h0 := ih a (b.erase x') (h.sublist (List.erase_sublist.append_left a))
        (by rw [hlen]; omega)
      unfold shuffleDefect at h0
      have e : a.length + (b.erase x').length + 1 = a.length + b.length := by rw [hlen]; omega
      rw [e] at h0
      rw [sub_eq_zero.mp h0]
    · rw [sgn_eq_zero_of_notMem_right hx'b]
      simp
  -- the numbers of descents and of neighbours
  have hA : (a.length = 0 ∧ des a = 0 ∧ des (a.map (Equiv.swap x x')) = 0 ∧
      adj x x' a + adj x' x a = 0) ∨
      (des a < a.length ∧ des (a.map (Equiv.swap x x')) < a.length) := by
    cases a with
    | nil => left; simp
    | cons u a =>
      right
      have h1 := des_le_length_sub_one (u :: a)
      have h2 := des_le_length_sub_one ((u :: a).map (Equiv.swap x x'))
      simp only [List.length_map, List.length_cons] at h1 h2 ⊢
      omega
  have hB : (b.length = 0 ∧ des b = 0 ∧ des (b.map (Equiv.swap x x')) = 0 ∧
      adj x x' b + adj x' x b = 0) ∨
      (des b < b.length ∧ des (b.map (Equiv.swap x x')) < b.length) := by
    cases b with
    | nil => left; simp
    | cons u b =>
      right
      have h1 := des_le_length_sub_one (u :: b)
      have h2 := des_le_length_sub_one ((u :: b).map (Equiv.swap x x'))
      simp only [List.length_map, List.length_cons] at h1 h2 ⊢
      omega
  have h7 : 0 < adj x x' a + adj x' x a → adj x x' b + adj x' x b = 0 := by
    intro hpos
    have hx'a : x' ∈ a := by
      by_contra hx'a
      rw [adj_eq_zero_of_notMem_right a hx'a, adj_eq_zero_of_notMem_left a hx'a] at hpos
      omega
    have hx'b : x' ∉ b := fun hb => hnd.2.2 x' hx'a x' hb rfl
    rw [adj_eq_zero_of_notMem_right b hx'b, adj_eq_zero_of_notMem_left b hx'b]
  have key := swap_arith a.length b.length (des a) (des (a.map (Equiv.swap x x'))) (des b)
    (des (b.map (Equiv.swap x x'))) (adj x x' a) (adj x' x a) (adj x x' b) (adj x' x b)
    (des (a.erase x')) (des (b.erase x'))
    (des_map_swap_add_adj hlt a hca) (des_map_swap_add_adj hlt b hcb)
    (adj_add_adj_le_one hlt.ne a hnd.1) (adj_add_adj_le_one hlt.ne b hnd.2.1)
    (des_erase_of_adj hlt a hnd.1 hca) (des_erase_of_adj hlt b hnd.2.1 hcb) h7 hA hB
  unfold shuffleDefect
  simp only [List.length_map]
  rw [sum_shuffles_map_swap hlt a b h hadj hN, Ta, Tb]
  unfold sgn
  linarith

/-- The defect of two words of `N` distinct letters vanishes if it vanishes for the words in the
letters `0, …, N - 1`. -/
theorem shuffleDefect_eq_zero_of_fin {N : ℕ} (a b : List α) (h : (a ++ b).Nodup)
    (hN : a.length + b.length = N)
    (hfin : ∀ a' b' : List (Fin N), (a' ++ b').Nodup → a'.length + b'.length = N →
      shuffleDefect a' b' = 0) : shuffleDefect a b = 0 := by
  classical
  have hcard : (a ++ b).toFinset.card = N := by
    rw [List.toFinset_card_of_nodup h, List.length_append, hN]
  obtain ⟨f, hf, hrange⟩ : ∃ f : Fin N → α, StrictMono f ∧ ∀ x ∈ a ++ b, x ∈ Set.range f := by
    refine ⟨_, ((a ++ b).toFinset.orderEmbOfFin hcard).strictMono, fun x hx => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simpa using hx
  obtain ⟨a', ha'⟩ : a ∈ Set.range (List.map f) := by
    rw [Set.range_list_map]
    exact fun x hx => hrange x (List.mem_append_left _ hx)
  obtain ⟨b', hb'⟩ : b ∈ Set.range (List.map f) := by
    rw [Set.range_list_map]
    exact fun x hx => hrange x (List.mem_append_right _ hx)
  have hnd : (a' ++ b').Nodup := by
    refine List.Nodup.of_map f ?_
    rw [List.map_append, ha', hb']
    exact h
  have hlen : a'.length + b'.length = N := by
    calc a'.length + b'.length = (a'.map f).length + (b'.map f).length := by simp
      _ = N := by rw [ha', hb', hN]
  rw [← ha', ← hb', shuffleDefect_map_strictMono hf]
  exact hfin a' b' hnd hlen

/-- The defect of two words in the letters `0, …, N - 1`, each occurring once, vanishes. -/
theorem shuffleDefect_fin : ∀ (N : ℕ) (a b : List (Fin N)), (a ++ b).Nodup →
    a.length + b.length = N → shuffleDefect a b = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro a b h hN
  have ih : ∀ a' b' : List (Fin N), (a' ++ b').Nodup → a'.length + b'.length < N →
      shuffleDefect a' b' = 0 :=
    fun a' b' h' hlt => shuffleDefect_eq_zero_of_fin a' b' h' rfl (IH _ hlt)
  by_cases ha0 : a = []
  · subst ha0
    exact shuffleDefect_nil_left b
  by_cases hb0 : b = []
  · subst hb0
    exact shuffleDefect_nil_right a
  have hm : 0 < a.length := List.length_pos_iff.2 ha0
  have hn : 0 < b.length := List.length_pos_iff.2 hb0
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  -- every letter occurs
  have hall : ∀ a b : List (Fin (n + 1)), (a ++ b).Nodup → a.length + b.length = n + 1 →
      ∀ x, x ∈ a ++ b := by
    intro a b h hN x
    have hc : (a ++ b).toFinset.card = Fintype.card (Fin (n + 1)) := by
      rw [List.toFinset_card_of_nodup h, List.length_append, hN, Fintype.card_fin]
    have hx : x ∈ (a ++ b).toFinset := by
      rw [Finset.eq_univ_of_card _ hc]
      exact Finset.mem_univ x
    simpa using hx
  -- the defect is invariant under every renaming of the letters
  have hperm : ∀ π : Equiv.Perm (Fin (n + 1)), ∀ a b : List (Fin (n + 1)), (a ++ b).Nodup →
      a.length + b.length = n + 1 →
      shuffleDefect (a.map π) (b.map π) = shuffleDefect a b := by
    intro π
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top π
    induction hπ using Submonoid.closure_induction with
    | mem π hπ =>
      obtain ⟨i, rfl⟩ := hπ
      intro a b h hN
      refine shuffleDefect_map_swap a b h (hall a b h hN _) (hall a b h hN _)
        (Fin.castSucc_lt_succ) (fun t _ ht => ?_) (fun a' b' h' hlt => ih a' b' h' (by omega))
      have h1 := ht.1
      have h2 := ht.2
      rw [Fin.lt_def] at h1 h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    | one =>
      intro a b _ _
      simp
    | mul π₁ π₂ _ _ h₁ h₂ =>
      intro a b h hN
      have e : ∀ l : List (Fin (n + 1)), l.map ⇑(π₁ * π₂) = (l.map π₂).map π₁ := by
        intro l
        simp [Equiv.Perm.coe_mul]
      rw [e, e, h₁ _ _ (by rw [← List.map_append]; exact h.map π₂.injective) (by simpa using hN),
        h₂ a b h hN]
  -- the word `a` reversed followed by `b` is an arrangement of all letters
  have hclen : (a.reverse ++ b).length = n + 1 := by
    rw [List.length_append, List.length_reverse, hN]
  have hcnd : (a.reverse ++ b).Nodup :=
    (List.Perm.append_right b (List.reverse_perm a)).nodup_iff.2 h
  have hinj : Function.Injective
      (fun i : Fin (n + 1) => (a.reverse ++ b)[i.val]'(by rw [hclen]; exact i.isLt)) := by
    intro i j hij
    exact Fin.ext (hcnd.getElem_inj_iff.1 hij)
  let π : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hπc : (List.finRange (n + 1)).map π = a.reverse ++ b := by
    apply List.ext_getElem
    · simp [hclen]
    · intro i h1 h2
      simp only [π, List.getElem_map, List.getElem_finRange]
      rfl
  have hsplit : (List.finRange (n + 1)).take a.length ++ (List.finRange (n + 1)).drop a.length =
      List.finRange (n + 1) := List.take_append_drop _ _
  have hpw : ((List.finRange (n + 1)).take a.length ++
      (List.finRange (n + 1)).drop a.length).Pairwise (· < ·) := by
    rw [hsplit]
    exact (List.sortedLT_finRange (n + 1)).pairwise
  rw [List.pairwise_append] at hpw
  have ha0 : (((List.finRange (n + 1)).take a.length).reverse).map π = a := by
    rw [List.map_reverse, List.map_take, hπc, List.take_left' (by simp), List.reverse_reverse]
  have hb0 : ((List.finRange (n + 1)).drop a.length).map π = b := by
    rw [List.map_drop, hπc, List.drop_left' (by simp)]
  have hbase : shuffleDefect ((List.finRange (n + 1)).take a.length).reverse
      ((List.finRange (n + 1)).drop a.length) = 0 :=
    shuffleDefect_eq_zero_of_sorted (List.pairwise_reverse.2 hpw.1) hpw.2.1
      (fun u hu v hv => hpw.2.2 u (List.mem_reverse.1 hu) v hv)
  have hnd0 : (((List.finRange (n + 1)).take a.length).reverse ++
      (List.finRange (n + 1)).drop a.length).Nodup := by
    refine (List.Perm.append_right _ (List.reverse_perm _)).nodup_iff.2 ?_
    rw [hsplit]
    exact List.nodup_finRange _
  have hlen0 : (((List.finRange (n + 1)).take a.length).reverse).length +
      ((List.finRange (n + 1)).drop a.length).length = n + 1 := by
    simp
    omega
  rw [← ha0, ← hb0, hperm π _ _ hnd0 hlen0, hbase]

/-- LMO-W1. The sum of the Eulerian coefficients over the shuffles of two words with distinct
letters. -/
theorem sum_shuffles_eul (a b : List α) (h : (a ++ b).Nodup) :
    ((shuffles a b).map fun s => eul (a.length + b.length + 1) (des s)).sum =
      (-1) ^ a.length * eul (a.length + b.length + 1) (a.length - des a + des b) :=
  sub_eq_zero.1 (shuffleDefect_eq_zero_of_fin a b h rfl (shuffleDefect_fin _))

end defect

end EulerianWords
