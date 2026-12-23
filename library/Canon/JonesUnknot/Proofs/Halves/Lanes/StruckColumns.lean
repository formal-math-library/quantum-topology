/-
Letters that need not follow the words of many discs.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.LetterColumns
import Canon.JonesUnknot.Proofs.Halves.LetterMasks

/-!
# Letters that need not follow words, in columns

For each letter there is a column that tells for many words, one in each lane, whether the letter
need not follow the word.  When a letter is read in each lane, those before it are put into the
columns, and then all letters change their order with the new one.

## Main definitions

* `RefinedNotions.JonesUnknot.LetterColumns.Strikes`: what the columns tell.
* `RefinedNotions.JonesUnknot.LetterColumns.strike`: the columns after a letter is read in each lane.

## Main result

* `RefinedNotions.JonesUnknot.LetterColumns.Strikes.cons`: the new columns are right.
-/

namespace RefinedNotions

namespace Lanes

variable {E : Type} {T : Type*} {L : Lanes E} {val : E → ℕ → T} {j : ℕ}

/-- The element that stands at the place `k` of a state after all rims are turned. -/
theorem val_turnBy (hL : L.Selects val) (hj : j < L.width) (cs : List ℕ) (t : ℕ → ℕ) (s : ℕ → E)
    (k : ℕ) : val (turnBy L cs t s k) j = val (s (t^[digit cs j] k)) j := by
  induction cs generalizing t s with
  | nil => rfl
  | cons c cs ih =>
    refine (ih _ _).trans ((hL _ _ _ j hj).trans ?_)
    have h : ∀ n, (fun k => t (t k))^[n] k = t^[2 * n] k := fun n => by
      rw [Function.iterate_mul]
      rfl
    rw [call_eq, h, digit]
    cases c.testBit j with
    | false => simp
    | true => rw [if_pos rfl, ← Function.iterate_succ_apply' t, Bool.toNat_true, add_comm]

end Lanes

namespace JonesUnknot

open Disc
open Lanes (item call digit)

namespace LetterColumns

/-- The lanes in which the number with the digits `cs` is at least `r`. -/
def atLeast (N : ℕ) (cs : List ℕ) : ℕ → ℕ :=
  cs.rec (fun r => bif Nat.beq r 0 then Nat.sub (Nat.shiftLeft 1 N) 1 else 0) fun c _ f r =>
    bif Nat.beq (Nat.mod r 2) 0 then f (Nat.div r 2) else
      Nat.lor (f (Nat.succ (Nat.div r 2))) (Nat.land c (f (Nat.div r 2)))

/-- The lanes in which a letter with the digits `ps` of its place and `qs` of its kind comes after
the letter at the place `r` in the order. -/
def later (N : ℕ) (ps qs : List ℕ) (r : ℕ) : ℕ :=
  let q := 2 * (r / 16)
  let p := r % 16 / 2
  atLeast N qs (q + 2) ||| atLeast N qs q &&& atLeast N ps (p + 1) |||
    atLeast N qs (q + 1 + r % 2) &&& atLeast N ps p

variable {N j r : ℕ} {ps qs : List ℕ}

/-- These lanes are right. -/
theorem testBit_atLeast (hj : j < N) (cs : List ℕ) (r : ℕ) :
    (atLeast N cs r).testBit j = decide (r ≤ digit cs j) := by
  induction cs generalizing r with
  | nil =>
    change (bif Nat.beq r 0 then 1 <<< N - 1 else 0).testBit j = decide (r ≤ 0)
    cases r with
    | zero => simp [Nat.one_shiftLeft, hj]
    | succ r => simp [show Nat.beq (r + 1) 0 = false from rfl]
  | cons c cs ih =>
    change (bif Nat.beq (r % 2) 0 then atLeast N cs (r / 2) else
      atLeast N cs (r / 2 + 1) ||| c &&& atLeast N cs (r / 2)).testBit j = _
    rw [digit]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · rw [h, show Nat.beq 0 0 = true from rfl, cond_true, ih, Bool.eq_iff_iff, decide_eq_true_iff,
        decide_eq_true_iff]
      cases c.testBit j <;> simp <;> omega
    · rw [h, show Nat.beq 1 0 = false from rfl, cond_false, Nat.testBit_or, Nat.testBit_and, ih, ih,
        Bool.eq_iff_iff]
      cases c.testBit j <;> simp <;> omega

/-- These letters come later. -/
theorem lt_rank_of_testBit_later (hj : j < N) {i : ℕ} (hi : i < 48) (hr : r < 48)
    (hp : digit ps j = letterPlace i) (hq : digit qs j = letterKind i)
    (h : (later N ps qs r).testBit j = true) : r < rank i := by
  simp only [later, Nat.testBit_or, Nat.testBit_and, testBit_atLeast hj, hp, hq] at h
  have key : ∀ i < 48, ∀ r < 48, (decide (2 * (r / 16) + 2 ≤ letterKind i) ||
      decide (2 * (r / 16) ≤ letterKind i) && decide (r % 16 / 2 + 1 ≤ letterPlace i) ||
      decide (2 * (r / 16) + 1 + r % 2 ≤ letterKind i) && decide (r % 16 / 2 ≤ letterPlace i)) =
        true → r < rank i := by decide +kernel
  exact key i hi r hr h

/-- The place in the order of a letter that makes the same disc as the letter `l` at a disc with `n`
arcs on its rim. -/
def firstRank (n l : ℕ) : ℕ := rank (if n = 4 ∧ l % 6 / 2 = 1 then l % 12 else l)

/-- The number of arcs on the rim and the letter for the column with the number `k`. -/
def unindex (k : ℕ) : ℕ × ℕ :=
  if k < 24 then (4, k) else if k < 60 then (6, k - 24) else (8, k - 60)

/-- The columns of the letters that need not follow the words or come before the next letters, which
have the digits `ps` of their places and `qs` of their kinds.  Only those are left that make at most
`b` arcs on the rim. -/
def strike (N b : ℕ) (ps qs : List ℕ) (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  let g := unindex k
  bif Nat.ble 4 (endsAfter g.1 g.2) && Nat.ble (endsAfter g.1 g.2) b then
    call s k ||| later N ps qs (firstRank g.1 g.2) else 0

/-- The columns of `s` tell letters that need not follow the word `w`. -/
def Strikes (m : ℕ → ℕ) (S : Disc) (w : List ℕ) (s : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ l < 6 * (made S w).rim.length, (s (index (made S w).rim.length l)).testBit j →
    IsWord m S (l :: w) → IsStruck m S w l

variable {m : ℕ → ℕ} {S : Disc} {w : List ℕ} {s : ℕ → ℕ} {b i n : ℕ}

/-- The letters that come before another one. -/
theorem testBit_older_of_lt (hn : n ∈ [4, 6, 8]) (hi : i < 48) {g : ℕ} (hg : g < 6 * n)
    (h : firstRank n g < rank i) : (older n i).testBit (rank g) = true := by
  have key : ([4, 6, 8].all fun n => (List.range 48).all fun i => (List.range (6 * n)).all fun g =>
      !decide (firstRank n g < rank i) || (older n i).testBit (rank g)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at key
  exact (key n hn i hi g hg).resolve_left (not_not.2 h)

/-- The letter for its own column. -/
theorem unindex_index (hn : n ∈ [4, 6, 8]) {l : ℕ} (hl : l < 6 * n) :
    unindex (index n l) = (n, l) := by
  have key : ∀ n ∈ [4, 6, 8], ∀ l < 6 * n, unindex (index n l) = (n, l) := by decide +kernel
  exact key n hn l hl

/-- The letters from which the others come are right. -/
theorem exists_exchange_of_mem (hn : n ∈ [4, 6, 8]) (hi : i < 6 * n) (hi' : i < 48)
    (h4 : endsAfter n i ∈ [4, 6, 8]) {l k : ℕ} (hl : l < 6 * endsAfter n i)
    (hk : k ∈ item [] (item [] shrinkingTable (letterKind i)) (index (endsAfter n i) l)) :
    k = 108 ∧ AreShrinking n i l ∨ k ≠ 108 ∧ ∃ g < 6 * n, (further 6 6 6)^[letterPlace i] k =
      index n g ∧ ∃ h s, exchangeLetters n i l = some (g, h, s) ∧ (endsAfter n g ≤ 8 → h < 48) := by
  have key : ((List.range 6).all fun q => (List.range 108).all fun x =>
      (item [] (item [] shrinkingTable q) x).all fun k => (List.range 8).all fun p =>
        let e := unindex x
        let n := e.1 + 2 * (3 - q / 2) - 4
        let i := letter p (3 - q / 2) q
        let k' := (further 6 6 6)^[p] k
        let g := unindex k'
        Nat.ble n p || Nat.ble 9 n || bif Nat.beq k 108 then decide (AreShrinking n i e.2) else
          Nat.beq (index n g.2) k' && Nat.blt g.2 (6 * n) && (exchangeLetters n i e.2).any fun y =>
            Nat.beq y.1 g.2 && (Nat.ble 9 (endsAfter n g.2) || Nat.blt y.2.1 48)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range] at key
  have hq : letterKind i < 6 := by
    unfold letterKind
    split_ifs
    omega
  have hp : letterPlace i = i / 6 := if_pos hi'
  have h1 := key _ hq _ (index_lt h4 hl) k hk (letterPlace i) (by omega)
  have hn8 : 4 ≤ n ∧ n ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have he : endsAfter n i + 2 * (3 - letterKind i / 2) - 4 = n := by
    unfold endsAfter letterKind
    rw [if_pos hi', if_pos hi']
    omega
  have hi2 : letter (letterPlace i) (3 - letterKind i / 2) (letterKind i) = i := by
    unfold letter letterPlace letterKind
    rw [if_pos hi', if_pos hi']
    omega
  simp only [unindex_index h4 hl, he, hi2] at h1
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h1
  replace h1 := h1.resolve_left (by omega)
  by_cases h108 : k = 108
  · subst h108
    exact Or.inl ⟨rfl, by simpa using h1⟩
  · rw [Bool.eq_false_iff.2 fun h => h108 (Nat.eq_of_beq_eq_true h), cond_false, Bool.and_eq_true,
      Bool.and_eq_true, Option.any_eq_true] at h1
    obtain ⟨⟨h2, h3⟩, ⟨g, h, s⟩, h4, h5⟩ := h1
    rw [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h5
    obtain ⟨h5, h6⟩ := h5
    obtain rfl : g = _ := Nat.eq_of_beq_eq_true h5
    exact Or.inr ⟨h108, _, by simpa using h3, (Nat.eq_of_beq_eq_true h2).symm, h, s, h4, fun h7 =>
      by simpa using h6.resolve_left (by omega)⟩

/-- **The columns for words with one more letter.** -/
theorem Strikes.cons (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h : Strikes m S w s j) (hw : IsWord m S (i :: w)) (hj : j < N)
    (hb : b ≤ m ((made S w).size + 1)) (hp : digit ps j = letterPlace i)
    (hq : digit qs j = letterKind i) :
    Strikes m S (i :: w) ((Directions.sets N 1).step (further 6 6 6) (union N shrinkingTable) ps qs
      (strike N b ps qs s)) j := by
  intro l hl hbit hjw
  have hval : ∀ {a b : ℕ}, (fun k : Fin 1 => a.testBit (k * N + j)) =
      (fun k : Fin 1 => b.testBit (k * N + j)) → a.testBit j = b.testBit j := fun h => by
    simpa using congrFun h 0
  have hw' := hw
  cases hw' with
  | cons h0 hil h4 h8 =>
  obtain ⟨hg, hn⟩ := h0.isGrown hm hS
  obtain ⟨-, he⟩ := hw.isGrown hm hS
  have hn3 : 3 ≤ (made S w).rim.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  have hends := length_rim_step (hil.canRead hn3)
  rw [made, hends] at hl hbit he
  -- the column of the letter comes from old ones
  rw [Lanes.step, hval (Lanes.val_choose (L := Directions.sets N 1) Directions.selects_sets hj _ _),
    hq] at hbit
  obtain ⟨k, hk, hbit⟩ := exists_of_testBit_union hbit
  have hi : i < 48 := by
    by_contra hi
    rw [Lanes.item_eq (l := shrinkingTable), List.getD_eq_default _ _ (by
      rw [letterKind, if_neg hi]
      exact le_add_right (by decide))] at hk
    simp [item] at hk
  rw [IsLetter, if_pos hi] at hil
  have hl48 : l < 48 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  rcases exists_exchange_of_mem hn hil hi he hl hk with ⟨-, H⟩ | ⟨h108, g, hg6, e, k', s', H, hk'⟩
  · refine Or.inl ?_
    rw [made, made, step_of_lt _ hi, step_of_lt _ hl48]
    exact (isRelation_of_areShrinking H (made S w) 10 hg rfl).shrinks le_rfl
  replace hbit := hbit.resolve_left h108
  rw [hval (Lanes.val_turnBy (L := Directions.sets N 1) Directions.selects_sets hj _ _ _ _), hp, e,
    strike, unindex_index hn hg6] at hbit
  dsimp only at hbit
  cases hB : Nat.ble 4 (endsAfter (made S w).rim.length g) &&
      Nat.ble (endsAfter (made S w).rim.length g) b with
  | false => simp [hB] at hbit
  | true =>
    rw [hB, cond_true, Lanes.call_eq, Nat.testBit_or, Bool.or_eq_true] at hbit
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hB
    have hg48 : g < 48 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    have hends' := length_rim_step (A := made S w) (i := g) (Or.inl ⟨hg48, hn3⟩)
    have hv : IsWord m S (g :: w) := h0.cons (by rwa [IsLetter, if_pos hg48])
      (by rw [made, hends']; exact hB.1) (by
        rw [made, hends', size_step, if_pos hg48]
        exact hB.2.trans hb)
    refine hw.isStruck_of_exchange hm hS hi hjw hl48 hv hg48 (hk' ?_) H
      (hbit.imp (fun h1 => h g hg6 h1 hv) fun h1 => testBit_older_of_lt hn hi hg6
        (lt_rank_of_testBit_later hj hi ?_ hp hq h1))
    · exact hB.2.trans (hb.trans (hm _))
    · rw [firstRank]
      split_ifs
      · exact (letterAt_rank (by omega)).2
      · exact (letterAt_rank hg48).2

end LetterColumns

end JonesUnknot

end RefinedNotions
