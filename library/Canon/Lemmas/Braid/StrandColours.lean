/-
Braid words with coloured strands: deleting strands, and crossings between two colours.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Equiv.Basic

/-!
# Braid words with coloured strands

The strands of a braid get colours: the strand that is in the position `k` at the top has the colour
`col k`.  This file follows the colours through a word, which is a list of letters `(i, b)`, the
letter `(i, b)` exchanging the strands in the positions `i` and `i + 1`.

If only the strands of one colour are kept, the letters at which both strands are kept stay, with
their numbers counted among the kept strands, and the other letters are dropped.  For the strands of
one component of the closure this gives a word for this component, and the signed number of
crossings between two colours gives the linking number of two components.

## Main definitions

* `Braid.coloursAfter col w`: the colours of the positions after the word `w`.
* `Braid.keptLetters keep w`: the letters that are left of the word `w` when only the strands in
  the positions `k` with `keep k = true` at the top are kept.
* `Braid.colourCrossings c d col w`: the signed number of crossings between the strands of the
  colours `c` and `d`.
-/

namespace Braid

variable {C : Type*}

/-! ### The colours after a word -/

/-- The colours of the positions after a braid word, if the position `k` has the colour `col k`
before it. -/
def coloursAfter (col : ℕ → C) : List (ℕ × Bool) → ℕ → C
  | [] => col
  | x :: w => coloursAfter (col ∘ Equiv.swap x.1 (x.1 + 1)) w

/-- The colours after a word in two parts. -/
theorem coloursAfter_append (w w' : List (ℕ × Bool)) (col : ℕ → C) :
    coloursAfter col (w ++ w') = coloursAfter (coloursAfter col w) w' := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih => exact ih _

/-- The colours after a word, after a change of the names of the colours. -/
theorem coloursAfter_comp {D : Type*} (g : C → D) (w : List (ℕ × Bool)) (col : ℕ → C) :
    coloursAfter (g ∘ col) w = g ∘ coloursAfter col w := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih => exact ih _

/-- A word on the strands before `N` does not move the strands from `N` on. -/
theorem coloursAfter_of_le {N k : ℕ} (hk : N ≤ k) {w : List (ℕ × Bool)}
    (hw : ∀ x ∈ w, x.1 + 1 < N) (col : ℕ → C) : coloursAfter col w k = col k := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x List.mem_cons_self
    rw [coloursAfter, ih fun y hy => hw y (List.mem_cons_of_mem x hy), Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- The colours after a word on `N` strands, from the colours of the first `N` positions. -/
theorem coloursAfter_eq {N : ℕ} {w : List (ℕ × Bool)} (hw : ∀ x ∈ w, x.1 + 1 < N)
    {col col' : ℕ → C} (h : ∀ k < N, coloursAfter col w k = col' k)
    (h' : ∀ k, N ≤ k → col k = col' k) : coloursAfter col w = col' := by
  funext k
  rcases lt_or_ge k N with hk | hk
  · exact h k hk
  · rw [coloursAfter_of_le hk hw, h' k hk]

/-- An exchange of two positions of the same colour does not change the colours. -/
theorem comp_swap_eq_self {col : ℕ → C} {i : ℕ} (hi : col i = col (i + 1)) :
    col ∘ Equiv.swap i (i + 1) = col := by
  funext k
  rw [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hi]
  · rw [h2, hi]
  · rfl

/-- Powers of a generator whose two strands have the same colour do not change the colours. -/
theorem coloursAfter_replicate {col : ℕ → C} {i : ℕ} (hi : col i = col (i + 1)) (b : Bool)
    (a : ℕ) : coloursAfter col (List.replicate a (i, b)) = col := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ, coloursAfter, comp_swap_eq_self hi, ih]

/-- An exchange of two positions, seen from the position `m` on. -/
theorem comp_swap_comp_add (m i : ℕ) (col : ℕ → C) :
    (fun k => (col ∘ Equiv.swap (m + i) (m + i + 1)) (m + k)) =
      (fun k => col (m + k)) ∘ Equiv.swap i (i + 1) := by
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega

/-- A word that is moved `m` places to the right does not change the colours before the position
`m`, and changes those from there on as the word does. -/
theorem coloursAfter_map_add (m : ℕ) (w : List (ℕ × Bool)) (col : ℕ → C) :
    (∀ k < m, coloursAfter col (w.map fun x => (m + x.1, x.2)) k = col k) ∧
      ∀ k, coloursAfter col (w.map fun x => (m + x.1, x.2)) (m + k) =
        coloursAfter (fun k => col (m + k)) w k := by
  induction w generalizing col with
  | nil => exact ⟨fun k _ => rfl, fun k => rfl⟩
  | cons x w ih =>
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · rw [List.map_cons, coloursAfter, (ih _).1 k hk, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rw [List.map_cons, coloursAfter, (ih _).2 k, comp_swap_comp_add, coloursAfter]

/-- A word that is moved `m` places to the right keeps the colours if the word does so with the
colours from the position `m` on. -/
theorem coloursAfter_map_add_eq_self {m : ℕ} {w : List (ℕ × Bool)} {col : ℕ → C}
    (h : coloursAfter (fun k => col (m + k)) w = fun k => col (m + k)) :
    coloursAfter col (w.map fun x => (m + x.1, x.2)) = col := by
  obtain ⟨h1, h2⟩ := coloursAfter_map_add m w col
  funext k
  rcases lt_or_ge k m with hk | hk
  · exact h1 k hk
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [h2, h]

/-! ### Deleting strands -/

/-- The letters that are left of a braid word when only the strands are kept that are in the
positions `k` with `keep k = true` at the top.  A letter stays if both of its strands are kept, and
its number is the number of kept strands before them; after each letter the two strands have
exchanged their positions. -/
def keptLetters (keep : ℕ → Bool) : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | x :: w => (if keep x.1 && keep (x.1 + 1) then [(Nat.count (keep · = true) x.1, x.2)] else []) ++
      keptLetters (keep ∘ Equiv.swap x.1 (x.1 + 1)) w

/-- An exchange of the positions `i` and `i + 1` does not change the number of kept strands before
a position up to `i`. -/
theorem count_comp_swap_of_le (keep : ℕ → Bool) (i : ℕ) :
    ∀ {k : ℕ}, k ≤ i → Nat.count ((keep ∘ Equiv.swap i (i + 1)) · = true) k =
      Nat.count (keep · = true) k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.count_succ, Nat.count_succ, count_comp_swap_of_le keep i (by omega),
      Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- An exchange of the positions `i` and `i + 1` does not change the number of kept strands before
a position from `i + 2` on. -/
theorem count_comp_swap_add (keep : ℕ → Bool) (i : ℕ) :
    ∀ k : ℕ, Nat.count ((keep ∘ Equiv.swap i (i + 1)) · = true) (i + 2 + k) =
      Nat.count (keep · = true) (i + 2 + k)
  | 0 => by
    rw [add_zero, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
      count_comp_swap_of_le keep i le_rfl, Function.comp_apply, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    omega
  | k + 1 => by
    rw [← add_assoc, Nat.count_succ, Nat.count_succ, count_comp_swap_add keep i k,
      Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- The number of a kept strand among the kept strands after an exchange of the positions `i` and
`i + 1`: it changes only if both strands in these positions are kept, and then the two numbers are
exchanged as well. -/
theorem count_comp_swap (keep : ℕ → Bool) (i : ℕ) {k : ℕ} (hk : keep k = true) :
    Nat.count ((keep ∘ Equiv.swap i (i + 1)) · = true) (Equiv.swap i (i + 1) k) =
      if keep i && keep (i + 1) then
        Equiv.swap (Nat.count (keep · = true) i) (Nat.count (keep · = true) i + 1)
          (Nat.count (keep · = true) k)
      else Nat.count (keep · = true) k := by
  rcases lt_trichotomy k i with h | rfl | h
  · rw [Equiv.swap_apply_of_ne_of_ne h.ne (by omega), count_comp_swap_of_le keep i h.le]
    have := Nat.count_strict_mono (p := (keep · = true)) hk h
    rw [Equiv.swap_apply_of_ne_of_ne this.ne (by omega), ite_self]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Nat.count_succ,
      count_comp_swap_of_le keep k le_rfl, Function.comp_apply, Equiv.swap_apply_left, hk,
      Bool.true_and]
    split_ifs <;> rfl
  · rcases eq_or_ne k (i + 1) with rfl | h'
    · rw [Equiv.swap_apply_right, count_comp_swap_of_le keep i le_rfl, Nat.count_succ, hk,
        Bool.and_true]
      split_ifs <;> simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ k by omega)
      rw [Equiv.swap_apply_of_ne_of_ne h.ne' h', count_comp_swap_add]
      split_ifs with hh
      · rw [Bool.and_eq_true] at hh
        have h1 := Nat.count_strict_mono (p := (keep · = true)) hh.2
          (show i + 1 < i + 2 + j by omega)
        have h2 := Nat.count_strict_mono (p := (keep · = true)) hh.1 (Nat.lt_add_one i)
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · rfl

/-- The kept ones of `n` strands are numbered by the number of kept strands before them. -/
theorem exists_equiv_val_eq_count (keep : ℕ → Bool) (n : ℕ) :
    ∃ ι : {k : Fin n // keep k = true} ≃ Fin (Nat.count (keep · = true) n),
      ∀ k, (ι k : ℕ) = Nat.count (keep · = true) k.1 := by
  refine ⟨Equiv.ofBijective (fun k => ⟨Nat.count (keep · = true) k.1,
    Nat.count_strict_mono (p := (keep · = true)) k.2 k.1.isLt⟩) ⟨fun a b hab => ?_, fun i => ?_⟩,
    fun k => rfl⟩
  · exact Subtype.ext (Fin.ext (Nat.count_injective (p := (keep · = true)) a.2 b.2
      (congrArg Fin.val hab)))
  · have hi : ∀ hf : (Set.ofPred (keep · = true)).Finite, i.val < hf.toFinset.card := fun hf =>
      i.isLt.trans_le (Nat.count_le_card hf n)
    exact ⟨⟨⟨Nat.nth (keep · = true) i, Nat.nth_lt_of_lt_count i.isLt⟩, Nat.nth_mem _ hi⟩,
      Fin.ext (Nat.count_nth hi)⟩

/-- What is left of a word in two parts, when strands are deleted. -/
theorem keptLetters_append (w w' : List (ℕ × Bool)) (keep : ℕ → Bool) :
    keptLetters keep (w ++ w') = keptLetters keep w ++ keptLetters (coloursAfter keep w) w' := by
  induction w generalizing keep with
  | nil => rfl
  | cons x w ih =>
    rw [List.cons_append, keptLetters, ih, keptLetters, coloursAfter, List.append_assoc]

/-- What is left of a power of a generator whose two strands are kept. -/
theorem keptLetters_replicate {keep : ℕ → Bool} {i : ℕ} (hi : keep i = true)
    (hi' : keep (i + 1) = true) (b : Bool) (a : ℕ) :
    keptLetters keep (List.replicate a (i, b)) =
      List.replicate a (Nat.count (keep · = true) i, b) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, List.replicate_succ, keptLetters,
      comp_swap_eq_self (hi.trans hi'.symm), ih, hi, hi']
    rfl

/-- What is left of a word that is moved `m` places to the right. -/
theorem keptLetters_map_add (m : ℕ) (w : List (ℕ × Bool)) (keep : ℕ → Bool) :
    keptLetters keep (w.map fun x => (m + x.1, x.2)) =
      (keptLetters (fun k => keep (m + k)) w).map fun x =>
        (Nat.count (keep · = true) m + x.1, x.2) := by
  induction w generalizing keep with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons, keptLetters, keptLetters, ih, comp_swap_comp_add,
      count_comp_swap_of_le keep _ (by omega), List.map_append, Nat.count_add, add_assoc]
    congr 1
    split_ifs <;> rfl

/-! ### Crossings between two colours -/

variable [DecidableEq C]

/-- The signed number of crossings of a braid word between a strand of the colour `c` and a strand
of the colour `d`, if the position `k` has the colour `col k` at the top. -/
def colourCrossings (c d : C) (col : ℕ → C) : List (ℕ × Bool) → ℤ
  | [] => 0
  | x :: w => (if (col x.1 = c ∧ col (x.1 + 1) = d) ∨ (col x.1 = d ∧ col (x.1 + 1) = c) then
      (if x.2 then 1 else -1) else 0) + colourCrossings c d (col ∘ Equiv.swap x.1 (x.1 + 1)) w

/-- The crossings between two colours in a word in two parts. -/
theorem colourCrossings_append (c d : C) (w w' : List (ℕ × Bool)) (col : ℕ → C) :
    colourCrossings c d col (w ++ w') =
      colourCrossings c d col w + colourCrossings c d (coloursAfter col w) w' := by
  induction w generalizing col with
  | nil => rw [List.nil_append, colourCrossings, coloursAfter, zero_add]
  | cons x w ih =>
    rw [List.cons_append, colourCrossings, ih, colourCrossings, coloursAfter, add_assoc]

/-- A power of a generator whose two strands have the same colour has no crossings between two
different colours. -/
theorem colourCrossings_replicate {c d : C} (hcd : c ≠ d) {col : ℕ → C} {i : ℕ}
    (hi : col i = col (i + 1)) (b : Bool) (a : ℕ) :
    colourCrossings c d col (List.replicate a (i, b)) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, colourCrossings, comp_swap_eq_self hi, ih, add_zero, if_neg]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hcd (h1.symm.trans (hi.trans h2))
    · exact hcd (h2.symm.trans (hi.symm.trans h1))

/-- The crossings between two colours in a word that is moved `m` places to the right. -/
theorem colourCrossings_map_add (c d : C) (m : ℕ) (w : List (ℕ × Bool)) (col : ℕ → C) :
    colourCrossings c d col (w.map fun x => (m + x.1, x.2)) =
      colourCrossings c d (fun k => col (m + k)) w := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, colourCrossings, colourCrossings, ih, comp_swap_comp_add]; rfl

/-- The crossings between two colours after a change of the names of the colours. -/
theorem colourCrossings_comp {D : Type*} [DecidableEq D] {g : C → D} (hg : Function.Injective g)
    (c d : C) (w : List (ℕ × Bool)) (col : ℕ → C) :
    colourCrossings (g c) (g d) (g ∘ col) w = colourCrossings c d col w := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih =>
    rw [colourCrossings, colourCrossings, Function.comp_assoc, ih]
    simp only [Function.comp_apply, hg.eq_iff]

/-- The crossings between two colours in a word on `N` strands only depend on the colours of the
first `N` positions. -/
theorem colourCrossings_congr (c d : C) {N : ℕ} {w : List (ℕ × Bool)} (hw : ∀ x ∈ w, x.1 + 1 < N)
    {col col' : ℕ → C} (h : ∀ k < N, col k = col' k) :
    colourCrossings c d col w = colourCrossings c d col' w := by
  induction w generalizing col col' with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x List.mem_cons_self
    rw [colourCrossings, colourCrossings, h x.1 (by omega), h (x.1 + 1) hx]
    congr 1
    refine ih (fun y hy => hw y (List.mem_cons_of_mem x hy)) fun k hk => h _ ?_
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- The crossings between two colours are symmetric in the colours. -/
theorem colourCrossings_comm (c d : C) (w : List (ℕ × Bool)) (col : ℕ → C) :
    colourCrossings c d col w = colourCrossings d c col w := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih =>
    rw [colourCrossings, colourCrossings, ih]
    exact congrArg (· + _) (if_congr or_comm rfl rfl)

/-- There are no crossings with a colour that does not occur. -/
theorem colourCrossings_of_forall_ne {c : C} (d : C) {N : ℕ} {w : List (ℕ × Bool)}
    (hw : ∀ x ∈ w, x.1 + 1 < N) {col : ℕ → C} (hc : ∀ k < N, col k ≠ c) :
    colourCrossings c d col w = 0 := by
  induction w generalizing col with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x List.mem_cons_self
    have h' : ∀ k < N, (col ∘ Equiv.swap x.1 (x.1 + 1)) k ≠ c := fun k hk => hc _ (by
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega)
    rw [colourCrossings, ih (fun y hy => hw y (List.mem_cons_of_mem x hy)) h', if_neg, add_zero]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hc _ (by omega) h
    · exact hc _ hx h

end Braid
