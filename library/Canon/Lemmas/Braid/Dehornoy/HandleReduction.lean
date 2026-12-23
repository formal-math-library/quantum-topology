import Canon.Lemmas.Braid.Dehornoy.Moves
import Mathlib.Order.WellFoundedSet

/-!
# Handle reduction in a Garside arena

This file proves the combinatorial core of Dehornoy's comparison property (Property C): inside a
finite arena `X` (see `HandleReduction.Arena`), every walk is equivalent, with the same end
points, to a walk along a word that is empty or *definite*: for the least index `i` that occurs
in it, the letter `(i, false)` does not occur or the letter `(i, true)` does not occur.

The proof is a descending induction on the index `i`. For words whose letters have index at
least `i`, call a letter of index `i` an up step if it is positive and a down step if it is
negative. A *peak* `s i * v * (s i)⁻¹`, with `v` free of the index `i` and already definite for
`i + 1`, is rewritten by reversing moves into a word whose letters of index `i` all have the same
sign (`reduce_peak`), and so is a *valley* `(s i)⁻¹ * v * s i` (`reduce_valley`). The vertices of
the arena are partially ordered by `c < c'` when the image of `c⁻¹ * c'` in a group is the value
of a word that is positive for the index `i`; this is a strict order as soon as such values are
never trivial (Dehornoy's Property A), hence a well-founded one on a finite arena. Removing a
peak only creates peaks at strictly lower vertices and removing a valley only creates valleys at
strictly higher ones, so that well-founded induction first removes all peaks (`exists_peakFree`)
and then the remaining valley (`exists_monotone_of_peakFree`).

## Main results

* `HandleReduction.exists_monotone`: every walk along a word with letters of index at least `i`
  is equivalent to a walk along such a word in which the letters of index `i` have one sign.
* `HandleReduction.exists_definite`: every walk is equivalent to a walk along an empty or
  definite word.
-/

namespace HandleReduction

variable {M : Type*} [Monoid M] {N : ℕ}

/-- All letters of the word have index at least `i`. -/
def IsWord (i : ℕ) (w : List (Fin N × Bool)) : Prop := ∀ l ∈ w, i ≤ l.1.val

/-- The word contains no negative letter of index `i`. -/
def NoNeg (i : ℕ) (w : List (Fin N × Bool)) : Prop := ∀ l ∈ w, l.1.val = i → l.2 = true

/-- The word contains no positive letter of index `i`. -/
def NoPos (i : ℕ) (w : List (Fin N × Bool)) : Prop := ∀ l ∈ w, l.1.val = i → l.2 = false

section words

variable {i : ℕ} {l : Fin N × Bool} {w w' : List (Fin N × Bool)}

/-- The empty word has letters of index at least `i`. -/
@[simp] theorem isWord_nil : IsWord i ([] : List (Fin N × Bool)) := by simp [IsWord]

/-- A word has letters of index at least `i` when its first letter and the rest do. -/
@[simp] theorem isWord_cons : IsWord i (l :: w) ↔ i ≤ l.1.val ∧ IsWord i w := by simp [IsWord]

/-- A concatenation has letters of index at least `i` when both parts do. -/
@[simp] theorem isWord_append : IsWord i (w ++ w') ↔ IsWord i w ∧ IsWord i w' := by
  simp [IsWord, or_imp, forall_and]

/-- The empty word has no negative letter of index `i`. -/
@[simp] theorem noNeg_nil : NoNeg i ([] : List (Fin N × Bool)) := by simp [NoNeg]

/-- A word has no negative letter of index `i` when its first letter is not one and the rest
has none. -/
@[simp] theorem noNeg_cons : NoNeg i (l :: w) ↔ (l.1.val = i → l.2 = true) ∧ NoNeg i w := by
  simp [NoNeg]

/-- A concatenation has no negative letter of index `i` when neither part has one. -/
@[simp] theorem noNeg_append : NoNeg i (w ++ w') ↔ NoNeg i w ∧ NoNeg i w' := by
  simp [NoNeg, or_imp, forall_and]

/-- The empty word has no positive letter of index `i`. -/
@[simp] theorem noPos_nil : NoPos i ([] : List (Fin N × Bool)) := by simp [NoPos]

/-- A word has no positive letter of index `i` when its first letter is not one and the rest
has none. -/
@[simp] theorem noPos_cons : NoPos i (l :: w) ↔ (l.1.val = i → l.2 = false) ∧ NoPos i w := by
  simp [NoPos]

/-- A concatenation has no positive letter of index `i` when neither part has one. -/
@[simp] theorem noPos_append : NoPos i (w ++ w') ↔ NoPos i w ∧ NoPos i w' := by
  simp [NoPos, or_imp, forall_and]

/-- A word with letters of index at least `i + 1` has letters of index at least `i`. -/
theorem IsWord.of_succ (h : IsWord (i + 1) w) : IsWord i w :=
  fun l hl => Nat.le_of_succ_le (h l hl)

/-- A word with letters of index at least `i + 1` has no negative letter of index `i`. -/
theorem IsWord.noNeg (h : IsWord (i + 1) w) : NoNeg i w :=
  fun l hl hi => absurd (h l hl) (by omega)

/-- A word with letters of index at least `i + 1` has no positive letter of index `i`. -/
theorem IsWord.noPos (h : IsWord (i + 1) w) : NoPos i w :=
  fun l hl hi => absurd (h l hl) (by omega)

/-- The word read backwards with all signs changed has letters of the same indices. -/
theorem isWord_invRev : IsWord i ((w.map fun l => (l.1, !l.2)).reverse) ↔ IsWord i w := by
  constructor
  · intro h l hl
    exact h (l.1, !l.2) (List.mem_reverse.2 (List.mem_map.2 ⟨l, hl, rfl⟩))
  · intro h l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
    exact h l' hl'

/-- A word with letters of index at least `i` either has no letter of index `i`, or splits at
the first such letter. -/
theorem exists_first (i : ℕ) (w : List (Fin N × Bool)) (hw : IsWord i w) :
    IsWord (i + 1) w ∨ ∃ w₁ k e w₂, w = w₁ ++ (k, e) :: w₂ ∧ k.val = i ∧ IsWord (i + 1) w₁ := by
  induction w with
  | nil => exact Or.inl isWord_nil
  | cons x w ih =>
    rw [isWord_cons] at hw
    by_cases hx : x.1.val = i
    · exact Or.inr ⟨[], x.1, x.2, w, rfl, hx, isWord_nil⟩
    · rcases ih hw.2 with h | ⟨w₁, k, e, w₂, rfl, hk, h₁⟩
      · exact Or.inl (isWord_cons.2 ⟨by omega, h⟩)
      · exact Or.inr ⟨x :: w₁, k, e, w₂, rfl, hk, isWord_cons.2 ⟨by omega, h₁⟩⟩

/-- A word with letters of index at least `i` either has no letter of index `i`, or splits at
the last such letter. -/
theorem exists_last (i : ℕ) (w : List (Fin N × Bool)) (hw : IsWord i w) :
    IsWord (i + 1) w ∨ ∃ w₁ k e w₂, w = w₁ ++ (k, e) :: w₂ ∧ k.val = i ∧ IsWord (i + 1) w₂ := by
  induction w with
  | nil => exact Or.inl isWord_nil
  | cons x w ih =>
    rw [isWord_cons] at hw
    rcases ih hw.2 with h | ⟨w₁, k, e, w₂, rfl, hk, h₂⟩
    · by_cases hx : x.1.val = i
      · exact Or.inr ⟨[], x.1, x.2, w, rfl, hx, h⟩
      · exact Or.inl (isWord_cons.2 ⟨by omega, h⟩)
    · exact Or.inr ⟨x :: w₁, k, e, w₂, rfl, hk, h₂⟩

end words

section handle

variable {s : Fin N → M} {X : Set M} (A : Arena s X) {i : ℕ} {k : Fin N} (hk : k.val = i)
include A hk

/-- A closing negative letter of index `i` is pulled to the left through a word of higher
indices in which the index `i + 1` occurs only positively. -/
theorem pull_neg : ∀ (v : List (Fin N × Bool)) {c g : M}, Walk s X c (v ++ [(k, false)]) g →
    IsWord (i + 1) v → NoNeg (i + 1) v →
    ∃ v', Walk s X c ((k, false) :: v') g ∧ IsWord i v' ∧ NoNeg i v' := by
  intro v
  induction v with
  | nil => intro c g hw _ _; exact ⟨[], hw, isWord_nil, noNeg_nil⟩
  | cons x v ih =>
    intro c g hw hv hn
    obtain ⟨j, e⟩ := x
    rw [isWord_cons] at hv
    rw [noNeg_cons] at hn
    obtain ⟨c₁, h₁, h₂⟩ := walk_append_iff (w := [(j, e)]) (w' := v ++ [(k, false)]).1 hw
    obtain ⟨v', hv', hw', hn'⟩ := ih h₂ hv.2 hn.2
    have h₃ : Walk s X c ((j, e) :: (k, false) :: v') g := h₁.append hv'
    by_cases hfar : i + 2 ≤ j.val
    · refine ⟨(j, e) :: v', A.swap (Or.inr (by omega)) e false h₃, ?_, ?_⟩
      · exact isWord_cons.2 ⟨by have := hv.1; simp only at this ⊢; omega, hw'⟩
      · exact noNeg_cons.2 ⟨fun h => absurd h (by simp only; omega), hn'⟩
    · have hj : j.val = i + 1 := by have := hv.1; simp only at this; omega
      have he : e = true := hn.1 hj
      subst he
      refine ⟨(j, false) :: (k, true) :: (j, true) :: v',
        A.reverse_left (Or.inr (by omega)) h₃, ?_, ?_⟩
      · simp only [isWord_cons]
        exact ⟨by omega, by omega, by omega, hw'⟩
      · exact noNeg_cons.2 ⟨fun h => absurd h (by simp only; omega),
          noNeg_cons.2 ⟨fun _ => rfl, noNeg_cons.2 ⟨fun _ => rfl, hn'⟩⟩⟩

/-- An opening positive letter of index `i` is pushed to the right through a word of higher
indices in which the index `i + 1` occurs only negatively. -/
theorem push_pos : ∀ (v : List (Fin N × Bool)) {c g : M}, Walk s X c ((k, true) :: v) g →
    IsWord (i + 1) v → NoPos (i + 1) v →
    ∃ v', Walk s X c (v' ++ [(k, true)]) g ∧ IsWord i v' ∧ NoPos i v' := by
  intro v
  induction v with
  | nil => intro c g hw _ _; exact ⟨[], hw, isWord_nil, noPos_nil⟩
  | cons x v ih =>
    intro c g hw hv hn
    obtain ⟨j, e⟩ := x
    rw [isWord_cons] at hv
    rw [noPos_cons] at hn
    by_cases hfar : i + 2 ≤ j.val
    · have h₁ := A.swap (Or.inl (by omega)) true e hw
      obtain ⟨c₁, h₂, h₃⟩ := walk_append_iff (w := [(j, e)]) (w' := (k, true) :: v).1 h₁
      obtain ⟨v', hv', hw', hn'⟩ := ih h₃ hv.2 hn.2
      refine ⟨(j, e) :: v', h₂.append hv', ?_, ?_⟩
      · exact isWord_cons.2 ⟨by have := hv.1; simp only at this ⊢; omega, hw'⟩
      · exact noPos_cons.2 ⟨fun h => absurd h (by simp only; omega), hn'⟩
    · have hj : j.val = i + 1 := by have := hv.1; simp only at this; omega
      have he : e = false := hn.1 hj
      subst he
      have h₁ := A.reverse_left (Or.inl (by omega)) hw
      obtain ⟨c₁, h₂, h₃⟩ := walk_append_iff (w := [(j, false), (k, false), (j, true)])
        (w' := (k, true) :: v).1 h₁
      obtain ⟨v', hv', hw', hn'⟩ := ih h₃ hv.2 hn.2
      refine ⟨(j, false) :: (k, false) :: (j, true) :: v', h₂.append hv', ?_, ?_⟩
      · simp only [isWord_cons]
        exact ⟨by omega, by omega, by omega, hw'⟩
      · exact noPos_cons.2 ⟨fun _ => rfl, noPos_cons.2 ⟨fun _ => rfl,
          noPos_cons.2 ⟨fun h => absurd h (by simp only; omega), hn'⟩⟩⟩

/-- An opening negative letter of index `i` is pushed to the right through a word of higher
indices in which the index `i + 1` occurs only positively. -/
theorem push_neg : ∀ (v : List (Fin N × Bool)) {c g : M}, Walk s X c ((k, false) :: v) g →
    IsWord (i + 1) v → NoNeg (i + 1) v →
    ∃ v', Walk s X c (v' ++ [(k, false)]) g ∧ IsWord i v' ∧ NoNeg i v' := by
  intro v
  induction v with
  | nil => intro c g hw _ _; exact ⟨[], hw, isWord_nil, noNeg_nil⟩
  | cons x v ih =>
    intro c g hw hv hn
    obtain ⟨j, e⟩ := x
    rw [isWord_cons] at hv
    rw [noNeg_cons] at hn
    by_cases hfar : i + 2 ≤ j.val
    · have h₁ := A.swap (Or.inl (by omega)) false e hw
      obtain ⟨c₁, h₂, h₃⟩ := walk_append_iff (w := [(j, e)]) (w' := (k, false) :: v).1 h₁
      obtain ⟨v', hv', hw', hn'⟩ := ih h₃ hv.2 hn.2
      refine ⟨(j, e) :: v', h₂.append hv', ?_, ?_⟩
      · exact isWord_cons.2 ⟨by have := hv.1; simp only at this ⊢; omega, hw'⟩
      · exact noNeg_cons.2 ⟨fun h => absurd h (by simp only; omega), hn'⟩
    · have hj : j.val = i + 1 := by have := hv.1; simp only at this; omega
      have he : e = true := hn.1 hj
      subst he
      have h₁ := A.reverse_right (Or.inl (by omega)) hw
      obtain ⟨c₁, h₂, h₃⟩ := walk_append_iff (w := [(j, true), (k, true), (j, false)])
        (w' := (k, false) :: v).1 h₁
      obtain ⟨v', hv', hw', hn'⟩ := ih h₃ hv.2 hn.2
      refine ⟨(j, true) :: (k, true) :: (j, false) :: v', h₂.append hv', ?_, ?_⟩
      · simp only [isWord_cons]
        exact ⟨by omega, by omega, by omega, hw'⟩
      · exact noNeg_cons.2 ⟨fun _ => rfl, noNeg_cons.2 ⟨fun _ => rfl,
          noNeg_cons.2 ⟨fun h => absurd h (by simp only; omega), hn'⟩⟩⟩

/-- A closing positive letter of index `i` is pulled to the left through a word of higher
indices in which the index `i + 1` occurs only negatively. -/
theorem pull_pos : ∀ (v : List (Fin N × Bool)) {c g : M}, Walk s X c (v ++ [(k, true)]) g →
    IsWord (i + 1) v → NoPos (i + 1) v →
    ∃ v', Walk s X c ((k, true) :: v') g ∧ IsWord i v' ∧ NoPos i v' := by
  intro v
  induction v with
  | nil => intro c g hw _ _; exact ⟨[], hw, isWord_nil, noPos_nil⟩
  | cons x v ih =>
    intro c g hw hv hn
    obtain ⟨j, e⟩ := x
    rw [isWord_cons] at hv
    rw [noPos_cons] at hn
    obtain ⟨c₁, h₁, h₂⟩ := walk_append_iff (w := [(j, e)]) (w' := v ++ [(k, true)]).1 hw
    obtain ⟨v', hv', hw', hn'⟩ := ih h₂ hv.2 hn.2
    have h₃ : Walk s X c ((j, e) :: (k, true) :: v') g := h₁.append hv'
    by_cases hfar : i + 2 ≤ j.val
    · refine ⟨(j, e) :: v', A.swap (Or.inr (by omega)) e true h₃, ?_, ?_⟩
      · exact isWord_cons.2 ⟨by have := hv.1; simp only at this ⊢; omega, hw'⟩
      · exact noPos_cons.2 ⟨fun h => absurd h (by simp only; omega), hn'⟩
    · have hj : j.val = i + 1 := by have := hv.1; simp only at this; omega
      have he : e = false := hn.1 hj
      subst he
      refine ⟨(j, true) :: (k, false) :: (j, false) :: v',
        A.reverse_right (Or.inr (by omega)) h₃, ?_, ?_⟩
      · simp only [isWord_cons]
        exact ⟨by omega, by omega, by omega, hw'⟩
      · exact noPos_cons.2 ⟨fun h => absurd h (by simp only; omega),
          noPos_cons.2 ⟨fun _ => rfl, noPos_cons.2 ⟨fun _ => rfl, hn'⟩⟩⟩

/-- Reduction of a peak: a walk along `s k * v * (s k)⁻¹`, where `v` has letters of index above
`i = k` and is definite for the index `i + 1`, is equivalent to a walk along a word whose letters
of index `i` all have the same sign. -/
theorem reduce_peak {v : List (Fin N × Bool)} {c g : M}
    (hw : Walk s X c ((k, true) :: v ++ [(k, false)]) g) (hv : IsWord (i + 1) v)
    (hm : NoNeg (i + 1) v ∨ NoPos (i + 1) v) :
    ∃ ρ, Walk s X c ρ g ∧ IsWord i ρ ∧ (NoNeg i ρ ∨ NoPos i ρ) := by
  rcases hm with hm | hm
  · rw [List.cons_append, walk_pos_iff] at hw
    obtain ⟨hc, hw⟩ := hw
    obtain ⟨v', hv', hw', hn'⟩ := pull_neg A hk v hw hv hm
    exact ⟨v', A.cancel_pos_neg (walk_pos_iff.2 ⟨hc, hv'⟩), hw', Or.inl hn'⟩
  · obtain ⟨m, h₁, h₂⟩ := walk_append_iff.1 hw
    obtain ⟨v', hv', hw', hn'⟩ := push_pos A hk v h₁ hv hm
    have h₃ : Walk s X c (v' ++ [(k, true), (k, false)]) g := by
      have := hv'.append h₂
      simpa using this
    obtain ⟨m', h₄, h₅⟩ := walk_append_iff.1 h₃
    have h₆ := walk_nil_iff.1 (A.cancel_pos_neg h₅)
    exact ⟨v', by rw [← h₆.2]; exact h₄, hw', Or.inr hn'⟩

/-- Reduction of a valley: a walk along `(s k)⁻¹ * v * s k`, where `v` has letters of index
above `i = k` and is definite for the index `i + 1`, is equivalent to a walk along a word whose
letters of index `i` all have the same sign. -/
theorem reduce_valley {v : List (Fin N × Bool)} {c g : M}
    (hw : Walk s X c ((k, false) :: v ++ [(k, true)]) g) (hv : IsWord (i + 1) v)
    (hm : NoNeg (i + 1) v ∨ NoPos (i + 1) v) :
    ∃ ρ, Walk s X c ρ g ∧ IsWord i ρ ∧ (NoNeg i ρ ∨ NoPos i ρ) := by
  rcases hm with hm | hm
  · obtain ⟨m, h₁, h₂⟩ := walk_append_iff.1 hw
    obtain ⟨v', hv', hw', hn'⟩ := push_neg A hk v h₁ hv hm
    have h₃ : Walk s X c (v' ++ [(k, false), (k, true)]) g := by
      have := hv'.append h₂
      simpa using this
    obtain ⟨m', h₄, h₅⟩ := walk_append_iff.1 h₃
    have h₆ := walk_nil_iff.1 (Arena.cancel_neg_pos h₅)
    exact ⟨v', by rw [← h₆.2]; exact h₄, hw', Or.inl hn'⟩
  · rw [List.cons_append, walk_neg_iff] at hw
    obtain ⟨hc, c₁, hc₁, hw⟩ := hw
    obtain ⟨v', hv', hw', hn'⟩ := pull_pos A hk v hw hv hm
    exact ⟨v', Arena.cancel_neg_pos (walk_neg_iff.2 ⟨hc, c₁, hc₁, hv'⟩), hw', Or.inr hn'⟩

end handle

section order

variable {G : Type*} [Group G] (s : Fin N → M) (ι : M →* G)

/-- `Below s ι i c c'`: the vertex `c` lies below the vertex `c'` for the index `i`, that is,
the image of `c'` in the group is the image of `c` times the value of a word with letters of
index at least `i` in which the index `i` occurs, and only positively. -/
def Below (i : ℕ) (c c' : M) : Prop :=
  ∃ w : List (Fin N × Bool), IsWord i w ∧ NoNeg i w ∧ (∃ l ∈ w, l.1.val = i) ∧
    ι c' = ι c * val (fun j => ι (s j)) w

/-- Dehornoy's Property A for the images of the generators in a group: a word with letters of
index at least `i` in which the index `i` occurs, and only positively, has a non-trivial
value. -/
def Acyclic : Prop :=
  ∀ (i : ℕ) (w : List (Fin N × Bool)), IsWord i w → NoNeg i w → (∃ l ∈ w, l.1.val = i) →
    val (fun j => ι (s j)) w ≠ 1

variable {s ι}

/-- The relation `Below` is transitive. -/
theorem Below.trans {i : ℕ} {c c' c'' : M} (h : Below s ι i c c') (h' : Below s ι i c' c'') :
    Below s ι i c c'' := by
  obtain ⟨w, hw, hn, ⟨l, hl, hli⟩, e⟩ := h
  obtain ⟨w', hw', hn', -, e'⟩ := h'
  refine ⟨w ++ w', isWord_append.2 ⟨hw, hw'⟩, noNeg_append.2 ⟨hn, hn'⟩,
    ⟨l, List.mem_append_left _ hl, hli⟩, ?_⟩
  rw [e', e, val_append, mul_assoc]

/-- Under Property A, no vertex lies below itself. -/
theorem Acyclic.not_below (hA : Acyclic s ι) (i : ℕ) (c : M) : ¬ Below s ι i c c := by
  rintro ⟨w, hw, hn, hl, e⟩
  exact hA i w hw hn hl (by simpa using e)

/-- Under Property A, the relation `Below` is well founded on a finite arena. -/
theorem Acyclic.wf_below (hA : Acyclic s ι) {X : Set M} (hX : X.Finite) (i : ℕ) :
    WellFounded fun c c' : M => Below s ι i c c' ∧ c ∈ X ∧ c' ∈ X := by
  have : IsStrictOrder M (Below s ι i) :=
    { irrefl := hA.not_below i
      trans := fun _ _ _ h h' => h.trans h' }
  exact Set.wellFoundedOn_iff.1 hX.wellFoundedOn

/-- Under Property A, the converse of the relation `Below` is well founded on a finite arena. -/
theorem Acyclic.wf_above (hA : Acyclic s ι) {X : Set M} (hX : X.Finite) (i : ℕ) :
    WellFounded fun c c' : M => Below s ι i c' c ∧ c ∈ X ∧ c' ∈ X := by
  have : IsStrictOrder M (fun c c' : M => Below s ι i c' c) :=
    { irrefl := hA.not_below i
      trans := fun _ _ _ h h' => h'.trans h }
  exact Set.wellFoundedOn_iff.1 hX.wellFoundedOn

end order

/-- `CanReduce s X i`: every walk inside `X` along a word with letters of index at least `i` is
equivalent to a walk along such a word in which the letters of index `i` all have the same
sign. -/
def CanReduce (s : Fin N → M) (X : Set M) (i : ℕ) : Prop :=
  ∀ (a b : M) (w : List (Fin N × Bool)), Walk s X a w b → IsWord i w →
    ∃ w', Walk s X a w' b ∧ IsWord i w' ∧ (NoNeg i w' ∨ NoPos i w')

section main

variable {G : Type*} [Group G] {s : Fin N → M} {X : Set M} (ι : M →* G)
  (A : Arena s X) (hA : Acyclic s ι) (hX : X.Finite)
include A hA hX

/-- A peak-free walk (down steps, then up steps) followed by down steps is equivalent to a
peak-free walk. The proof is by well-founded induction on the end point of the peak-free part,
which bounds its top vertex: reducing the peak formed at the junction replaces the top by
vertices strictly below it. -/
theorem absorb_down {i : ℕ} (hP : CanReduce s X (i + 1)) :
    ∀ (b a g : M) (d u τ : List (Fin N × Bool)), Walk s X a (d ++ u) b → Walk s X b τ g →
      IsWord i d → IsWord i u → IsWord i τ → NoPos i d → NoNeg i u → NoPos i τ →
      ∃ d' u', Walk s X a (d' ++ u') g ∧ IsWord i d' ∧ IsWord i u' ∧ NoPos i d' ∧ NoNeg i u' := by
  intro b
  induction b using (hA.wf_below hX i).induction with
  | h b ih =>
  intro a g d u τ hw hτ hd hu hτw hdn hun hτn
  rcases exists_last i u hu with hu' | ⟨u₁, k, e, u₂, rfl, hk, hu₂⟩
  · refine ⟨d ++ u ++ τ, [], ?_, ?_, isWord_nil, ?_, noNeg_nil⟩
    · simpa using hw.append hτ
    · exact isWord_append.2 ⟨isWord_append.2 ⟨hd, hu⟩, hτw⟩
    · exact noPos_append.2 ⟨noPos_append.2 ⟨hdn, hu'.noPos⟩, hτn⟩
  · rcases exists_first i τ hτw with hτ' | ⟨τ₁, k', e', τ₂, rfl, hk', hτ₁⟩
    · refine ⟨d, u₁ ++ (k, e) :: u₂ ++ τ, ?_, hd, isWord_append.2 ⟨hu, hτw⟩, hdn,
        noNeg_append.2 ⟨hun, hτ'.noNeg⟩⟩
      simpa [List.append_assoc] using hw.append hτ
    · have hkk : k = k' := Fin.ext (hk.trans hk'.symm)
      subst hkk
      have he : e = true := (noNeg_cons.1 (noNeg_append.1 hun).2).1 hk
      have he' : e' = false := (noPos_cons.1 (noPos_append.1 hτn).2).1 hk
      subst he he'
      have hu₁w : IsWord i u₁ := (isWord_append.1 hu).1
      have hτ₂w : IsWord i τ₂ := (isWord_cons.1 (isWord_append.1 hτw).2).2
      have hu₁n : NoNeg i u₁ := (noNeg_append.1 hun).1
      have hτ₂n : NoPos i τ₂ := (noPos_cons.1 (noPos_append.1 hτn).2).2
      have hbX : b ∈ X := hw.mem_right
      rw [← List.append_assoc] at hw
      obtain ⟨c, h₁, h₂⟩ := walk_append_iff.1 hw
      obtain ⟨y, h₃, h₄⟩ := walk_append_iff.1 hτ
      rw [walk_neg_iff] at h₄
      obtain ⟨hy, c', hc', h₅⟩ := h₄
      have h₂' := walk_pos_iff.1 h₂
      obtain ⟨v, hv, hvw, hvm⟩ := hP _ _ _ (h₂'.2.append h₃) (isWord_append.2 ⟨hu₂, hτ₁⟩)
      have hpeak : Walk s X c ((k, true) :: v ++ [(k, false)]) c' :=
        walk_pos_iff.2 ⟨h₂'.1, hv.append (walk_neg_iff.2 ⟨hy, c', hc', Walk.nil h₅.mem_left⟩)⟩
      obtain ⟨ρ, hρ, hρw, hρm⟩ := reduce_peak A hk hpeak hvw hvm
      rcases hρm with hρn | hρp
      · have hlt : Below s ι i c' b := by
          refine ⟨(k, true) :: (τ₁.map fun l => (l.1, !l.2)).reverse, ?_, ?_,
            ⟨(k, true), List.mem_cons_self, hk⟩, ?_⟩
          · exact isWord_cons.2 ⟨hk.ge, (isWord_invRev.2 hτ₁).of_succ⟩
          · exact noNeg_cons.2 ⟨fun _ => rfl, (isWord_invRev.2 hτ₁).noNeg⟩
          · have e₁ := h₃.map_eq ι
            have e₂ : ι y = ι c' * ι (s k) := by rw [← hc', map_mul]
            rw [val_cons, val_invRev, cond_true, ← mul_assoc, ← e₂, e₁]
            simp
        exact ih c' ⟨hlt, h₅.mem_left, hbX⟩ a g d (u₁ ++ ρ) τ₂
          (by rw [← List.append_assoc]; exact h₁.append hρ) h₅ hd
          (isWord_append.2 ⟨hu₁w, hρw⟩) hτ₂w hdn (noNeg_append.2 ⟨hu₁n, hρn⟩) hτ₂n
      · have hlt : Below s ι i c b :=
          ⟨(k, true) :: u₂, isWord_cons.2 ⟨hk.ge, hu₂.of_succ⟩,
            noNeg_cons.2 ⟨fun _ => rfl, hu₂.noNeg⟩, ⟨(k, true), List.mem_cons_self, hk⟩,
            h₂.map_eq ι⟩
        exact ih c ⟨hlt, h₂.mem_left, hbX⟩ a g d u₁ (ρ ++ τ₂) h₁ (hρ.append h₅) hd hu₁w
          (isWord_append.2 ⟨hρw, hτ₂w⟩) hdn hu₁n (noPos_append.2 ⟨hρp, hτ₂n⟩)

/-- Every walk along a word with letters of index at least `i` is equivalent to a peak-free
walk: down steps, then up steps. -/
theorem exists_peakFree {i : ℕ} (hP : CanReduce s X (i + 1)) :
    ∀ (w : List (Fin N × Bool)) (a b : M), Walk s X a w b → IsWord i w →
      ∃ d u, Walk s X a (d ++ u) b ∧ IsWord i d ∧ IsWord i u ∧ NoPos i d ∧ NoNeg i u := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro a b hw _; exact ⟨[], [], hw, isWord_nil, isWord_nil, noPos_nil, noNeg_nil⟩
  | append_singleton w x ih =>
    intro a b hw hww
    obtain ⟨c, h₁, h₂⟩ := walk_append_iff.1 hw
    rw [isWord_append] at hww
    obtain ⟨d, u, h, hd, hu, hdn, hun⟩ := ih a c h₁ hww.1
    by_cases hx : x.1.val = i ∧ x.2 = false
    · exact absorb_down ι A hA hX hP c a b d u [x] h h₂ hd hu hww.2 hdn hun
        (noPos_cons.2 ⟨fun _ => hx.2, noPos_nil⟩)
    · refine ⟨d, u ++ [x], by rw [← List.append_assoc]; exact h.append h₂, hd,
        isWord_append.2 ⟨hu, hww.2⟩, hdn, noNeg_append.2 ⟨hun, noNeg_cons.2 ⟨fun hi => ?_,
        noNeg_nil⟩⟩⟩
      by_contra hne
      exact hx ⟨hi, by simpa using hne⟩

/-- A peak-free walk, made of down steps to a vertex `c` followed by up steps, is equivalent to
a walk whose letters of index `i` all have the same sign. The proof is by well-founded induction
on the valley vertex `c`: reducing the valley replaces it by a valley at a strictly higher
vertex. -/
theorem exists_monotone_of_peakFree {i : ℕ} (hP : CanReduce s X (i + 1)) :
    ∀ (c a b : M) (d u : List (Fin N × Bool)), Walk s X a d c → Walk s X c u b →
      IsWord i d → IsWord i u → NoPos i d → NoNeg i u →
      ∃ w', Walk s X a w' b ∧ IsWord i w' ∧ (NoNeg i w' ∨ NoPos i w') := by
  intro c
  induction c using (hA.wf_above hX i).induction with
  | h c ih =>
  intro a b d u hd hu hdw huw hdn hun
  rcases exists_last i d hdw with hd' | ⟨d₁, k, e, d₂, rfl, hk, hd₂⟩
  · exact ⟨d ++ u, hd.append hu, isWord_append.2 ⟨hdw, huw⟩,
      Or.inl (noNeg_append.2 ⟨hd'.noNeg, hun⟩)⟩
  · rcases exists_first i u huw with hu' | ⟨u₁, k', e', u₂, rfl, hk', hu₁⟩
    · exact ⟨_, hd.append hu, isWord_append.2 ⟨hdw, huw⟩,
        Or.inr (noPos_append.2 ⟨hdn, hu'.noPos⟩)⟩
    · have hkk : k = k' := Fin.ext (hk.trans hk'.symm)
      subst hkk
      have he : e = false := (noPos_cons.1 (noPos_append.1 hdn).2).1 hk
      have he' : e' = true := (noNeg_cons.1 (noNeg_append.1 hun).2).1 hk
      subst he he'
      have hcX : c ∈ X := hd.mem_right
      obtain ⟨p, h₁, h₂⟩ := walk_append_iff.1 hd
      rw [walk_neg_iff] at h₂
      obtain ⟨hp, z, hz, h₃⟩ := h₂
      obtain ⟨z', h₄, h₅⟩ := walk_append_iff.1 hu
      have h₅' := walk_pos_iff.1 h₅
      obtain ⟨v, hv, hvw, hvm⟩ := hP _ _ _ (h₃.append h₄) (isWord_append.2 ⟨hd₂, hu₁⟩)
      have hvalley : Walk s X p ((k, false) :: v ++ [(k, true)]) (z' * s k) :=
        walk_neg_iff.2 ⟨hp, z, hz,
          hv.append (walk_pos_iff.2 ⟨h₅'.1, Walk.nil h₅'.2.mem_left⟩)⟩
      obtain ⟨ρ, hρ, hρw, hρm⟩ := reduce_valley A hk hvalley hvw hvm
      have hd₁w : IsWord i d₁ := (isWord_append.1 hdw).1
      have hu₂w : IsWord i u₂ := (isWord_cons.1 (isWord_append.1 huw).2).2
      have hd₁n : NoPos i d₁ := (noPos_append.1 hdn).1
      have hu₂n : NoNeg i u₂ := (noNeg_cons.1 (noNeg_append.1 hun).2).2
      rcases hρm with hρn | hρp
      · have hlt : Below s ι i c p := by
          refine ⟨(d₂.map fun l => (l.1, !l.2)).reverse ++ [(k, true)], ?_, ?_,
            ⟨(k, true), by simp, hk⟩, ?_⟩
          · exact isWord_append.2 ⟨(isWord_invRev.2 hd₂).of_succ,
              isWord_cons.2 ⟨hk.ge, isWord_nil⟩⟩
          · exact noNeg_append.2 ⟨(isWord_invRev.2 hd₂).noNeg,
              noNeg_cons.2 ⟨fun _ => rfl, noNeg_nil⟩⟩
          · have e₁ := h₃.map_eq ι
            rw [val_append, val_invRev, ← hz, map_mul, e₁]
            simp [mul_assoc]
        exact ih p ⟨hlt, hp, hcX⟩ a b d₁ (ρ ++ u₂) h₁ (hρ.append h₅'.2) hd₁w
          (isWord_append.2 ⟨hρw, hu₂w⟩) hd₁n (noNeg_append.2 ⟨hρn, hu₂n⟩)
      · have hlt : Below s ι i c (z' * s k) := by
          refine ⟨u₁ ++ [(k, true)], ?_, ?_, ⟨(k, true), by simp, hk⟩, ?_⟩
          · exact isWord_append.2 ⟨hu₁.of_succ, isWord_cons.2 ⟨hk.ge, isWord_nil⟩⟩
          · exact noNeg_append.2 ⟨hu₁.noNeg, noNeg_cons.2 ⟨fun _ => rfl, noNeg_nil⟩⟩
          · have e₁ := h₄.map_eq ι
            rw [map_mul, e₁, val_append]
            simp [mul_assoc]
        exact ih (z' * s k) ⟨hlt, h₅'.2.mem_left, hcX⟩ a b (d₁ ++ ρ) u₂ (h₁.append hρ) h₅'.2
          (isWord_append.2 ⟨hd₁w, hρw⟩) hu₂w (noPos_append.2 ⟨hd₁n, hρp⟩) hu₂n

/-- The inductive step of handle reduction: if walks along words of index at least `i + 1` can
be made monotone, so can walks along words of index at least `i`. -/
theorem canReduce_step {i : ℕ} (hP : CanReduce s X (i + 1)) : CanReduce s X i := by
  intro a b w hw hww
  obtain ⟨d, u, h, hd, hu, hdn, hun⟩ := exists_peakFree ι A hA hX hP w a b hw hww
  obtain ⟨c, h₁, h₂⟩ := walk_append_iff.1 h
  exact exists_monotone_of_peakFree ι A hA hX hP c a b d u h₁ h₂ hd hu hdn hun

omit A hA hX in
/-- There is no non-empty word with letters of index at least the number of generators. -/
theorem canReduce_of_le {i : ℕ} (h : N ≤ i) : CanReduce s X i := by
  intro a b w hw hww
  have hnil : w = [] := by
    cases w with
    | nil => rfl
    | cons x w =>
      have h₁ := hww x List.mem_cons_self
      have h₂ := x.1.isLt
      omega
  subst hnil
  exact ⟨[], hw, isWord_nil, Or.inl noNeg_nil⟩

/-- **Handle reduction.** In a finite arena, under Property A, every walk along a word with
letters of index at least `i` is equivalent to a walk along such a word in which the letters of
index `i` all have the same sign. -/
theorem exists_monotone (i : ℕ) : CanReduce s X i := by
  have key : ∀ m i, N ≤ i + m → CanReduce s X i := by
    intro m
    induction m with
    | zero => intro i h; exact canReduce_of_le (by simpa using h)
    | succ m ih => intro i h; exact canReduce_step ι A hA hX (ih (i + 1) (by omega))
  exact key N i (by omega)

/-- **Property C in an arena.** In a finite arena, under Property A, every walk is equivalent to
a walk along a word that is empty or definite: for some index `i`, all its letters have index at
least `i`, the index `i` occurs, and it occurs only positively or only negatively. -/
theorem exists_definite (a b : M) (w : List (Fin N × Bool)) (hw : Walk s X a w b) :
    ∃ w', Walk s X a w' b ∧ (w' = [] ∨
      ∃ i, IsWord i w' ∧ (∃ l ∈ w', l.1.val = i) ∧ (NoNeg i w' ∨ NoPos i w')) := by
  have key : ∀ m i, N ≤ i + m → ∀ w, Walk s X a w b → IsWord i w →
      ∃ w', Walk s X a w' b ∧ (w' = [] ∨
        ∃ j, IsWord j w' ∧ (∃ l ∈ w', l.1.val = j) ∧ (NoNeg j w' ∨ NoPos j w')) := by
    intro m
    induction m with
    | zero =>
      intro i h w hw hww
      obtain ⟨w', hw', -, -⟩ := canReduce_of_le (s := s) (X := X) (i := i) (by simpa using h)
        a b w hw hww
      cases w' with
      | nil => exact ⟨[], hw', Or.inl rfl⟩
      | cons x w' => exact ⟨[], by
          have h₁ := hww
          cases w with
          | nil => exact hw
          | cons y w =>
            have h₂ := hww y List.mem_cons_self
            have h₃ := y.1.isLt
            omega, Or.inl rfl⟩
    | succ m ih =>
      intro i h w hw hww
      obtain ⟨w', hw', hww', hm⟩ := exists_monotone ι A hA hX i a b w hw hww
      by_cases hi : ∃ l ∈ w', l.1.val = i
      · exact ⟨w', hw', Or.inr ⟨i, hww', hi, hm⟩⟩
      · have hsucc : IsWord (i + 1) w' := by
          intro l hl
          have h₁ := hww' l hl
          have h₂ : l.1.val ≠ i := fun e => hi ⟨l, hl, e⟩
          omega
        exact ih (i + 1) (by omega) w' hw' hsucc
  exact key N 0 (by omega) w hw (fun l _ => Nat.zero_le _)

end main

/-- Two walks with the same end points have the same value in a group. -/
theorem Walk.val_eq {G : Type*} [Group G] (ι : M →* G) {s : Fin N → M} {X : Set M} {a b : M}
    {w w' : List (Fin N × Bool)} (h : Walk s X a w b) (h' : Walk s X a w' b) :
    val (fun i => ι (s i)) w = val (fun i => ι (s i)) w' :=
  mul_left_cancel ((h.map_eq ι).symm.trans (h'.map_eq ι))

end HandleReduction
