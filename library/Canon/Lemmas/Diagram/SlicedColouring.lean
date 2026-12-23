/-
Colourings of sliced tangle diagrams by integers, and the number of their crossings.
-/
import Canon.Diagram.Sliced
import Mathlib.Tactic
import Canon.Lemmas.Diagram.SlicedLookup

/-!
# Colourings of sliced tangle diagrams

A Fox colouring of a tangle diagram by integers gives an integer to each arc of the diagram, in
such a way that at each crossing the colours of the two arcs that pass under add up to twice the
colour of the arc that passes over, as a colouring of `Diagram.PD.FoxColouring` does for a link
diagram.  For a sliced tangle diagram the colours are read on the horizontal lines between its
rows.  The colourings with given colours on the top line and on the
bottom line do not change under the moves of sliced tangle diagrams; this file proves what is
needed for that, for moves made on some strands of a diagram, between other rows.  It also counts
the crossings of a word.

## Main definitions

* `Diagram.Sliced.IsPieceColouring`, `Diagram.Sliced.IsRowColouring`,
  `Diagram.Sliced.IsColouring`: the colourings of a piece, of a row and of a word with given
  colours at the top and at the bottom.
* `Diagram.Sliced.crossingNumber`: the number of crossings of a word.

## Main results

* `Diagram.Sliced.isColouring_replace`: two words with the same colourings may be exchanged
  inside a word, with vertical strands on their sides, without changing the colourings.
* `Diagram.Sliced.isColouring_strands`: a row of vertical strands may be removed.
* `Diagram.Sliced.isColouring_heights`, `isColouring_second`, `isColouring_third`,
  `isColouring_zigzag`, `isColouring_turn` and their companions: the two sides of each move have
  the same colourings.
-/

namespace Diagram

namespace Sliced

/-- The colours `t` of the top end points and `b` of the bottom end points of an elementary
piece, from left to right, form a Fox colouring of it: the strand of a vertical strand, of a
maximum or of a minimum has one colour, and at a crossing the strand that passes over has one
colour while the colours of the two halves of the other strand add up to twice that colour. -/
def IsPieceColouring : Elementary → List ℤ → List ℤ → Prop
  | .id, t, b => ∃ a, t = [a] ∧ b = [a]
  | .crossPos, t, b => ∃ x y, t = [x, y] ∧ b = [y, 2 * y - x]
  | .crossNeg, t, b => ∃ x y, t = [x, y] ∧ b = [2 * x - y, x]
  | .max, t, b => ∃ m, t = [] ∧ b = [m, m]
  | .min, t, b => ∃ m, t = [m, m] ∧ b = []

/-- The colours `t` of the top end points and `b` of the bottom end points of a row of
elementary pieces, from left to right, form a Fox colouring of each piece of the row. -/
def IsRowColouring : List Elementary → List ℤ → List ℤ → Prop
  | [], t, b => t = [] ∧ b = []
  | e :: s, t, b => ∃ t₁ t₂ b₁ b₂, t = t₁ ++ t₂ ∧ b = b₁ ++ b₂ ∧ IsPieceColouring e t₁ b₁ ∧
      IsRowColouring s t₂ b₂

/-- The word `w` has a Fox colouring by integers with the colours `t` on its top end points and
the colours `b` on its bottom end points, from left to right. -/
def IsColouring : List (List Elementary) → List ℤ → List ℤ → Prop
  | [], t, b => t = b
  | s :: w, t, b => ∃ m, IsRowColouring s t m ∧ IsColouring w m b

/-- The number of crossings of a word. -/
def crossingNumber (w : List (List Elementary)) : ℕ :=
  (w.map fun s => s.countP fun e => e.isCross).sum

/-- A colouring of a piece has one colour for each of its end points. -/
theorem IsPieceColouring.length {e : Elementary} {t b : List ℤ} (h : IsPieceColouring e t b) :
    t.length = e.ends true ∧ b.length = e.ends false := by
  cases e <;> simp only [IsPieceColouring] at h
  · obtain ⟨a, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨x, y, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨x, y, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨m, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨m, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- A colouring of a row has one colour for each of its end points. -/
theorem IsRowColouring.length {s : List Elementary} {t b : List ℤ} (h : IsRowColouring s t b) :
    t.length = simpleEnds s true ∧ b.length = simpleEnds s false := by
  induction s generalizing t b with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cons e s ih =>
    obtain ⟨t₁, t₂, b₁, b₂, rfl, rfl, h₁, h₂⟩ := h
    have h₁' := h₁.length
    have h₂' := ih h₂
    simp only [simpleEnds, List.map_cons, List.sum_cons, List.length_append] at h₂' ⊢
    omega

/-- A colouring of a tangle diagram with one colour for each top end point has one colour for
each bottom end point. -/
theorem IsColouring.length {w : List (List Elementary)} {t b : List ℤ} {n m : ℕ}
    (h : IsColouring w t b) (hw : IsSliced w n m) (ht : t.length = m) : b.length = n := by
  induction w generalizing t m with
  | nil =>
    have h' : t = b := h
    have hw' : n = m := hw
    rw [← h', ht, hw']
  | cons s w ih =>
    obtain ⟨c, h₁, h₂⟩ := h
    exact ih h₂ hw.2 h₁.length.2

/-- The colourings of two rows side by side: a colouring of each, with the colours put one
after the other. -/
theorem isRowColouring_append (s s' : List Elementary) (t b : List ℤ) :
    IsRowColouring (s ++ s') t b ↔ ∃ t₁ t₂ b₁ b₂, t = t₁ ++ t₂ ∧ b = b₁ ++ b₂ ∧
      IsRowColouring s t₁ b₁ ∧ IsRowColouring s' t₂ b₂ := by
  induction s generalizing t b with
  | nil =>
    constructor
    · intro h
      exact ⟨[], t, [], b, rfl, rfl, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨t₁, t₂, b₁, b₂, rfl, rfl, ⟨rfl, rfl⟩, h⟩
      exact h
  | cons e s ih =>
    simp only [List.cons_append, IsRowColouring, ih]
    constructor
    · rintro ⟨t₁, t₂, b₁, b₂, rfl, rfl, h₁, t₃, t₄, b₃, b₄, rfl, rfl, h₃, h₄⟩
      exact ⟨t₁ ++ t₃, t₄, b₁ ++ b₃, b₄, by simp, by simp, ⟨t₁, t₃, b₁, b₃, rfl, rfl, h₁, h₃⟩, h₄⟩
    · rintro ⟨t₁, t₂, b₁, b₂, rfl, rfl, ⟨t₃, t₄, b₃, b₄, rfl, rfl, h₃, h₄⟩, h₂⟩
      exact ⟨t₃, t₄ ++ t₂, b₃, b₄ ++ b₂, by simp, by simp, h₃, t₄, t₂, b₄, b₂, rfl, rfl, h₄, h₂⟩

/-- The colourings of `l` vertical strands: `l` colours, the same at the top and at the
bottom. -/
theorem isRowColouring_replicate_id (l : ℕ) (t b : List ℤ) :
    IsRowColouring (List.replicate l Elementary.id) t b ↔ t = b ∧ t.length = l := by
  induction l generalizing t b with
  | zero =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, h⟩
      exact ⟨List.length_eq_zero_iff.1 h, List.length_eq_zero_iff.1 h⟩
  | succ l ih =>
    simp only [List.replicate_succ, IsRowColouring, IsPieceColouring, ih]
    constructor
    · rintro ⟨t₁, t₂, b₁, b₂, rfl, rfl, ⟨a, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, h⟩
      cases t with
      | nil => simp at h
      | cons a t => exact ⟨[a], t, [a], t, rfl, rfl, ⟨a, rfl, rfl⟩, rfl, by simpa using h⟩

/-- The colourings of a row with `l` vertical strands on its left and `r` on its right: the
colourings of the row with `l` colours put before and `r` colours put after, the same at the top
and at the bottom. -/
theorem isRowColouring_pad (l r : ℕ) (s : List Elementary) (t b : List ℤ) :
    IsRowColouring (List.replicate l Elementary.id ++ s ++ List.replicate r Elementary.id) t b ↔
      ∃ x y t' b', t = x ++ t' ++ y ∧ b = x ++ b' ++ y ∧ x.length = l ∧ y.length = r ∧
        IsRowColouring s t' b' := by
  simp only [isRowColouring_append, isRowColouring_replicate_id]
  constructor
  · rintro ⟨t₁, t₂, b₁, b₂, rfl, rfl, ⟨t₃, t₄, b₃, b₄, rfl, rfl, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩
    exact ⟨t₃, t₂, t₄, b₄, rfl, rfl, rfl, rfl, h⟩
  · rintro ⟨x, y, t', b', rfl, rfl, rfl, rfl, h⟩
    exact ⟨x ++ t', y, x ++ b', y, rfl, rfl, ⟨x, t', x, b', rfl, rfl, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩

/-- The colourings of a word placed on top of another one: a colouring of each, with the same
colours where they meet. -/
theorem isColouring_append (w w' : List (List Elementary)) (t b : List ℤ) :
    IsColouring (w ++ w') t b ↔ ∃ m, IsColouring w t m ∧ IsColouring w' m b := by
  induction w generalizing t with
  | nil =>
    constructor
    · intro h
      exact ⟨t, rfl, h⟩
    · rintro ⟨m, rfl, h⟩
      exact h
  | cons s w ih =>
    simp only [List.cons_append, IsColouring, ih]
    constructor
    · rintro ⟨m, h₁, m', h₂, h₃⟩
      exact ⟨m', ⟨m, h₁, h₂⟩, h₃⟩
    · rintro ⟨m', ⟨m, h₁, h₂⟩, h₃⟩
      exact ⟨m, h₁, m', h₂, h₃⟩

/-- The colourings of a word with one row are the colourings of the row. -/
theorem isColouring_singleton (s : List Elementary) (t b : List ℤ) :
    IsColouring [s] t b ↔ IsRowColouring s t b := by
  constructor
  · rintro ⟨m, h, rfl⟩
    exact h
  · intro h
    exact ⟨b, h, rfl⟩

/-- The colourings of a word with `l` vertical strands on its left and `r` on its right: the
colourings of the word with `l` colours put before and `r` colours put after, the same at the top
and at the bottom. -/
theorem isColouring_map_pad {L : List (List Elementary)} (hL : L ≠ []) (l r : ℕ) (t b : List ℤ) :
    IsColouring
        (L.map fun s => List.replicate l Elementary.id ++ s ++ List.replicate r Elementary.id)
        t b ↔
      ∃ x y t' b', t = x ++ t' ++ y ∧ b = x ++ b' ++ y ∧ x.length = l ∧ y.length = r ∧
        IsColouring L t' b' := by
  induction L generalizing t with
  | nil => exact absurd rfl hL
  | cons s L ih =>
    by_cases hL' : L = []
    · subst hL'
      simp only [List.map_cons, List.map_nil, isColouring_singleton, isRowColouring_pad]
    · simp only [List.map_cons, IsColouring, ih hL']
      constructor
      · rintro ⟨m, h₁, x, y, m', b', rfl, rfl, hx, hy, h₂⟩
        obtain ⟨x', y', t', m'', rfl, hm, hx', hy', h⟩ := (isRowColouring_pad l r s _ _).1 h₁
        obtain ⟨h₃, rfl⟩ := List.append_inj' hm (hy.trans hy'.symm)
        obtain ⟨rfl, rfl⟩ := List.append_inj h₃ (hx.trans hx'.symm)
        exact ⟨x, y, t', b', rfl, rfl, hx, hy, m', h, h₂⟩
      · rintro ⟨x, y, t', b', rfl, rfl, hx, hy, m, h₁, h₂⟩
        exact ⟨x ++ m ++ y, (isRowColouring_pad l r s _ _).2 ⟨x, y, t', m, rfl, rfl, hx, hy, h₁⟩,
          x, y, m, b', rfl, rfl, hx, hy, h₂⟩

/-- Two words with the same colourings, neither of them empty, may be exchanged inside a word,
with the same vertical strands on their sides, without changing its colourings. -/
theorem isColouring_replace {L R : List (List Elementary)} (hL : L ≠ []) (hR : R ≠ [])
    (h : ∀ t b, IsColouring L t b ↔ IsColouring R t b) (u v : List (List Elementary)) (l r : ℕ)
    (t b : List ℤ) :
    IsColouring
        (u ++ (L.map fun s =>
          List.replicate l Elementary.id ++ s ++ List.replicate r Elementary.id) ++ v) t b ↔
      IsColouring
        (u ++ (R.map fun s =>
          List.replicate l Elementary.id ++ s ++ List.replicate r Elementary.id) ++ v) t b := by
  simp only [isColouring_append, isColouring_map_pad hL, isColouring_map_pad hR, h]

/-- The rows above a given row of a sliced tangle diagram form a sliced tangle diagram, which
has at its bottom the end points of the top of that row. -/
theorem isSliced_of_append_cons {u v : List (List Elementary)} {s : List Elementary} {b t : ℕ}
    (h : IsSliced (u ++ s :: v) b t) : IsSliced u (simpleEnds s true) t := by
  induction u generalizing t with
  | nil => exact h.1
  | cons s' u ih => exact ⟨h.1, ih h.2⟩

/-- A row of vertical strands may be removed from a sliced tangle diagram without changing its
colourings. -/
theorem isColouring_strands {u v : List (List Elementary)} {l r b' t' : ℕ}
    (hw : IsSliced
      (u ++ [List.replicate l Elementary.id ++ [] ++ List.replicate r Elementary.id] ++ v) b' t')
    {t : List ℤ} (ht : t.length = t') (b : List ℤ) :
    IsColouring
        (u ++ [List.replicate l Elementary.id ++ [] ++ List.replicate r Elementary.id] ++ v) t b ↔
      IsColouring (u ++ v) t b := by
  have hrow : List.replicate l Elementary.id ++ [] ++ List.replicate r Elementary.id =
      List.replicate (l + r) Elementary.id := by
    rw [List.append_nil, List.replicate_add]
  rw [hrow] at hw ⊢
  have hu : IsSliced u (l + r) t' := by
    have h := isSliced_of_append_cons (by simpa using hw :
      IsSliced (u ++ List.replicate (l + r) Elementary.id :: v) b' t')
    simpa [simpleEnds, Elementary.ends] using h
  simp only [isColouring_append, isColouring_singleton, isRowColouring_replicate_id]
  constructor
  · rintro ⟨m, ⟨m', h₁, rfl, -⟩, h₂⟩
    exact ⟨m', h₁, h₂⟩
  · rintro ⟨m, h₁, h₂⟩
    exact ⟨m, ⟨m, h₁, rfl, h₁.length hu ht⟩, h₂⟩

/-- Two rows side by side drawn at different heights, the left one above, have the same
colourings as when they are drawn at the same height. -/
theorem isColouring_heights (s₁ s₂ : List Elementary) (t b : List ℤ) :
    IsColouring [s₁ ++ s₂] t b ↔
      IsColouring [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
        List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂] t b := by
  simp only [IsColouring, isRowColouring_append, isRowColouring_replicate_id]
  constructor
  · rintro ⟨m, ⟨t₁, t₂, b₁, b₂, rfl, rfl, h₁, h₂⟩, rfl⟩
    exact ⟨b₁ ++ t₂, ⟨t₁, t₂, b₁, t₂, rfl, rfl, h₁, rfl, h₂.length.1⟩,
      b₁ ++ b₂, ⟨b₁, t₂, b₁, b₂, rfl, rfl, ⟨rfl, h₁.length.2⟩, h₂⟩, rfl⟩
  · rintro ⟨m, ⟨t₁, t₂, b₁, b₂, rfl, rfl, h₁, rfl, h₃⟩, m', ⟨t₃, t₄, b₃, b₄, h₅, rfl, ⟨rfl, h₆⟩,
      h₇⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj h₅ (h₁.length.2.trans h₆.symm)
    exact ⟨b₁ ++ b₄, ⟨t₁, t₂, b₁, b₄, rfl, rfl, h₁, h₇⟩, rfl⟩

/-- Two rows side by side drawn at different heights, the right one above, have the same
colourings as when they are drawn at the same height. -/
theorem isColouring_heights' (s₁ s₂ : List Elementary) (t b : List ℤ) :
    IsColouring [s₁ ++ s₂] t b ↔
      IsColouring [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
        s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id] t b := by
  simp only [IsColouring, isRowColouring_append, isRowColouring_replicate_id]
  constructor
  · rintro ⟨m, ⟨t₁, t₂, b₁, b₂, rfl, rfl, h₁, h₂⟩, rfl⟩
    exact ⟨t₁ ++ b₂, ⟨t₁, t₂, t₁, b₂, rfl, rfl, ⟨rfl, h₁.length.1⟩, h₂⟩,
      b₁ ++ b₂, ⟨t₁, b₂, b₁, b₂, rfl, rfl, h₁, rfl, h₂.length.2⟩, rfl⟩
  · rintro ⟨m, ⟨t₁, t₂, b₁, b₂, rfl, rfl, ⟨rfl, h₁⟩, h₂⟩, m', ⟨t₃, t₄, b₃, b₄, h₅, rfl, h₆,
      rfl, h₇⟩, rfl⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj h₅ (h₁.trans h₆.length.1.symm)
    exact ⟨_, ⟨_, t₂, b₃, _, rfl, rfl, h₆, h₂⟩, rfl⟩

/-- Two opposite crossings of the same two strands, `crossPos` above, have the colourings of two
vertical strands. -/
theorem isColouring_second (t b : List ℤ) :
    IsColouring [[.crossPos], [.crossNeg]] t b ↔ IsColouring [[.id, .id]] t b := by
  have h₁ : IsColouring [[.crossPos], [.crossNeg]] t b ↔ ∃ x y, t = [x, y] ∧ b = [x, y] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  have h₂ : IsColouring [[.id, .id]] t b ↔ ∃ y x, t = [x, y] ∧ b = [x, y] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  rw [h₁, h₂]
  exact exists_comm

/-- Two opposite crossings of the same two strands, `crossNeg` above, have the colourings of two
vertical strands. -/
theorem isColouring_second' (t b : List ℤ) :
    IsColouring [[.crossNeg], [.crossPos]] t b ↔ IsColouring [[.id, .id]] t b := by
  have h₁ : IsColouring [[.crossNeg], [.crossPos]] t b ↔ ∃ x y, t = [x, y] ∧ b = [x, y] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  have h₂ : IsColouring [[.id, .id]] t b ↔ ∃ y x, t = [x, y] ∧ b = [x, y] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  rw [h₁, h₂]
  exact exists_comm

/-- The two sides of the braid relation have the same colourings. -/
theorem isColouring_third (t b : List ℤ) :
    IsColouring [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] t b ↔
      IsColouring [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] t b := by
  have h₁ : IsColouring [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]] t b ↔
      ∃ z x y, t = [x, y, z] ∧ b = [z, 2 * z - y, 2 * z - (2 * y - x)] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  have h₂ : IsColouring [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] t b ↔
      ∃ y z x, t = [x, y, z] ∧ b = [z, 2 * z - y, 2 * (2 * z - y) - (2 * z - x)] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  rw [h₁, h₂]
  constructor
  · rintro ⟨z, x, y, rfl, rfl⟩
    exact ⟨y, z, x, rfl, by ring_nf⟩
  · rintro ⟨y, z, x, rfl, rfl⟩
    exact ⟨z, x, y, rfl, by ring_nf⟩

/-- A maximum followed by a minimum on its right has the colourings of a vertical strand. -/
theorem isColouring_zigzag (t b : List ℤ) :
    IsColouring [[.max, .id], [.id, .min]] t b ↔ IsColouring [[.id]] t b := by
  simp [IsColouring, IsRowColouring, IsPieceColouring]

/-- A maximum followed by a minimum on its left has the colourings of a vertical strand. -/
theorem isColouring_zigzag' (t b : List ℤ) :
    IsColouring [[.id, .max], [.min, .id]] t b ↔ IsColouring [[.id]] t b := by
  simp [IsColouring, IsRowColouring, IsPieceColouring]

/-- A crossing `crossPos` under the left end of a maximum has the colourings of a crossing
`crossNeg` under its right end. -/
theorem isColouring_turn (t b : List ℤ) :
    IsColouring [[.id, .max], [.crossPos, .id]] t b ↔
      IsColouring [[.max, .id], [.id, .crossNeg]] t b := by
  simp [IsColouring, IsRowColouring, IsPieceColouring]

/-- A crossing `crossNeg` under the left end of a maximum has the colourings of a crossing
`crossPos` under its right end. -/
theorem isColouring_turn' (t b : List ℤ) :
    IsColouring [[.id, .max], [.crossNeg, .id]] t b ↔
      IsColouring [[.max, .id], [.id, .crossPos]] t b := by
  have h₁ : IsColouring [[.id, .max], [.crossNeg, .id]] t b ↔
      ∃ a m, t = [a] ∧ b = [2 * a - m, a, m] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  have h₂ : IsColouring [[.max, .id], [.id, .crossPos]] t b ↔
      ∃ a p, t = [a] ∧ b = [p, a, 2 * a - p] := by
    simp [IsColouring, IsRowColouring, IsPieceColouring]
  rw [h₁, h₂]
  constructor
  · rintro ⟨a, m, rfl, rfl⟩
    exact ⟨a, 2 * a - m, rfl, by simp⟩
  · rintro ⟨a, p, rfl, rfl⟩
    exact ⟨a, 2 * a - p, rfl, by simp⟩

/-! ### The number of crossings -/

/-- The number of crossings of a word placed on top of another one is the sum of their numbers
of crossings. -/
theorem crossingNumber_append (w w' : List (List Elementary)) :
    crossingNumber (w ++ w') = crossingNumber w + crossingNumber w' := by
  simp [crossingNumber]

/-- Vertical strands on the sides of the rows of a word do not change its number of crossings. -/
theorem crossingNumber_map_pad (L : List (List Elementary)) (l r : ℕ) :
    crossingNumber
        (L.map fun s => List.replicate l Elementary.id ++ s ++ List.replicate r Elementary.id) =
      crossingNumber L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [crossingNumber, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [List.countP_replicate, Elementary.isCross]

/-- Two rows side by side drawn at different heights, the left one above, have the same number
of crossings as when they are drawn at the same height. -/
theorem crossingNumber_heights (s₁ s₂ : List Elementary) :
    crossingNumber [s₁ ++ s₂] =
      crossingNumber [s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id,
        List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂] := by
  simp [crossingNumber, List.countP_replicate, Elementary.isCross]

/-- Two rows side by side drawn at different heights, the right one above, have the same number
of crossings as when they are drawn at the same height. -/
theorem crossingNumber_heights' (s₁ s₂ : List Elementary) :
    crossingNumber [s₁ ++ s₂] =
      crossingNumber [List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂,
        s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id] := by
  simp [crossingNumber, List.countP_replicate, Elementary.isCross, add_comm]

end Sliced

end Diagram
