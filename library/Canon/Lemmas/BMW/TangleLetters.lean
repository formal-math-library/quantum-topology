import Canon.Lemmas.BMW.TangleClosure

/-!
# Pushing a sliced word through cups

A sliced word with `b` points below and `t` above, under cups that widen `t` to a common width
`N`, is a word in crossings and cups over caps on `N` points above cups that widen `b` to `N`.

## Main definitions

* `KauffmanTangleAlgebra.cups m k`, `KauffmanTangleAlgebra.caps m k`: `k` cups, respectively
  caps, beside `m` strands.
* `KauffmanTangleAlgebra.IsLetterWord N X`: the word is made of crossings and cups over caps of
  neighbouring strands of `N`.

## Main results

* `KauffmanTangleAlgebra.exists_letterWord`: the statement above.
-/

open Diagram Diagram.Sliced

namespace KauffmanTangleAlgebra

/-- The numbers of ends of a row with one piece. -/
theorem simpleEnds_pad_single (l r : ℕ) (a : Elementary) (c : Bool) :
    simpleEnds (pad l r [a]) c = l + a.ends c + r := by
  rw [ends_pad]; simp [simpleEnds]

/-- A row with one piece is sliced. -/
theorem isSliced_single {l r b t : ℕ} {a : Elementary} (hb : l + a.ends false + r = b)
    (ht : l + a.ends true + r = t) : IsSliced [pad l r [a]] b t :=
  isSliced_row ((simpleEnds_pad_single l r a false).trans hb)
    ((simpleEnds_pad_single l r a true).trans ht)

/-- `k` cups to the right of `m` strands. -/
def cups : ℕ → ℕ → List (List Elementary)
  | _, 0 => []
  | m, k + 1 => cups (m + 2) k ++ [cupRow m]

/-- `k` caps to the right of `m` strands. -/
def caps : ℕ → ℕ → List (List Elementary)
  | _, 0 => []
  | m, k + 1 => capRow m :: caps (m + 2) k

/-- The cups on the last strands fit between their two widths. -/
theorem isSliced_cups : ∀ m k : ℕ, IsSliced (cups m k) m (m + 2 * k)
  | m, 0 => by simp [cups, IsSliced]
  | m, k + 1 => by
    have h := isSliced_cups (m + 2) k
    rw [show m + 2 + 2 * k = m + 2 * (k + 1) by omega] at h
    exact isSliced_stack h (isSliced_cupRow m)

/-- The caps on the last strands fit between their two widths. -/
theorem isSliced_caps : ∀ m k : ℕ, IsSliced (caps m k) (m + 2 * k) m
  | m, 0 => by simp [caps, IsSliced]
  | m, k + 1 => by
    have h := isSliced_caps (m + 2) k
    rw [show m + 2 + 2 * k = m + 2 * (k + 1) by omega] at h
    exact isSliced_stack (isSliced_capRow m) h

/-- A piece beside a cup at the right passes it. -/
theorem regularEq_cup_slide {l r b t : ℕ} {a : Elementary} (hb : l + a.ends false + r = b)
    (ht : l + a.ends true + r = t) :
    RegularEq b (t + 2) [cupRow t, pad l r [a]] [pad l (r + 2) [a], cupRow b] := by
  have h := (regularEq_exchange l r 0 a .min).symm
  subst hb ht
  simpa [cupRow, Elementary.ends] using h

/-- A piece beside a cap at the right passes it. -/
theorem regularEq_cap_slide {l r b t : ℕ} {a : Elementary} (hb : l + a.ends false + r = b)
    (ht : l + a.ends true + r = t) :
    RegularEq (b + 2) t [capRow t, pad l (r + 2) [a]] [pad l r [a], capRow b] := by
  have h := (regularEq_exchange l r 0 a .max).symm
  subst hb ht
  simpa [capRow, Elementary.ends] using h

/-- A piece beside cups at the right passes them. -/
theorem regularEq_cups_slide {l r b t : ℕ} {a : Elementary} (hb : l + a.ends false + r = b)
    (ht : l + a.ends true + r = t) (k : ℕ) :
    RegularEq b (t + 2 * k) (cups t k ++ [pad l r [a]]) ([pad l (r + 2 * k) [a]] ++ cups b k) := by
  induction k generalizing r b t with
  | zero => exact .refl (isSliced_single hb ht)
  | succ k ih =>
    have h₁ := (regularEq_cup_slide hb ht).prepend (isSliced_cups (t + 2) k)
    have h₂ := (ih (r := r + 2) (b := b + 2) (t := t + 2) (by omega) (by omega)).append
      (isSliced_cupRow b)
    rw [show t + 2 + 2 * k = t + 2 * (k + 1) by omega] at h₁ h₂
    rw [show r + 2 + 2 * k = r + 2 * (k + 1) by omega] at h₂
    have h := h₁.trans (by simpa using h₂)
    simpa [cups] using h

/-- Words made of crossings and cups over caps of neighbouring strands of `N`. -/
inductive IsLetterWord (N : ℕ) : List (List Elementary) → Prop
  | nil : IsLetterWord N []
  | pos {X} (l r : ℕ) (h : l + 2 + r = N) :
      IsLetterWord N X → IsLetterWord N (pad l r [.crossPos] :: X)
  | neg {X} (l r : ℕ) (h : l + 2 + r = N) :
      IsLetterWord N X → IsLetterWord N (pad l r [.crossNeg] :: X)
  | cupCap {X} (l r : ℕ) (h : l + 2 + r = N) :
      IsLetterWord N X → IsLetterWord N (pad l r [.min] :: pad l r [.max] :: X)

/-- Letter words are closed under stacking. -/
theorem IsLetterWord.append {N : ℕ} {X Y : List (List Elementary)} (hX : IsLetterWord N X)
    (hY : IsLetterWord N Y) : IsLetterWord N (X ++ Y) := by
  induction hX with
  | nil => exact hY
  | pos l r h _ ih => exact ih.pos l r h
  | neg l r h _ ih => exact ih.neg l r h
  | cupCap l r h _ ih => exact ih.cupCap l r h

/-- A cup over a cap fits at constant width. -/
theorem isSliced_cupCap {N l r : ℕ} (h : l + 2 + r = N) :
    IsSliced [pad l r [.min], pad l r [.max]] N N :=
  isSliced_two (by simpa [simpleEnds_pad_single, Elementary.ends] using h)
    (by simp [simpleEnds_pad_single, Elementary.ends])
    (by simpa [simpleEnds_pad_single, Elementary.ends] using h)

/-- A letter word is sliced at constant width. -/
theorem IsLetterWord.isSliced {N : ℕ} {X : List (List Elementary)} (hX : IsLetterWord N X) :
    IsSliced X N N := by
  induction hX with
  | nil => rfl
  | pos l r h _ ih => exact isSliced_stack (isSliced_single h h) ih
  | neg l r h _ ih => exact isSliced_stack (isSliced_single h h) ih
  | cupCap l r h _ ih => exact isSliced_stack (isSliced_cupCap h) ih

/-- A letter word below cups is a letter word above them. -/
theorem IsLetterWord.exists_cups {m : ℕ} {Y : List (List Elementary)} (hY : IsLetterWord m Y)
    (k : ℕ) : ∃ X, IsLetterWord (m + 2 * k) X ∧
      RegularEq m (m + 2 * k) (cups m k ++ Y) (X ++ cups m k) := by
  induction hY with
  | nil => exact ⟨[], .nil, by simpa using .refl (isSliced_cups m k)⟩
  | @pos X' l r h hX' ih =>
    obtain ⟨X, hX, hr⟩ := ih
    refine ⟨_, hX.pos l (r + 2 * k) (by omega), ?_⟩
    have h₁ := (regularEq_cups_slide (a := .crossPos) h h k).append hX'.isSliced
    have h₂ := hr.prepend (a := [pad l (r + 2 * k) [Elementary.crossPos]]) (t := m + 2 * k)
      (isSliced_single (by simp [Elementary.ends]; omega) (by simp [Elementary.ends]; omega))
    simpa using h₁.trans (by simpa using h₂)
  | @neg X' l r h hX' ih =>
    obtain ⟨X, hX, hr⟩ := ih
    refine ⟨_, hX.neg l (r + 2 * k) (by omega), ?_⟩
    have h₁ := (regularEq_cups_slide (a := .crossNeg) h h k).append hX'.isSliced
    have h₂ := hr.prepend (a := [pad l (r + 2 * k) [Elementary.crossNeg]]) (t := m + 2 * k)
      (isSliced_single (by simp [Elementary.ends]; omega) (by simp [Elementary.ends]; omega))
    simpa using h₁.trans (by simpa using h₂)
  | @cupCap X' l r h hX' ih =>
    obtain ⟨X, hX, hr⟩ := ih
    refine ⟨_, hX.cupCap l (r + 2 * k) (by omega), ?_⟩
    have hmin : IsSliced [pad l (r + 2 * k) [Elementary.min]] (l + r + 2 * k) (m + 2 * k) :=
      isSliced_single (by simp [Elementary.ends]; omega) (by simp [Elementary.ends]; omega)
    have hmax : IsSliced [pad l (r + 2 * k) [Elementary.max]] (m + 2 * k) (l + r + 2 * k) :=
      isSliced_single (by simp [Elementary.ends]; omega) (by simp [Elementary.ends]; omega)
    have h₁ := (regularEq_cups_slide (l := l) (r := r) (b := l + r) (t := m) (a := .min)
      (by simp [Elementary.ends]) (by simpa [Elementary.ends] using h) k).append
      (isSliced_stack (isSliced_single (l := l) (r := r) (a := .max)
        (by simpa [Elementary.ends] using h) (by simp [Elementary.ends])) hX'.isSliced)
    have h₂ := ((regularEq_cups_slide (l := l) (r := r) (b := m) (t := l + r) (a := .max)
      (by simpa [Elementary.ends] using h) (by simp [Elementary.ends]) k).append
      hX'.isSliced).prepend hmin
    have h₃ := (hr.prepend hmax).prepend hmin
    simpa using (h₁.trans (by simpa using h₂)).trans (by simpa using h₃)

/-- A maximum right of a cup is a chain of cups over caps. -/
theorem exists_cup_max : ∀ r l : ℕ, ∃ Y, IsLetterWord (l + r + 2) Y ∧
    RegularEq (l + r + 2) (l + r + 2) [cupRow (l + r), pad l r [.max]] Y
  | 0, l => ⟨_, IsLetterWord.nil.cupCap l 0 rfl, .refl (isSliced_cupCap rfl)⟩
  | r + 1, l => by
    obtain ⟨Y, hY, hr⟩ := exists_cup_max r (l + 1)
    rw [show l + 1 + r = l + (r + 1) by omega] at hY hr
    refine ⟨Y ++ [pad l (r + 1) [.min], pad l (r + 1) [.max]],
      hY.append (IsLetterWord.nil.cupCap l (r + 1) (by omega)), ?_⟩
    have hz : RegularEq (l + 1 + r) (l + 1 + r)
        ([[Elementary.id, .max], [.min, .id]].map (pad l r)) ([[Elementary.id]].map (pad l r)) :=
      regularEq_of_local (Or.inl (by decide)) l r
        (isSliced_two (by simp [simpleEnds, pad, Elementary.ends]; omega)
          (by simp [simpleEnds, pad, Elementary.ends]; omega)
          (by simp [simpleEnds, pad, Elementary.ends]; omega))
        (isSliced_row (by simp [simpleEnds, pad, Elementary.ends]; omega)
          (by simp [simpleEnds, pad, Elementary.ends]; omega))
    have he : pad l r [Elementary.id] = List.replicate (l + 1 + r) Elementary.id := by
      simp [pad, List.replicate_add]
    have e₁ : pad l r [Elementary.id, .max] = pad (l + 1) r [.max] := by
      simp [pad, List.replicate_add]
    have e₂ : pad l r [Elementary.min, .id] = pad l (r + 1) [.min] := by
      simp [pad, List.replicate_succ]
    simp only [List.map, e₁, e₂, he] at hz
    have hz' := hz.trans (regularEq_strands (l + 1 + r))
    rw [show l + 1 + r = l + (r + 1) by omega] at hz'
    have hmax : IsSliced [pad l (r + 1) [Elementary.max]] (l + (r + 1) + 2) (l + (r + 1)) :=
      isSliced_single (by simp [Elementary.ends]; omega) (by simp [Elementary.ends])
    have h := (hz'.append hmax).prepend (isSliced_cupRow (l + (r + 1)))
    have h' := hr.append (isSliced_cupCap (l := l) (r := r + 1) (N := l + (r + 1) + 2) (by omega))
    simpa using h.symm.trans (by simpa using h')

/-- A minimum is a chain of cups over caps above the cup at the right. -/
theorem exists_min : ∀ r l : ℕ, ∃ Y, IsLetterWord (l + r + 2) Y ∧
    RegularEq (l + r) (l + r + 2) [pad l r [.min]] (Y ++ [cupRow (l + r)])
  | 0, l => ⟨[], .nil, .refl (isSliced_cupRow l)⟩
  | r + 1, l => by
    obtain ⟨Y, hY, hr⟩ := exists_min r (l + 1)
    rw [show l + 1 + r = l + (r + 1) by omega] at hY hr
    refine ⟨[pad l (r + 1) [.min], pad l (r + 1) [.max]] ++ Y,
      (IsLetterWord.nil.cupCap l (r + 1) (by omega)).append hY, ?_⟩
    have hz : RegularEq (l + 1 + r) (l + 1 + r)
        ([[Elementary.max, .id], [.id, .min]].map (pad l r)) ([[Elementary.id]].map (pad l r)) :=
      regularEq_of_local (Or.inl (by decide)) l r
        (isSliced_two (by simp [simpleEnds, pad, Elementary.ends]; omega)
          (by simp [simpleEnds, pad, Elementary.ends]; omega)
          (by simp [simpleEnds, pad, Elementary.ends]; omega))
        (isSliced_row (by simp [simpleEnds, pad, Elementary.ends]; omega)
          (by simp [simpleEnds, pad, Elementary.ends]; omega))
    have he : pad l r [Elementary.id] = List.replicate (l + 1 + r) Elementary.id := by
      simp [pad, List.replicate_add]
    have e₁ : pad l r [Elementary.max, .id] = pad l (r + 1) [.max] := by
      simp [pad, List.replicate_succ]
    have e₂ : pad l r [Elementary.id, .min] = pad (l + 1) r [.min] := by
      simp [pad, List.replicate_add]
    simp only [List.map, e₁, e₂, he] at hz
    have hz' := hz.trans (regularEq_strands (l + 1 + r))
    rw [show l + 1 + r = l + (r + 1) by omega] at hz'
    have hmin : IsSliced [pad l (r + 1) [Elementary.min]] (l + (r + 1)) (l + (r + 1) + 2) :=
      isSliced_single (by simp [Elementary.ends]) (by simp [Elementary.ends]; omega)
    have h := hz'.prepend hmin
    have h' := hr.prepend (isSliced_cupCap (l := l) (r := r + 1) (N := l + (r + 1) + 2) (by omega))
    simpa using h.symm.trans (by simpa using h')

/-- The word `w` under cups is a letter word above cups, for every large enough common width. -/
def IsPushable (b t : ℕ) (w : List (List Elementary)) : Prop :=
  b % 2 = t % 2 ∧ ∃ B : ℕ, ∀ N kb kt : ℕ, B ≤ N → b + 2 * kb = N → t + 2 * kt = N →
    ∃ X, IsLetterWord N X ∧ RegularEq b N (cups t kt ++ w) (X ++ cups b kb)

/-- Being pushable is invariant under regular moves. -/
theorem IsPushable.congr {b t : ℕ} {w w' : List (List Elementary)} (h : IsPushable b t w)
    (he : RegularEq b t w w') : IsPushable b t w' := by
  obtain ⟨hp, B, hB⟩ := h
  refine ⟨hp, B, fun N kb kt hN hb ht => ?_⟩
  obtain ⟨X, hX, hr⟩ := hB N kb kt hN hb ht
  exact ⟨X, hX, (he.symm.prepend (ht ▸ isSliced_cups t kt)).trans hr⟩

/-- The empty word is pushable. -/
theorem isPushable_nil (b : ℕ) : IsPushable b b [] := by
  refine ⟨rfl, 0, fun N kb kt _ hb ht => ⟨[], .nil, ?_⟩⟩
  obtain rfl : kb = kt := by omega
  subst hb
  simpa using RegularEq.refl (isSliced_cups b kb)

/-- A stack of pushable words is pushable. -/
theorem IsPushable.stack {b m t : ℕ} {w w' : List (List Elementary)} (h : IsPushable m t w)
    (h' : IsPushable b m w') (hw' : IsSliced w' b m) : IsPushable b t (w ++ w') := by
  obtain ⟨hp, B, hB⟩ := h
  obtain ⟨hp', B', hB'⟩ := h'
  refine ⟨hp'.trans hp, max (max B B') m, fun N kb kt hN hb ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨km, hm⟩ : ∃ km, m + 2 * km = N := ⟨(N - m) / 2, by omega⟩
  obtain ⟨X, hX, hr⟩ := hB N km kt hN.1.1 hm ht
  obtain ⟨Y, hY, hr'⟩ := hB' N kb km hN.1.2 hb hm
  refine ⟨X ++ Y, hX.append hY, ?_⟩
  have h₁ := hr.append hw'
  have h₂ := hr'.prepend hX.isSliced
  simpa using h₁.trans (by simpa using h₂)

/-- A row with one piece is pushable. -/
theorem isPushable_single (l r : ℕ) (a : Elementary) :
    IsPushable (l + a.ends false + r) (l + a.ends true + r) [pad l r [a]] := by
  cases a with
  | id =>
    simp only [Elementary.ends]
    refine (isPushable_nil (l + 1 + r)).congr ?_
    simpa [pad, List.replicate_add] using (regularEq_strands (l + 1 + r)).symm
  | crossPos =>
    simp only [Elementary.ends]
    refine ⟨rfl, 0, fun N kb kt _ hb ht => ?_⟩
    obtain rfl : kb = kt := by omega
    subst hb
    exact ⟨_, IsLetterWord.nil.pos l (r + 2 * kb) (by omega),
      regularEq_cups_slide (a := .crossPos) rfl rfl kb⟩
  | crossNeg =>
    simp only [Elementary.ends]
    refine ⟨rfl, 0, fun N kb kt _ hb ht => ?_⟩
    obtain rfl : kb = kt := by omega
    subst hb
    exact ⟨_, IsLetterWord.nil.neg l (r + 2 * kb) (by omega),
      regularEq_cups_slide (a := .crossNeg) rfl rfl kb⟩
  | max =>
    simp only [Elementary.ends]
    refine ⟨by omega, 0, fun N kb kt _ hb ht => ?_⟩
    obtain rfl : kt = kb + 1 := by omega
    obtain ⟨Y, hY, hr⟩ := exists_cup_max r l
    rw [show l + r + 2 = l + 2 + r by omega] at hY hr
    obtain ⟨X, hX, hr'⟩ := hY.exists_cups kb
    subst hb
    refine ⟨X, hX, ?_⟩
    have h := (hr.prepend (isSliced_cups (l + 2 + r) kb)).trans hr'
    simpa [cups, show l + r + 2 = l + 2 + r by omega] using h
  | min =>
    simp only [Elementary.ends]
    refine ⟨by omega, 0, fun N kb kt _ hb ht => ?_⟩
    obtain rfl : kb = kt + 1 := by omega
    obtain ⟨Y, hY, hr⟩ := exists_min r l
    rw [show l + r + 2 = l + 2 + r by omega] at hY hr
    obtain ⟨X, hX, hr'⟩ := hY.exists_cups kt
    subst ht
    refine ⟨X, hX, ?_⟩
    have h := (hr.prepend (isSliced_cups (l + 2 + r) kt)).trans
      (by simpa using hr'.append (show IsSliced [cupRow (l + r)] (l + r) (l + 2 + r) by
        simpa [show l + 2 + r = l + r + 2 by omega] using isSliced_cupRow (l + r)))
    simpa [cups, show l + r + 2 = l + 2 + r by omega] using h

/-- A row is pushable. -/
theorem isPushable_row : ∀ (s : List Elementary) (l : ℕ),
    IsPushable (l + simpleEnds s false) (l + simpleEnds s true) [pad l 0 s]
  | [], l => by
    refine (isPushable_nil l).congr ?_
    simpa [pad] using (regularEq_strands l).symm
  | a :: s, l => by
    have h := regularEq_split l 0 [a] s
    have e : ∀ c, simpleEnds [a] c = a.ends c := fun c => by simp [simpleEnds]
    have e₁ : pad l 0 ([a] ++ List.replicate (simpleEnds s true) Elementary.id) =
        pad l (simpleEnds s true) [a] := by simp [pad]
    have e₂ : pad l 0 (List.replicate (a.ends false) Elementary.id ++ s) =
        pad (l + a.ends false) 0 s := by simp [pad, List.replicate_add, -List.replicate_append_replicate]
    simp only [simpleEnds_append_row, e] at h
    rw [e₁, e₂] at h
    simp only [← add_assoc, add_zero] at h
    have hs := (isPushable_single l (simpleEnds s true) a).stack
      (isPushable_row s (l + a.ends false))
      (isSliced_row (by simp [ends_pad]) (by simp [ends_pad]))
    have hc : ∀ c, simpleEnds (a :: s) c = a.ends c + simpleEnds s c := fun c => by
      simp [simpleEnds]
    simp only [hc, ← add_assoc]
    exact hs.congr h.symm

/-- Every sliced word can be pushed through the cups. -/
theorem isPushable_word : ∀ (w : List (List Elementary)) (b t : ℕ), IsSliced w b t →
    IsPushable b t w
  | [], b, t, h => by
    obtain rfl : b = t := h
    exact isPushable_nil b
  | s :: w, b, t, h => by
    have hs := isPushable_row s 0
    simp only [pad, List.replicate_zero, List.nil_append, List.append_nil, zero_add] at hs
    rw [h.1] at hs
    exact hs.stack (isPushable_word w b _ h.2) h.2

/-- A word with `n` points below and above, under cups, is a letter word above the same cups. -/
theorem exists_letterWord {n : ℕ} {w : List (List Elementary)} (h : IsSliced w n n) :
    ∃ k X, IsLetterWord (n + 2 * k) X ∧
      RegularEq n (n + 2 * k) (cups n k ++ w) (X ++ cups n k) := by
  obtain ⟨-, B, hB⟩ := isPushable_word w n n h
  obtain ⟨X, hX, hr⟩ := hB (n + 2 * B) B B (by omega) rfl rfl
  exact ⟨B, X, hX, hr⟩

end KauffmanTangleAlgebra
