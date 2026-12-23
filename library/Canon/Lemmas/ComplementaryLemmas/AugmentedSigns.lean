import Canon.Lemmas.ComplementaryLemmas.AugmentedWords
import Canon.Lemmas.Checks.SlicedSigns
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.SlicedOrientable
import Canon.Lemmas.FoamCategories.Sl2.SlicedShift

/-!
# The signs of an augmented diagram

Directions of the components of an augmented diagram give directions of the components of the
diagram, and the four crossings of a crossing circle have signs that add up to a multiple of four.
So the signs of an augmented diagram know which crossings are left in the twist regions: if all
crossings of the diagram are positive, so are the crossings left over.

## Main results

* `ComplementaryLemmas.IsAugmentedWord.exists_isOrientation`: the signs of an augmented word.
* `IsAugmentedDiagram.numCrossings`: the number of crossings of an augmented diagram.
* `IsAugmentedDiagram.exists_writhe`: the writhe of an augmented diagram of a positive diagram.
-/

open Diagram Diagram.Sliced ComplementaryLemmas.TuraevMoves

namespace ComplementaryLemmas

/-- Directions along the two sides of a row that begins with vertical strands. -/
theorem orientedRow_replicate_append {l : ℕ} {s : List Elementary} {t b : List Bool} :
    orientedRow (List.replicate l .id ++ s) t b = true ↔
      ∃ p t' b', p.length = l ∧ t = p ++ t' ∧ b = p ++ b' ∧ orientedRow s t' b' = true := by
  induction l generalizing t b with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append]
    constructor
    · intro h
      rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [orientedRow] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨p, t', b', rfl, rfl, rfl, h'⟩ := ih.1 h
      exact ⟨x :: p, t', b', rfl, rfl, rfl, h'⟩
    · rintro ⟨_ | ⟨x, p⟩, t', b', hp, rfl, rfl, h⟩
      · simp at hp
      · simpa [orientedRow] using ih.2 ⟨p, t', b', by simpa using hp, rfl, rfl, h⟩

/-- Directions along the two sides of a row of vertical strands. -/
theorem orientedRow_replicate {r : ℕ} {t b : List Bool} :
    orientedRow (List.replicate r .id) t b = true ↔ t = b ∧ t.length = r := by
  have h := orientedRow_replicate_append (l := r) (s := []) (t := t) (b := b)
  rw [List.append_nil] at h
  rw [h]
  constructor
  · rintro ⟨p, t', b', hp, rfl, rfl, h⟩
    rcases t' with _ | ⟨x, t'⟩ <;> rcases b' with _ | ⟨y, b'⟩ <;> simp_all [orientedRow]
  · rintro ⟨rfl, ht⟩
    exact ⟨t, [], [], ht, by simp, by simp, rfl⟩

/-- The signs of a list of ends in two parts. -/
theorem signsAux_append {w : List (List Elementary)} {o : List (List Bool)}
    {gs gs' : List (ℕ × Bool × ℕ)} {k : ℕ} (h : gs.length = 4 * k) :
    signsAux w o (gs ++ gs') = signsAux w o gs ++ signsAux w o gs' := by
  induction k generalizing gs with
  | zero =>
    obtain rfl : gs = [] := List.length_eq_zero_iff.1 h
    rfl
  | succ k ih =>
    rcases gs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, gs⟩⟩⟩⟩ <;> simp at h <;> try omega
    simp [signsAux, ih (gs := gs) (by omega)]

/-- A row on top of a word does not change the signs below. -/
theorem signsAux_bump {w : List (List Elementary)} {o : List (List Bool)} (s : List Elementary)
    (t : List Bool) : ∀ {k : ℕ} {gs : List (ℕ × Bool × ℕ)}, gs.length = 4 * k →
      signsAux (s :: w) (t :: o) (gs.map FoamCat.bump) = signsAux w o gs
  | 0, gs, h => by
    obtain rfl : gs = [] := List.length_eq_zero_iff.1 h
    rfl
  | k + 1, gs, h => by
    rcases gs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, gs⟩⟩⟩⟩ <;> simp at h <;> try omega
    have ha : ∀ g, along (t :: o) (FoamCat.bump g) = along o g := fun g => by
      simp [along, FoamCat.bump]
    have hn : ∀ g, isNegEnd (s :: w) (FoamCat.bump g) = isNegEnd w g := fun g => by
      rw [isNegEnd, FoamCat.pieceAt_bump, isNegEnd]
    simp [signsAux, ha, hn, signsAux_bump s t (k := k) (gs := gs) (by omega)]

theorem signs_cons (s : List Elementary) (w : List (List Elementary)) (t : List Bool)
    (o : List (List Bool)) :
    signs (s :: w) (t :: o) = signsAux (s :: w) (t :: o) (dartEnds [s]) ++ signs w o := by
  rw [signs, FoamCat.dartEnds_cons, signsAux_append (length_dartEnds [s]),
    signsAux_bump s t (length_dartEnds w), signs]

/-- A row without crossings on top does not change the signs. -/
theorem signs_cons_of_countP {s : List Elementary} (h : s.countP Elementary.isCross = 0)
    (w : List (List Elementary)) (t : List Bool) (o : List (List Bool)) :
    signs (s :: w) (t :: o) = signs w o := by
  have hs : dartEnds [s] = [] := List.length_eq_zero_iff.1 (by simp [length_dartEnds, h])
  rw [signs_cons, hs]
  rfl

/-- A row with one crossing among vertical strands has the sign of this crossing on top. -/
theorem signs_cons_pad {e : Elementary} (he : e.isCross = true) (l r : ℕ)
    (w : List (List Elementary)) (t b : List Bool) (o : List (List Bool)) :
    signs (pad l r [e] :: w) (t :: b :: o) =
      (if (b.getD l false == b.getD (l + 1) false) != decide (e = .crossNeg) then 1 else -1) ::
        signs w (b :: o) := by
  have hl : ∀ x, simpleEnds (List.replicate l Elementary.id) x = l := simpleEnds_replicate l
  have hrow : [pad l r [e]][0]? =
      some (List.replicate l .id ++ e :: List.replicate r .id) := by simp [pad]
  obtain ⟨L₁, L₂, hd, hlen, -⟩ := exists_dartEnds_eq [pad l r [e]] 0 _ _ e hrow he
  have hP : pieceEnds 0 e l l =
      [(0, false, l), (0, false, l + 1), (0, true, l + 1), (0, true, l)] := by
    cases e <;> simp_all [pieceEnds, Elementary.ends, Elementary.isCross, List.range_succ]
  rw [hl, hl, hP] at hd
  have hlen' := congrArg List.length hd
  rw [length_dartEnds] at hlen'
  simp [countP_isCross_pad, he] at hlen'
  obtain rfl : L₁ = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : L₂ = [] := List.length_eq_zero_iff.1 (by omega)
  have hn : isNegEnd (pad l r [e] :: w) (0, false, l) = decide (e = .crossNeg) := by
    have h := pieceAt_eq (pad l r [e] :: w) 0 (List.replicate l .id) (List.replicate r .id) e
      (by simp [pad]) false 0 (by cases e <;> first | exact absurd he (by decide) | decide)
    rw [hl, Nat.add_zero] at h
    rw [isNegEnd, h]
    cases e <;> first | exact absurd he (by decide) | rfl
  rw [signs_cons, hd]
  simp [signsAux, along, hn]

/-- Directions along the two sides of a row with one crossing among vertical strands. -/
theorem orientedRow_pad_cross {e : Elementary} (he : e.isCross = true) {l r : ℕ} {t b : List Bool} :
    orientedRow (pad l r [e]) t b = true ↔ ∃ p x y q, p.length = l ∧ q.length = r ∧
      t = p ++ x :: y :: q ∧ b = p ++ y :: x :: q := by
  have h₁ : ∀ t b, orientedRow (e :: List.replicate r .id) t b = true ↔
      ∃ x y q, q.length = r ∧ t = x :: y :: q ∧ b = y :: x :: q := fun t b => by
    constructor
    · intro h
      cases e <;> first | exact absurd he (by decide) | skip
      all_goals
        rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rcases b with _ | ⟨x', _ | ⟨y', b⟩⟩ <;>
          simp [orientedRow, orientedRow_replicate] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, h⟩ := h
        exact ⟨_, _, _, h, rfl, rfl⟩
    · rintro ⟨x, y, q, rfl, rfl, rfl⟩
      cases e <;> first | exact absurd he (by decide) | simp [orientedRow, orientedRow_replicate]
  rw [pad, List.append_assoc, orientedRow_replicate_append]
  constructor
  · rintro ⟨p, t', b', hp, rfl, rfl, h⟩
    obtain ⟨x, y, q, hq, rfl, rfl⟩ := (h₁ _ _).1 h
    exact ⟨p, x, y, q, hp, hq, rfl, rfl⟩
  · rintro ⟨p, x, y, q, hp, hq, rfl, rfl⟩
    exact ⟨p, _, _, hp, rfl, rfl, (h₁ _ _).2 ⟨x, y, q, hq, rfl, rfl⟩⟩

/-- Directions along the two sides of a row with one maximum among vertical strands. -/
theorem orientedRow_pad_max {l r : ℕ} {t b : List Bool} :
    orientedRow (pad l r [.max]) t b = true ↔ ∃ p c q, p.length = l ∧ q.length = r ∧
      t = p ++ q ∧ b = p ++ c :: (!c) :: q := by
  have h₁ : ∀ t b, orientedRow (.max :: List.replicate r .id) t b = true ↔
      ∃ c q, q.length = r ∧ t = q ∧ b = c :: (!c) :: q := fun t b => by
    constructor
    · intro h
      rcases b with _ | ⟨x, _ | ⟨y, b⟩⟩ <;> simp [orientedRow, orientedRow_replicate] at h
      obtain ⟨hxy, rfl, h⟩ := h
      exact ⟨x, t, h, rfl, by cases x <;> cases y <;> simp_all⟩
    · rintro ⟨c, q, rfl, rfl, rfl⟩
      simp [orientedRow, orientedRow_replicate]
  rw [pad, List.append_assoc, orientedRow_replicate_append]
  constructor
  · rintro ⟨p, t', b', hp, rfl, rfl, h⟩
    obtain ⟨c, q, hq, rfl, rfl⟩ := (h₁ _ _).1 h
    exact ⟨p, c, _, hp, hq, rfl, rfl⟩
  · rintro ⟨p, c, q, hp, hq, rfl, rfl⟩
    exact ⟨p, _, _, hp, rfl, rfl, (h₁ _ _).2 ⟨c, q, hq, rfl, rfl⟩⟩

/-- Directions along the two sides of a row with one minimum among vertical strands. -/
theorem orientedRow_pad_min {l r : ℕ} {t b : List Bool} :
    orientedRow (pad l r [.min]) t b = true ↔ ∃ p c q, p.length = l ∧ q.length = r ∧
      t = p ++ c :: (!c) :: q ∧ b = p ++ q := by
  have h₁ : ∀ t b, orientedRow (.min :: List.replicate r .id) t b = true ↔
      ∃ c q, q.length = r ∧ t = c :: (!c) :: q ∧ b = q := fun t b => by
    constructor
    · intro h
      rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [orientedRow, orientedRow_replicate] at h
      obtain ⟨hxy, rfl, h⟩ := h
      exact ⟨x, t, h, by cases x <;> cases y <;> simp_all, rfl⟩
    · rintro ⟨c, q, rfl, rfl, rfl⟩
      simp [orientedRow, orientedRow_replicate]
  rw [pad, List.append_assoc, orientedRow_replicate_append]
  constructor
  · rintro ⟨p, t', b', hp, rfl, rfl, h⟩
    obtain ⟨c, q, hq, rfl, rfl⟩ := (h₁ _ _).1 h
    exact ⟨p, c, _, hp, hq, rfl, rfl⟩
  · rintro ⟨p, c, q, hp, hq, rfl, rfl⟩
    exact ⟨p, _, _, hp, rfl, rfl, (h₁ _ _).2 ⟨c, q, hq, rfl, rfl⟩⟩

/-- An orientation of a word with a row on top. -/
theorem isOrientation_cons_iff {s : List Elementary} {w : List (List Elementary)} {t : List Bool}
    {o : List (List Bool)} : IsOrientation (s :: w) (t :: o) ↔
      ∃ b o', o = b :: o' ∧ orientedRow s t b = true ∧ IsOrientation w (b :: o') := by
  rcases o with _ | ⟨b, o⟩ <;> simp [IsOrientation]

/-- The line below a crossing, from the line above it. -/
theorem eq_of_orientedRow_cross {e : Elementary} (he : e.isCross = true) {r : ℕ} {p q b : List Bool}
    {x y : Bool} (h : orientedRow (pad p.length r [e]) (p ++ x :: y :: q) b = true) :
    b = p ++ y :: x :: q := by
  obtain ⟨p', x', y', q', hp, -, ht, rfl⟩ := (orientedRow_pad_cross he).1 h
  obtain ⟨rfl, ht⟩ := List.append_inj ht hp.symm
  obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ q = q' := by simpa using ht
  rfl

/-- The rows of a crossing circle between vertical strands. -/
theorem map_pad_crossingCircle (l r : ℕ) : crossingCircle.map (pad l r) =
    [pad l (r + 2) [.max], pad (l + 1) (r + 1) [.crossNeg], pad (l + 2) r [.crossNeg],
      pad (l + 2) r [.crossNeg], pad (l + 1) (r + 1) [.crossNeg], pad l (r + 2) [.min]] := by
  have h : ∀ (l : ℕ) (s : List Elementary), List.replicate l .id ++ .id :: s =
      .id :: (List.replicate l .id ++ s) := fun l s => by
    induction l with
    | zero => rfl
    | succ l ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]
  simp [crossingCircle, pad, List.replicate_succ, h]

/-- Below a crossing circle the strands have the directions that they have above it, and the signs
of its four crossings add up to a multiple of four. -/
theorem exists_of_crossingCircle {l r : ℕ} {u : List (List Elementary)} {t : List Bool}
    {o : List (List Bool)} (h : IsOrientation (crossingCircle.map (pad l r) ++ u) (t :: o)) :
    ∃ p x y q o' m, p.length = l ∧ q.length = r ∧ t = p ++ x :: y :: q ∧ IsOrientation u (t :: o') ∧
      writhe (crossingCircle.map (pad l r) ++ u) (t :: o) = 4 * m + writhe u (t :: o') := by
  rw [map_pad_crossingCircle] at h ⊢
  simp only [List.cons_append, List.nil_append, isOrientation_cons_iff] at h ⊢
  obtain ⟨b₁, o₁, rfl, h₁, b₂, o₂, rfl, h₂, b₃, o₃, rfl, h₃, b₄, o₄, rfl, h₄, b₅, o₅, rfl, h₅,
    b₆, o₆, rfl, h₆, h⟩ := h
  obtain ⟨p, c, q, rfl, hq, rfl, rfl⟩ := orientedRow_pad_max.1 h₁
  rcases q with _ | ⟨x, _ | ⟨y, q⟩⟩ <;> simp at hq
  have hX : Elementary.crossNeg.isCross = true := rfl
  obtain rfl : b₂ = p ++ [c] ++ x :: (!c) :: y :: q :=
    eq_of_orientedRow_cross hX (r := r + 1) (by simpa using h₂)
  obtain rfl : b₃ = p ++ [c, x] ++ y :: (!c) :: q :=
    eq_of_orientedRow_cross hX (r := r) (by simpa using h₃)
  obtain rfl : b₄ = p ++ [c, x] ++ (!c) :: y :: q :=
    eq_of_orientedRow_cross hX (r := r) (by simpa using h₄)
  obtain rfl : b₅ = p ++ [c] ++ (!c) :: x :: y :: q :=
    eq_of_orientedRow_cross hX (r := r + 1) (by simpa using h₅)
  obtain ⟨p', c', q', hp, -, ht, rfl⟩ := orientedRow_pad_min.1 h₆
  obtain ⟨rfl, ht⟩ := List.append_inj (s₁ := p) (t₁ := c :: (!c) :: x :: y :: q)
    (by simpa using ht) hp.symm
  obtain ⟨rfl, rfl⟩ : c = c' ∧ x :: y :: q = q' := by simpa using ht
  refine ⟨p, x, y, q, o₆, ?_, rfl, by omega, rfl, h, ?_⟩
  · exact (if x = c then 1 else 0) + (if y = c then 1 else 0) - 1
  · have h0 : ∀ l r, (pad l r [Elementary.max]).countP Elementary.isCross = 0 ∧
        (pad l r [Elementary.min]).countP Elementary.isCross = 0 := fun l r => by
      simp [countP_isCross_pad, Elementary.isCross]
    rw [writhe, writhe, signs_cons_of_countP (h0 _ _).1, signs_cons_pad hX, signs_cons_pad hX,
      signs_cons_pad hX, signs_cons_pad hX, signs_cons_of_countP (h0 _ _).2]
    have hg : ∀ (s : List Bool) (n : ℕ), (p ++ s).getD (p.length + n) false = s.getD n false :=
      fun s n => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    simp only [List.sum_cons, List.append_assoc, List.cons_append, List.nil_append, add_assoc, hg]
    cases x <;> cases y <;> cases c <;> simp <;> ring

/-- The sign of a crossing whose lower ends have the directions `x` and `y`. -/
def crossSign (e : Elementary) (x y : Bool) : ℤ :=
  if (x == y) != decide (e = .crossNeg) then 1 else -1

/-- A crossing on top of an oriented word. -/
theorem isOrientation_cross {e : Elementary} (he : e.isCross = true) {p q : List Bool} {x y : Bool}
    {w : List (List Elementary)} {o : List (List Bool)}
    (h : IsOrientation w ((p ++ y :: x :: q) :: o)) :
    IsOrientation (pad p.length q.length [e] :: w)
        ((p ++ x :: y :: q) :: (p ++ y :: x :: q) :: o) ∧
      signs (pad p.length q.length [e] :: w) ((p ++ x :: y :: q) :: (p ++ y :: x :: q) :: o) =
        crossSign e x y :: signs w ((p ++ y :: x :: q) :: o) := by
  refine ⟨⟨(orientedRow_pad_cross he).2 ⟨p, x, y, q, rfl, rfl, rfl, rfl⟩, h⟩, ?_⟩
  have hg : ∀ (s : List Bool) (n : ℕ), (p ++ s).getD (p.length + n) false = s.getD n false :=
    fun s n => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  rw [signs_cons_pad he, hg, show p.length = p.length + 0 from rfl, hg]
  congr 1
  cases x <;> cases y <;> rfl

/-- A column of crossings on top of an oriented word: all its crossings have one sign. -/
theorem exists_column {e : Elementary} (he : e.isCross = true) {p q : List Bool}
    {w : List (List Elementary)} {o : List (List Bool)} (k : ℕ) {x y : Bool}
    (h : IsOrientation w ((if k % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q) :: o)) :
    ∃ o', IsOrientation ((List.replicate k [e]).map (pad p.length q.length) ++ w)
        ((p ++ x :: y :: q) :: o') ∧
      signs ((List.replicate k [e]).map (pad p.length q.length) ++ w) ((p ++ x :: y :: q) :: o') =
        List.replicate k (crossSign e x y) ++
          signs w ((if k % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q) :: o) := by
  induction k generalizing x y with
  | zero => exact ⟨o, h, rfl⟩
  | succ k ih =>
    have hk : (if (k + 1) % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q) =
        if k % 2 = 0 then p ++ y :: x :: q else p ++ x :: y :: q := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [if_neg (by omega), if_pos h]
      · rw [if_pos (by omega), if_neg (by omega)]
    rw [hk] at h ⊢
    obtain ⟨o', h₁, h₂⟩ := ih h
    obtain ⟨h₃, h₄⟩ := isOrientation_cross he (x := x) (y := y) h₁
    refine ⟨_, h₃, h₄.trans ?_⟩
    rw [h₂, show crossSign e y x = crossSign e x y by cases x <;> cases y <;> rfl]
    rfl

namespace IsAugmentedWord

/-- **The signs of an augmented word.**  Directions of the strands of an augmented word give
directions of the strands of the word; and if all crossings of the word are then positive, an even
number of the crossings of the augmented word are negative. -/
theorem exists_isOrientation {n : ℕ} {w w' : List (List Elementary)} (h : IsAugmentedWord n w w')
    {t : List Bool} {o' : List (List Bool)} (ho : IsOrientation w' (t :: o')) :
    ∃ o, IsOrientation w (t :: o) ∧ ((∀ ε ∈ signs w (t :: o), ε = 1) →
      ∃ m, writhe w' (t :: o') = 4 * m + wordCrossings w') := by
  induction h generalizing t o' with
  | nil => exact ⟨o', ho, fun _ => ⟨0, by
      obtain rfl : o' = [] := by rcases o' with _ | _ <;> simp_all [IsOrientation]
      rfl⟩⟩
  | row s hs h ih =>
    obtain ⟨b, o₁, rfl, hr, ho⟩ := isOrientation_cons_iff.1 ho
    obtain ⟨o, hw, hsign⟩ := ih ho
    have h0 : s.countP Elementary.isCross = 0 := List.countP_eq_zero.2 fun e he => by simp [hs e he]
    refine ⟨b :: o, ⟨hr, hw⟩, fun h1 => ?_⟩
    rw [signs_cons_of_countP h0] at h1
    obtain ⟨m, hm⟩ := hsign h1
    refine ⟨m, ?_⟩
    rw [writhe, signs_cons_of_countP h0, ← writhe, hm]
    simp [wordCrossings, h0]
  | column l r k e he hk h ih =>
    rename_i n v v'
    rw [List.map_append, List.append_assoc] at ho ⊢
    obtain ⟨p, x, y, q, o₁, m, rfl, rfl, rfl, ho, hm⟩ := exists_of_crossingCircle ho
    have hrest : ∃ o₂,
        IsOrientation v' ((if k % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q) :: o₂) ∧
        writhe ((List.replicate (k % 2) [e]).map (pad p.length q.length) ++ v')
          ((p ++ x :: y :: q) :: o₁) = ((k % 2 : ℕ) : ℤ) * crossSign e x y +
            writhe v' ((if k % 2 = 0 then p ++ x :: y :: q else p ++ y :: x :: q) :: o₂) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [h] at ho ⊢
        exact ⟨o₁, ho, by simp⟩
      · rw [h] at ho ⊢
        simp only [List.replicate_one, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append] at ho ⊢
        obtain ⟨b, o₂, rfl, hr, ho⟩ := isOrientation_cons_iff.1 ho
        obtain rfl := eq_of_orientedRow_cross he hr
        refine ⟨o₂, ho, ?_⟩
        rw [writhe, (isOrientation_cross he (x := x) (y := y) ho).2, List.sum_cons, ← writhe]
        simp
    obtain ⟨o₂, ho₂, hw⟩ := hrest
    obtain ⟨o, hv, hsign⟩ := ih ho₂
    obtain ⟨o₃, h₃, hs₃⟩ := exists_column he k hv
    refine ⟨o₃, h₃, fun h1 => ?_⟩
    rw [hs₃] at h1
    obtain ⟨m', hm'⟩ := hsign fun ε hε => h1 ε (List.mem_append_right _ hε)
    have h1 : crossSign e x y = 1 := h1 _ (List.mem_append_left _ (List.mem_replicate.2 ⟨hk, rfl⟩))
    refine ⟨m + m' - 1, ?_⟩
    rw [hm, hw, hm', h1]
    simp only [wordCrossings_append, wordCrossings_pad, wordCrossings_replicate he,
      show wordCrossings crossingCircle = 4 by decide]
    push_cast
    ring

end IsAugmentedWord

end ComplementaryLemmas

namespace IsAugmentedDiagram

variable {D D' : PD}

/-- An augmented diagram has four crossings for each twist region, and one more for each twist
region with an odd number of crossings. -/
theorem numCrossings (h : IsAugmentedDiagram D D') : 4 * twistNumber D ≤ D'.numCrossings ∧
    D'.numCrossings ≤ 5 * twistNumber D ∧ D'.numCrossings % 2 = D.numCrossings % 2 := by
  obtain ⟨w, w', hw, h, hD, hD'⟩ := h
  obtain ⟨e, r, he⟩ := (PD.iso_iff _ _).1 hD
  obtain ⟨e', r', he'⟩ := (PD.iso_iff _ _).1 hD'
  rw [he.numCrossings_eq, he'.numCrossings_eq, ComplementaryLemmas.numCrossings_toPD hw,
    ComplementaryLemmas.numCrossings_toPD (h.isSliced hw)]
  exact h.crossings.2

/-- **The signs of an augmented diagram.**  If all crossings of a diagram are positive, whatever the
directions of its components, an even number of the crossings of an augmented diagram are negative,
for some directions of its components. -/
theorem exists_writhe (h : IsAugmentedDiagram D D') (hD : ∀ (O : D.Orientation) c, D.sign O c = 1) :
    ∃ (O' : D'.Orientation) (m : ℤ), D'.writhe O' = 4 * m + D'.numCrossings := by
  obtain ⟨w, w', hw, h, hi, hi'⟩ := h
  obtain ⟨e, r, he⟩ := (PD.iso_iff _ _).1 hi
  obtain ⟨e', r', he'⟩ := (PD.iso_iff _ _).1 hi'
  have hw' := h.isSliced hw
  obtain ⟨_ | ⟨t, o'⟩, ho'⟩ := exists_isOrientation hw'
  · cases w' <;> exact ho'.elim
  obtain ⟨o, ho, hsign⟩ := h.exists_isOrientation ho'
  obtain ⟨O, hO, -⟩ := Checks.SlicedSigns.exists_orientation hw ho
  obtain ⟨O', hO', -⟩ := Checks.SlicedSigns.exists_orientation hw' ho'
  obtain ⟨m, hm⟩ := hsign fun ε hε => by
    rw [← hO, List.mem_ofFn] at hε
    obtain ⟨c, rfl⟩ := hε
    rw [← he.symm.sign_mapOrientation O c]
    exact hD _ _
  refine ⟨he'.symm.mapOrientation O', m, ?_⟩
  rw [he'.symm.writhe_mapOrientation, PD.writhe, ← List.sum_ofFn, hO', ← writhe, hm,
    he'.numCrossings_eq, ComplementaryLemmas.numCrossings_toPD hw']

end IsAugmentedDiagram
