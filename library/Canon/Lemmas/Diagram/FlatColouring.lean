import Canon.Diagram.StripTangle
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Diagram.FlatWord
import Canon.Lemmas.FoamCategories.Sl2.SmoothedLines

/-!
# Colourings of the lines of flat words

A flat word without ends draws circles; they are counted by the bits on the lines that alternate
along its maxima and minima. Exchanges of heights and zigzags keep the circles, an inserted
bubble adds one, and a smoothed crossing has the bits of no row or of a maximum below a minimum.
So the circles of a smoothing of a sliced diagram are those of its flat word.

## Main results

* `Diagram.FlatWord.numCircles_exchange`, `Diagram.FlatWord.numCircles_zigzag`,
  `Diagram.FlatWord.numCircles_circle`
-/

namespace Diagram.FlatWord

open Sliced FoamCat

/-- The row of one step of a flat word that starts from `k` strands. -/
def row (k : ℕ) : Bool × ℕ → List Elementary
  | (true, i) => pad i (k - 2 - i) [.max]
  | (false, i) => pad i (k - i) [.min]

/-- The rows of a flat word from `k` strands, from the top down. -/
def rows : ℕ → List (Bool × ℕ) → List (List Elementary)
  | _, [] => []
  | k, (true, i) :: w => rows (k - 2) w ++ [row k (true, i)]
  | k, (false, i) :: w => rows (k + 2) w ++ [row k (false, i)]

theorem rows_append : ∀ {A C : List (Bool × ℕ)} {k m : ℕ}, IsPath k A m →
    rows k (A ++ C) = rows m C ++ rows k A
  | [], C, k, m, h => by obtain rfl : k = m := h; simp [rows]
  | (true, i) :: A, C, k, m, h => by
    simp only [List.cons_append, rows, rows_append h.2, List.append_assoc]
  | (false, i) :: A, C, k, m, h => by
    simp only [List.cons_append, rows, rows_append h.2, List.append_assoc]

theorem isSliced_rows : ∀ {w : List (Bool × ℕ)} {k k' : ℕ}, IsPath k w k' →
    IsSliced (rows k w) k k'
  | [], _, _, h => h
  | (true, i) :: w, k, k', h => by
    refine isSliced_append_singleton (isSliced_rows h.2) ?_ _ ?_
    all_goals simp [row, pad, simpleEnds, Elementary.ends]
    all_goals (have := h.1; omega)
  | (false, i) :: w, k, k', h => by
    refine isSliced_append_singleton (isSliced_rows h.2) ?_ _ ?_
    all_goals simp [row, pad, simpleEnds, Elementary.ends]
    all_goals (have := h.1; omega)

/-- The alternating bits on the lines of a word below the top line `t`. -/
abbrev Below (R : List (List Elementary)) (σ : ℕ → Bool) (t : List Bool) : Type :=
  {L : List (List Bool) // IsSmoothColouring R σ (t :: L)}

/-- The bits of a word with a new row on top are those of the row and those below it. -/
def belowCons (s : List Elementary) (R : List (List Elementary)) (σ : ℕ → Bool) (t : List Bool) :
    Below (s :: R) σ t ≃
      Σ b : {b // RowFlips s σ t b},
        Below R (fun n => σ (s.countP Elementary.isCross + n)) b.1 where
  toFun L :=
    have h := isSmoothColouring_cons.1 L.2
    have hL : L.1 ≠ [] := fun e => by simpa [e] using h.2.1
    ⟨⟨L.1.getD 0 [], h.1⟩, ⟨L.1.tail, by
      obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil hL
      simpa [hxl] using h.2⟩⟩
  invFun p := ⟨p.1.1 :: p.2.1, isSmoothColouring_cons.2 ⟨p.1.2, p.2.2⟩⟩
  left_inv L := by
    have h := isSmoothColouring_cons.1 L.2
    obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil fun e : L.1 = [] => by simpa [e] using h.2.1
    exact Subtype.ext (by simp [hxl])
  right_inv _ := rfl

/-- Bits of a row with one piece among vertical strands. -/
theorem rowFlips_pad {p q : ℕ} {e : Elementary} {σ : ℕ → Bool} {t b : List Bool} :
    RowFlips (pad p q [e]) σ t b ↔ ∃ A te be C, t = A ++ te ++ C ∧ b = A ++ be ++ C ∧
      A.length = p ∧ C.length = q ∧ PieceFlips (σ 0) e te be := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h.length
    simp [pad, simpleEnds, show ∀ b, Elementary.id.ends b = 1 from fun _ => rfl] at h₁ h₂
    have key : RowFlips (List.replicate p .id ++ ([e] ++ List.replicate q .id)) σ
        (t.take p ++ ((t.drop p).take (e.ends true) ++ t.drop (p + e.ends true)))
        (b.take p ++ ((b.drop p).take (e.ends false) ++ b.drop (p + e.ends false))) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop, ← List.drop_drop,
        List.take_append_drop, List.take_append_drop]
      simpa [pad] using h
    rw [rowFlips_append (by simp [simpleEnds, show Elementary.id.ends true = 1 from rfl]; omega)
        (by simp [simpleEnds, show Elementary.id.ends false = 1 from rfl]; omega),
      rowFlips_append (by simp [simpleEnds]; omega) (by simp [simpleEnds]; omega),
      rowFlips_replicate, rowFlips_replicate, rowFlips_singleton] at key
    obtain ⟨⟨hA, hA'⟩, hp, hC, hC'⟩ := key
    refine ⟨t.take p, (t.drop p).take (e.ends true), (b.drop p).take (e.ends false),
      t.drop (p + e.ends true), ?_, ?_, hA, hC, ?_⟩
    · rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
    · rw [hA', hC', ← List.drop_drop, List.append_assoc, List.take_append_drop,
        List.take_append_drop]
    · simpa [List.countP_replicate, Elementary.isCross] using hp
  · rintro ⟨A, te, be, C, rfl, rfl, hA, hC, hp⟩
    rw [pad, List.append_assoc, List.append_assoc, List.append_assoc,
      rowFlips_append (by simp [simpleEnds, Elementary.ends, hA])
        (by simp [simpleEnds, Elementary.ends, hA]),
      rowFlips_append (by simp [simpleEnds, hp.1]) (by simp [simpleEnds, hp.2.1]),
      rowFlips_replicate, rowFlips_replicate, rowFlips_singleton]
    exact ⟨⟨hA, rfl⟩, by simpa [List.countP_replicate, Elementary.isCross] using hp, hC, rfl⟩

/-- Bits at a maximum: two different ones below. -/
theorem pieceFlips_max {s : Bool} {te be : List Bool} :
    PieceFlips s .max te be ↔ te = [] ∧ ∃ x, be = [x, !x] := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    simp [Elementary.ends] at h₁ h₂
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h₂
    subst h₁
    have := h false 0 (by simp [Elementary.ends])
    simp [pieceBit, smoothThrough, Elementary.through] at this
    exact ⟨rfl, x, by simp [this]⟩
  · rintro ⟨rfl, x, rfl⟩
    refine ⟨rfl, rfl, fun side loc h => ?_⟩
    cases side <;> simp [Elementary.ends] at h
    interval_cases loc <;> simp [pieceBit, smoothThrough, Elementary.through]

/-- Bits at a minimum: two different ones above. -/
theorem pieceFlips_min {s : Bool} {te be : List Bool} :
    PieceFlips s .min te be ↔ be = [] ∧ ∃ x, te = [x, !x] := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    simp [Elementary.ends] at h₁ h₂
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h₁
    subst h₂
    have := h true 0 (by simp [Elementary.ends])
    simp [pieceBit, smoothThrough, Elementary.through] at this
    exact ⟨rfl, x, by simp [this]⟩
  · rintro ⟨rfl, x, rfl⟩
    refine ⟨rfl, rfl, fun side loc h => ?_⟩
    cases side <;> simp [Elementary.ends] at h
    interval_cases loc <;> simp [pieceBit, smoothThrough, Elementary.through]

/-- Bits at a crossing smoothed vertically or horizontally. -/
theorem pieceFlips_crossing {s over : Bool} {te be : List Bool} :
    PieceFlips s (if over then .crossPos else .crossNeg) te be ↔ te.length = 2 ∧ be.length = 2 ∧
      if s = over then (∃ x, te = [x, !x]) ∧ ∃ x, be = [x, !x] else te = be := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    have h₁ : te.length = 2 := by cases over <;> simpa [Elementary.ends] using h₁
    have h₂ : be.length = 2 := by cases over <;> simpa [Elementary.ends] using h₂
    refine ⟨h₁, h₂, ?_⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h₁
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 h₂
    have he : ∀ side, (if over then Elementary.crossPos else .crossNeg).ends side = 2 := by
      cases over <;> simp [Elementary.ends]
    have k₀ := h true 0 (by simp [he])
    have k₁ := h true 1 (by simp [he])
    have k₂ := h false 0 (by simp [he])
    revert k₀ k₁ k₂
    cases over <;> cases s <;> cases x <;> cases y <;> cases u <;> cases v <;>
      simp [pieceBit, smoothThrough]
  · rintro ⟨h₁, h₂, h⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h₁
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 h₂
    refine ⟨by cases over <;> rfl, by cases over <;> rfl, fun side loc hl => ?_⟩
    have hl : loc < 2 := by cases over <;> simpa [Elementary.ends] using hl
    cases over <;> cases s <;> simp at h <;> interval_cases loc <;> cases side <;>
      simp [pieceBit, smoothThrough, h]

/-- Bits along the row of a maximum. -/
theorem rowFlips_row_true {k i : ℕ} (hi : i + 2 ≤ k) {σ : ℕ → Bool} {t b : List Bool} :
    RowFlips (row k (true, i)) σ t b ↔ ∃ A x C, t = A ++ C ∧ b = A ++ [x, !x] ++ C ∧
      A.length = i ∧ C.length + i + 2 = k := by
  rw [row, rowFlips_pad]
  constructor
  · rintro ⟨A, te, be, C, rfl, rfl, hA, hC, hp⟩
    obtain ⟨rfl, x, rfl⟩ := pieceFlips_max.1 hp
    exact ⟨A, x, C, by simp, rfl, hA, by omega⟩
  · rintro ⟨A, x, C, rfl, rfl, hA, hC⟩
    exact ⟨A, [], [x, !x], C, by simp, rfl, hA, by omega, pieceFlips_max.2 ⟨rfl, x, rfl⟩⟩

/-- Bits along the row of a minimum. -/
theorem rowFlips_row_false {k i : ℕ} (hi : i ≤ k) {σ : ℕ → Bool} {t b : List Bool} :
    RowFlips (row k (false, i)) σ t b ↔ ∃ A x C, t = A ++ [x, !x] ++ C ∧ b = A ++ C ∧
      A.length = i ∧ C.length + i = k := by
  rw [row, rowFlips_pad]
  constructor
  · rintro ⟨A, te, be, C, rfl, rfl, hA, hC, hp⟩
    obtain ⟨rfl, x, rfl⟩ := pieceFlips_min.1 hp
    exact ⟨A, x, C, rfl, by simp, hA, by omega⟩
  · rintro ⟨A, x, C, rfl, rfl, hA, hC⟩
    exact ⟨A, [x, !x], [], C, rfl, by simp, hA, by omega, pieceFlips_min.2 ⟨rfl, x, rfl⟩⟩

theorem countP_row (k : ℕ) (s : Bool × ℕ) : (row k s).countP Elementary.isCross = 0 := by
  rcases s with ⟨_ | _, i⟩ <;> simp [row, pad, List.countP_replicate, Elementary.isCross]

/-- The top line of the bits of a word has its number of ends. -/
theorem length_of_below {R : List (List Elementary)} {σ : ℕ → Bool} {n : ℕ}
    (hR : IsSliced R 0 n) {t : List Bool} (L : Below R σ t) : t.length = n := by
  cases R with
  | nil =>
    obtain rfl : 0 = n := hR
    have := isSmoothColouring_nil.1 L.2
    simp_all
  | cons s R =>
    rw [← hR.1]
    exact (isSmoothColouring_cons.1 L.2).1.length.1

/-- Bits below equal top lines correspond. -/
theorem nonempty_below_congr {P X Y : List (List Elementary)} {α : Type}
    (h : ∀ σ t, Nonempty (Below X σ t ≃ α × Below Y σ t)) (σ : ℕ → Bool) (t : List Bool) :
    Nonempty (Below (P ++ X) σ t ≃ α × Below (P ++ Y) σ t) := by
  induction P generalizing σ t with
  | nil => exact h σ t
  | cons s P ih =>
    exact ⟨(belowCons s (P ++ X) σ t).trans
      (((Equiv.sigmaCongrRight fun b => (ih _ b.1).some).trans
        { toFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
          invFun := fun q => ⟨q.2.1, q.1, q.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).trans
        (Equiv.prodCongr (Equiv.refl α) (belowCons s (P ++ Y) σ t).symm))⟩

/-- The bits of a word with two flat rows on top. -/
def belowTwo (k₁ k₂ : ℕ) (s₁ s₂ : Bool × ℕ) (X : List (List Elementary)) (σ : ℕ → Bool)
    (t : List Bool) : Below (row k₁ s₁ :: row k₂ s₂ :: X) σ t ≃
      Σ b : List Bool, {m // RowFlips (row k₁ s₁) σ t m ∧ RowFlips (row k₂ s₂) σ m b} ×
        Below X σ b :=
  (belowCons _ _ _ _).trans <| (Equiv.sigmaCongrRight fun _ => belowCons _ _ _ _).trans
    { toFun := fun p => ⟨p.2.1.1, ⟨p.1.1, p.1.2, by simpa [countP_row] using p.2.1.2⟩,
        ⟨p.2.2.1, by simpa [countP_row] using p.2.2.2⟩⟩
      invFun := fun q => ⟨⟨q.2.1.1, q.2.1.2.1⟩, ⟨q.1, by simpa [countP_row] using q.2.1.2.2⟩,
        ⟨q.2.2.1, by simpa [countP_row] using q.2.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Two ways of cutting one list at two places. -/
theorem exists_between {A A' C C' : List Bool} (h : A ++ C = A' ++ C')
    (hl : A.length ≤ A'.length) : ∃ B, A' = A ++ B ∧ C = B ++ C' := by
  rcases List.append_eq_append_iff.1 h with ⟨B, hB, hC⟩ | ⟨B, hB, hC⟩
  · exact ⟨B, hB, hC⟩
  · have hB' := congrArg List.length hB
    simp only [List.length_append] at hB'
    obtain rfl : B = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simpa using hB.symm, by simpa using hC.symm⟩

/-- Lists cut at the same place have the same parts. -/
theorem eq_of_append_eq {A A' C C' : List Bool} (h : A ++ C = A' ++ C')
    (hl : A.length = A'.length) : A = A' ∧ C = C' :=
  List.append_inj h hl

/-- A maximum above a minimum is a minimum above a maximum. -/
theorem middle_exchange {k a b : ℕ} {σ : ℕ → Bool} {t u : List Bool} (ha : a + 2 ≤ k)
    (hb : b + 2 ≤ k) :
    (b ≤ a → ((∃ m, RowFlips (row (k + 2) (true, a + 2)) σ t m ∧
        RowFlips (row k (false, b)) σ m u) ↔
      ∃ m, RowFlips (row (k - 2) (false, b)) σ t m ∧ RowFlips (row k (true, a)) σ m u)) ∧
    (a ≤ b → ((∃ m, RowFlips (row (k + 2) (true, a)) σ t m ∧
        RowFlips (row k (false, b + 2)) σ m u) ↔
      ∃ m, RowFlips (row (k - 2) (false, b)) σ t m ∧ RowFlips (row k (true, a)) σ m u)) := by
  refine ⟨fun hba => ?_, fun hab => ?_⟩
  · simp only [rowFlips_row_true (show a + 2 + 2 ≤ k + 2 by omega), rowFlips_row_true ha,
      rowFlips_row_false (show b ≤ k by omega), rowFlips_row_false (show b ≤ k - 2 by omega)]
    constructor
    · rintro ⟨_, ⟨A₂, y, C₂, rfl, rfl, hA₂, hC₂⟩, A, x, C, hm, rfl, hA, hC⟩
      obtain ⟨B, rfl, rfl⟩ := exists_between (A := A ++ [x, !x]) (C := C) (A' := A₂)
        (C' := [y, !y] ++ C₂) (by simpa using hm.symm) (by simp; omega)
      simp only [List.length_append, List.length_cons, List.length_nil] at hA₂ hC
      exact ⟨A ++ B ++ C₂, ⟨A, x, B ++ C₂, by simp, by simp, hA, by simp; omega⟩,
        A ++ B, y, C₂, rfl, by simp, by simp; omega, by omega⟩
    · rintro ⟨_, ⟨A, x, C, rfl, rfl, hA, hC⟩, A₂, y, C₂, hm, rfl, hA₂, hC₂⟩
      obtain ⟨B, rfl, rfl⟩ := exists_between hm (by omega)
      simp only [List.length_append] at hA₂ hC
      exact ⟨A ++ [x, !x] ++ B ++ [y, !y] ++ C₂,
        ⟨A ++ [x, !x] ++ B, y, C₂, by simp, rfl, by simp; omega, by omega⟩,
        A, x, B ++ [y, !y] ++ C₂, by simp, by simp, hA, by simp; omega⟩
  · simp only [rowFlips_row_true (show a + 2 ≤ k + 2 by omega), rowFlips_row_true ha,
      rowFlips_row_false (show b + 2 ≤ k by omega), rowFlips_row_false (show b ≤ k - 2 by omega)]
    constructor
    · rintro ⟨_, ⟨A, x, C, rfl, rfl, hA, hC⟩, A₂, y, C₂, hm, rfl, hA₂, hC₂⟩
      obtain ⟨B, rfl, rfl⟩ := exists_between (A := A ++ [x, !x]) (C := C) (A' := A₂)
        (C' := [y, !y] ++ C₂) (by simpa using hm) (by simp; omega)
      simp only [List.length_append, List.length_cons, List.length_nil] at hA₂ hC
      exact ⟨A ++ B ++ C₂, ⟨A ++ B, y, C₂, by simp, rfl, by simp; omega, by omega⟩,
        A, x, B ++ C₂, by simp, by simp, hA, by simp; omega⟩
    · rintro ⟨_, ⟨A₂, y, C₂, rfl, rfl, hA₂, hC₂⟩, A, x, C, hm, rfl, hA, hC⟩
      obtain ⟨B, rfl, rfl⟩ := exists_between hm.symm (by omega)
      simp only [List.length_append] at hA₂ hC
      exact ⟨A ++ [x, !x] ++ B ++ [y, !y] ++ C₂,
        ⟨A, x, B ++ [y, !y] ++ C₂, by simp, by simp, hA, by simp; omega⟩,
        A ++ [x, !x] ++ B, y, C₂, by simp, by simp, by simp; omega, by omega⟩

/-- The bits between a minimum and the row below it are determined from above. -/
theorem middle_unique_false {k i : ℕ} (hi : i ≤ k) {σ : ℕ → Bool} {t m m' : List Bool}
    (h : RowFlips (row k (false, i)) σ t m) (h' : RowFlips (row k (false, i)) σ t m') : m = m' := by
  obtain ⟨A, x, C, rfl, rfl, hA, -⟩ := (rowFlips_row_false hi).1 h
  obtain ⟨A', x', C', ht, rfl, hA', -⟩ := (rowFlips_row_false hi).1 h'
  rw [List.append_assoc, List.append_assoc] at ht
  obtain ⟨rfl, ht'⟩ := eq_of_append_eq ht (hA.trans hA'.symm)
  rw [(eq_of_append_eq ht' rfl).2]

/-- The bits between a maximum above a minimum are determined by those above and below, unless
they make a circle. -/
theorem middle_unique_true {k i j : ℕ} (hne : i ≠ j) (hi : i ≤ k) (hj : j ≤ k) {σ : ℕ → Bool}
    {t u m m' : List Bool} (h : RowFlips (row (k + 2) (true, i)) σ t m)
    (g : RowFlips (row k (false, j)) σ m u) (h' : RowFlips (row (k + 2) (true, i)) σ t m')
    (g' : RowFlips (row k (false, j)) σ m' u) : m = m' := by
  obtain ⟨A, x, C, rfl, rfl, hA, -⟩ := (rowFlips_row_true (by omega)).1 h
  obtain ⟨A', x', C', ht, rfl, hA', -⟩ := (rowFlips_row_true (by omega)).1 h'
  obtain ⟨rfl, rfl⟩ := eq_of_append_eq ht (hA.trans hA'.symm)
  obtain ⟨P, y, Q, hm, rfl, hP, -⟩ := (rowFlips_row_false hj).1 g
  obtain ⟨P', y', Q', hm', hu, hP', -⟩ := (rowFlips_row_false hj).1 g'
  obtain ⟨rfl, rfl⟩ := eq_of_append_eq hu (hP.trans hP'.symm)
  -- one of the two bits of the maximum lies outside the minimum
  suffices x = x' by rw [this]
  rcases Nat.lt_or_ge i j with hij | hij
  · have e := congrArg (fun l => l.getD i false) hm
    have e' := congrArg (fun l => l.getD i false) hm'
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hA, hP, hij] at e e'
    exact e.trans e'.symm
  · have e := congrArg (fun l => l.getD (i + 1) false) hm
    have e' := congrArg (fun l => l.getD (i + 1) false) hm'
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hA, hP,
      show ¬i + 1 < j by omega, show i + 1 - j = i - 1 - j + 2 by omega] at e e'
    exact e.trans e'.symm

/-- A maximum beside a minimum that share a strand are a straight strand. -/
theorem middle_zigzag {k j : ℕ} (hj : j + 1 ≤ k) {σ : ℕ → Bool} {t u : List Bool} :
    ((∃ m, RowFlips (row (k + 2) (true, j + 1)) σ t m ∧ RowFlips (row k (false, j)) σ m u) ↔
      t = u ∧ t.length = k) ∧
    ((∃ m, RowFlips (row (k + 2) (true, j)) σ t m ∧ RowFlips (row k (false, j + 1)) σ m u) ↔
      t = u ∧ t.length = k) := by
  simp only [rowFlips_row_true (show j + 1 + 2 ≤ k + 2 by omega),
    rowFlips_row_true (show j + 2 ≤ k + 2 by omega), rowFlips_row_false (show j ≤ k by omega),
    rowFlips_row_false hj]
  have split : ∀ t : List Bool, t.length = k → ∃ A c C, t = A ++ c :: C ∧ A.length = j ∧
      C.length + j + 1 = k := fun t ht => by
    obtain ⟨c, C, hC⟩ := List.exists_cons_of_length_pos (l := t.drop j) (by simp; omega)
    have hl := congrArg List.length hC
    simp at hl
    exact ⟨t.take j, c, C, by rw [← hC, List.take_append_drop], by simp; omega, by omega⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨A₂, y, C₂, rfl, rfl, hA₂, hC₂⟩, A, x, C, hm, rfl, hA, hC⟩
    obtain ⟨B, rfl, hB⟩ := exists_between (A := A) (C := [x, !x] ++ C) (A' := A₂)
      (C' := [y, !y] ++ C₂) (by simpa using hm.symm) (by omega)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (show B.length = 1 by simp at hA₂; omega)
    simp at hB
    obtain ⟨rfl, rfl, rfl⟩ := hB
    exact ⟨by simp, by simp; omega⟩
  · rintro ⟨rfl, ht⟩
    obtain ⟨A, c, C, rfl, hA, hC⟩ := split t ht
    exact ⟨A ++ [c] ++ [!c, c] ++ C, ⟨A ++ [c], !c, C, by simp, by simp, by simp [hA], by omega⟩,
      A, c, c :: C, by simp, by simp, hA, by simp; omega⟩
  · rintro ⟨_, ⟨A, x, C, rfl, rfl, hA, hC⟩, A₂, y, C₂, hm, rfl, hA₂, hC₂⟩
    obtain ⟨B, rfl, hB⟩ := exists_between (A := A) (C := [x, !x] ++ C) (A' := A₂)
      (C' := [y, !y] ++ C₂) (by simpa using hm) (by omega)
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (show B.length = 1 by simp at hA₂; omega)
    simp at hB
    obtain ⟨rfl, hy, rfl⟩ := hB
    exact ⟨by simp [← hy], by simp; omega⟩
  · rintro ⟨rfl, ht⟩
    obtain ⟨A, c, C, rfl, hA, hC⟩ := split t ht
    exact ⟨A ++ [c, !c] ++ c :: C, ⟨A, c, c :: C, rfl, rfl, hA, by simp; omega⟩,
      A ++ [c], !c, C, by simp, by simp, by simp [hA], by omega⟩

/-- The circles drawn by a flat word without ends. -/
def numCircles (w : List (Bool × ℕ)) : ℕ :=
  Fintype.card ((toPD (rows 0 w)).Circle fun _ => false)

/-- The bits of a sliced link diagram in a state are functions on the circles of that state. -/
theorem nonempty_below_equiv {R : List (List Elementary)} (hR : IsSliced R 0 0)
    (st : (toPD R).State) :
    Nonempty (Below R (stateBit st) [] ≃ ((toPD R).Circle st → Bool)) := by
  have htop : ∀ L, IsSmoothColouring R (stateBit st) L → ∃ L', L = [] :: L' := by
    intro L hL
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil
      (show L ≠ [] from fun e => by simpa [e] using hL.1)
    exact ⟨l, by rw [List.eq_nil_of_length_eq_zero (length_of_below hR ⟨l, hL⟩)]⟩
  refine ⟨(Equiv.mk (fun L => (⟨[] :: L.1, L.2⟩ : {L // IsSmoothColouring R (stateBit st) L}))
    (fun L => ⟨L.1.tail, by obtain ⟨l, hl⟩ := htop L.1 L.2; simpa [hl] using L.2⟩)
    (fun _ => rfl) (fun L => ?_)).trans (circleEquiv hR rfl)⟩
  obtain ⟨l, hl⟩ := htop L.1 L.2
  exact Subtype.ext (by simp [hl])

/-- The bits of a word of flat rows are those of the circles of the word. -/
theorem nat_card_below_rows {w : List (Bool × ℕ)} (hw : IsPath 0 w 0) :
    Nat.card (Below (rows 0 w) (fun _ => false) []) = 2 ^ numCircles w := by
  obtain ⟨e⟩ := nonempty_below_equiv (isSliced_rows hw) (fun _ => false)
  have hσ : stateBit (fun _ : (toPD (rows 0 w)).Crossing => false) = fun _ => false := by
    funext n; simp [stateBit]
  rw [hσ] at e
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, numCircles]

/-- Flat words whose bits correspond, up to `a` new choices, differ by `a` circles. -/
theorem numCircles_replace {A M M' C : List (Bool × ℕ)} {m n : ℕ} (hA : IsPath 0 A m)
    (hM : IsPath m M n) (hM' : IsPath m M' n) (hC : IsPath n C 0) (a : ℕ)
    (h : ∀ σ t, Nonempty (Below (rows m M ++ rows 0 A) σ t ≃
      (Fin a → Bool) × Below (rows m M' ++ rows 0 A) σ t)) :
    numCircles (A ++ (M ++ C)) = a + numCircles (A ++ (M' ++ C)) := by
  have hw : IsPath 0 (A ++ (M ++ C)) 0 :=
    isPath_append.2 ⟨m, hA, isPath_append.2 ⟨n, hM, hC⟩⟩
  have hw' : IsPath 0 (A ++ (M' ++ C)) 0 :=
    isPath_append.2 ⟨m, hA, isPath_append.2 ⟨n, hM', hC⟩⟩
  obtain ⟨e⟩ := nonempty_below_congr (P := rows n C) h (fun _ => false) []
  rw [← List.append_assoc, ← List.append_assoc, ← rows_append hM, ← rows_append hM',
    ← rows_append hA, ← rows_append hA] at e
  refine Nat.pow_right_injective le_rfl ?_
  dsimp only
  rw [pow_add, ← nat_card_below_rows hw, ← nat_card_below_rows hw', Nat.card_congr e,
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Middles that are unique and exist together give a bijection of the bits. -/
theorem nonempty_below_of_middle {k₁ k₂ l₁ l₂ : ℕ} {s₁ s₂ r₁ r₂ : Bool × ℕ}
    {X : List (List Elementary)} {σ : ℕ → Bool} {t : List Bool}
    (hs : ∀ b, Subsingleton {m // RowFlips (row k₁ s₁) σ t m ∧ RowFlips (row k₂ s₂) σ m b})
    (hr : ∀ b, Subsingleton {m // RowFlips (row l₁ r₁) σ t m ∧ RowFlips (row l₂ r₂) σ m b})
    (h : ∀ b, (∃ m, RowFlips (row k₁ s₁) σ t m ∧ RowFlips (row k₂ s₂) σ m b) ↔
      ∃ m, RowFlips (row l₁ r₁) σ t m ∧ RowFlips (row l₂ r₂) σ m b) :
    Nonempty (Below (row k₁ s₁ :: row k₂ s₂ :: X) σ t ≃
      Below (row l₁ r₁ :: row l₂ r₂ :: X) σ t) :=
  ⟨(belowTwo ..).trans <| (Equiv.sigmaCongrRight fun b => Equiv.prodCongr
    (@equivOfSubsingletonOfSubsingleton _ _ (hs b) (hr b)
      (fun m => (Classical.indefiniteDescription _ ((h b).1 ⟨m.1, m.2⟩)))
      fun m => (Classical.indefiniteDescription _ ((h b).2 ⟨m.1, m.2⟩)))
    (Equiv.refl _)).trans (belowTwo ..).symm⟩

/-- **Exchanging heights keeps the circles.** -/
theorem numCircles_exchange (A C : List (Bool × ℕ)) (i j : ℕ)
    (h : IsPath 0 (A ++ ([(true, i), (false, j)] ++ C)) 0) :
    (j ≤ i → numCircles (A ++ ([(false, j), (true, i + 2)] ++ C)) =
        numCircles (A ++ ([(true, i), (false, j)] ++ C))) ∧
      (i ≤ j → numCircles (A ++ ([(false, j + 2), (true, i)] ++ C)) =
        numCircles (A ++ ([(true, i), (false, j)] ++ C))) := by
  simp only [List.cons_append, List.nil_append, isPath_append, IsPath] at h
  obtain ⟨k, hA, hi, hj, hC⟩ := h
  have key : ∀ p q, p ≤ k → q ≤ k → p ≠ q →
      (∀ σ t b, (∃ m, RowFlips (row (k + 2) (true, q)) σ t m ∧
          RowFlips (row k (false, p)) σ m b) ↔
        ∃ m, RowFlips (row (k - 2) (false, j)) σ t m ∧ RowFlips (row k (true, i)) σ m b) →
      numCircles (A ++ ([(false, p), (true, q)] ++ C)) =
        numCircles (A ++ ([(true, i), (false, j)] ++ C)) := fun p q hp hq hpq hiff => by
    refine (numCircles_replace hA (n := k) ?_ ?_ ?_ 0 fun σ t => ?_).trans (Nat.zero_add _)
    · simp [IsPath]; omega
    · simp [IsPath]; omega
    · rwa [show k - 2 + 2 = k by omega] at hC
    · obtain ⟨e⟩ := nonempty_below_of_middle (X := rows 0 A) (σ := σ) (t := t)
        (fun b => ⟨fun m m' => Subtype.ext
          (middle_unique_true (fun e => hpq e.symm) hq hp m.2.1 m.2.2 m'.2.1 m'.2.2)⟩)
        (fun b => ⟨fun m m' => Subtype.ext (middle_unique_false (by omega) m.2.1 m'.2.1)⟩)
        (hiff σ t)
      exact ⟨(by simpa [rows] using e.trans (Equiv.uniqueProd _ (Fin 0 → Bool)).symm)⟩
  exact ⟨fun hji => key j (i + 2) (by omega) (by omega) (by omega) fun σ t b =>
      (middle_exchange hi (by omega)).1 hji,
    fun hij => key (j + 2) i (by omega) (by omega) (by omega) fun σ t b =>
      (middle_exchange hi (by omega)).2 hij⟩

/-- A pair of rows that acts as straight strands with `a` choices. -/
theorem numCircles_remove {A C : List (Bool × ℕ)} {k p q a : ℕ} (hA : IsPath 0 A k)
    (hC : IsPath k C 0) (hp : p ≤ k) (hq : q ≤ k)
    (h : ∀ σ t b, Nonempty ({m // RowFlips (row (k + 2) (true, q)) σ t m ∧
      RowFlips (row k (false, p)) σ m b} ≃ (Fin a → Bool) × PLift (t = b ∧ t.length = k))) :
    numCircles (A ++ ([(false, p), (true, q)] ++ C)) = a + numCircles (A ++ C) := by
  refine numCircles_replace (M' := []) hA ?_ rfl hC a fun σ t => ?_
  · simp [IsPath]; omega
  let e : (Σ b : List Bool, ((Fin a → Bool) × PLift (t = b ∧ t.length = k)) ×
      Below (rows 0 A) σ b) ≃ (Fin a → Bool) × Below (rows 0 A) σ t :=
    { toFun := fun ⟨_, ⟨f, ⟨hb, _⟩⟩, L⟩ => (f, ⟨L.1, hb.symm ▸ L.2⟩)
      invFun := fun y => ⟨t, (y.1, ⟨rfl, length_of_below (isSliced_rows hA) y.2⟩), y.2⟩
      left_inv := fun ⟨b, ⟨f, ⟨hb, hl⟩⟩, L⟩ => by subst hb; rfl
      right_inv := fun _ => rfl }
  have e' := (belowTwo (k + 2) k (true, q) (false, p) (rows 0 A) σ t).trans
    ((Equiv.sigmaCongrRight fun b => Equiv.prodCongr (h σ t b).some (Equiv.refl _)).trans e)
  exact ⟨by simpa [rows] using e'⟩

/-- **Zigzags keep the circles.** -/
theorem numCircles_zigzag (A C : List (Bool × ℕ)) (j : ℕ) :
    (IsPath 0 (A ++ ([(false, j), (true, j + 1)] ++ C)) 0 →
        numCircles (A ++ ([(false, j), (true, j + 1)] ++ C)) = numCircles (A ++ C)) ∧
      (IsPath 0 (A ++ ([(false, j + 1), (true, j)] ++ C)) 0 →
        numCircles (A ++ ([(false, j + 1), (true, j)] ++ C)) = numCircles (A ++ C)) := by
  have key : ∀ {k p q}, p ≤ k → q ≤ k → p ≠ q →
      (∀ σ t b, (∃ m, RowFlips (row (k + 2) (true, q)) σ t m ∧
          RowFlips (row k (false, p)) σ m b) ↔ t = b ∧ t.length = k) →
      IsPath 0 A k → IsPath k C 0 →
      numCircles (A ++ ([(false, p), (true, q)] ++ C)) = numCircles (A ++ C) :=
    fun {k p q} hp hq hpq hiff hA hC =>
      (numCircles_remove (a := 0) hA hC hp hq fun σ t b =>
        ⟨(@equivOfSubsingletonOfSubsingleton _ (PLift (t = b ∧ t.length = k))
          ⟨fun m m' => Subtype.ext
            (middle_unique_true (fun e => hpq e.symm) hq hp m.2.1 m.2.2 m'.2.1 m'.2.2)⟩ _
          (fun m => ⟨(hiff σ t b).1 ⟨m.1, m.2⟩⟩)
          fun h => Classical.indefiniteDescription _ ((hiff σ t b).2 h.down)).trans
            (Equiv.uniqueProd _ (Fin 0 → Bool)).symm⟩).trans (Nat.zero_add _)
  constructor <;> intro h <;>
    simp only [List.cons_append, List.nil_append, isPath_append, IsPath] at h <;>
    obtain ⟨k, hA, h₁, h₂, hC⟩ := h <;> rw [show k + 2 - 2 = k by omega] at hC
  · exact key h₁ (by omega) (by omega) (fun σ t b => (middle_zigzag (by omega)).1) hA hC
  · exact key h₁ (by omega) (by omega) (fun σ t b => (middle_zigzag (by omega)).2) hA hC

/-- **A bubble is one more circle.** -/
theorem numCircles_circle (A C : List (Bool × ℕ)) (j : ℕ)
    (h : IsPath 0 (A ++ ([(false, j), (true, j)] ++ C)) 0) :
    numCircles (A ++ ([(false, j), (true, j)] ++ C)) = numCircles (A ++ C) + 1 := by
  simp only [List.cons_append, List.nil_append, isPath_append, IsPath] at h
  obtain ⟨k, hA, hj, -, hC⟩ := h
  rw [show k + 2 - 2 = k by omega] at hC
  refine (numCircles_remove (a := 1) hA hC hj hj fun σ t b => ?_).trans (Nat.add_comm _ _)
  have hiff : ∀ m, RowFlips (row (k + 2) (true, j)) σ t m ∧ RowFlips (row k (false, j)) σ m b ↔
      (t = b ∧ t.length = k) ∧
        ∃ x : Bool, m = t.take j ++ [x, !x] ++ t.drop j := by
    intro m
    rw [rowFlips_row_true (by omega), rowFlips_row_false hj]
    constructor
    · rintro ⟨⟨P, x, Q, rfl, rfl, hP, hQ⟩, P', x', Q', hm, rfl, hP', hQ'⟩
      rw [List.append_assoc, List.append_assoc] at hm
      obtain ⟨rfl, hm⟩ := eq_of_append_eq hm (hP.trans hP'.symm)
      simp at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨⟨rfl, by simp; omega⟩, x, by simp [← hP]⟩
    · rintro ⟨⟨rfl, hl⟩, x, rfl⟩
      exact ⟨⟨t.take j, x, t.drop j, (List.take_append_drop j t).symm, rfl, by simp; omega,
          by simp; omega⟩,
        t.take j, x, t.drop j, rfl, (List.take_append_drop j t).symm, by simp; omega,
          by simp; omega⟩
  exact ⟨{
    toFun := fun m => (fun _ => m.1.getD j false, ⟨((hiff _).1 m.2).1⟩)
    invFun := fun y => ⟨t.take j ++ [y.1 0, !y.1 0] ++ t.drop j, (hiff _).2 ⟨y.2.down, _, rfl⟩⟩
    left_inv := fun m => by
      obtain ⟨⟨-, hl⟩, x, hx⟩ := (hiff _).1 m.2
      apply Subtype.ext
      simp [hx, List.getD_eq_getElem?_getD, show j ≤ t.length by omega]
    right_inv := fun y => by
      have := y.2.down.2
      refine Prod.ext (funext fun i => ?_) rfl
      simp [Fin.fin_one_eq_zero i, List.getD_eq_getElem?_getD, show j ≤ t.length by omega] }⟩

/-- The empty word has no circles. -/
theorem numCircles_nil : numCircles [] = 0 := by
  have h := nat_card_below_rows (w := []) rfl
  have : Subsingleton (Below (rows 0 []) (fun _ => false) []) :=
    ⟨fun L L' => Subtype.ext (by
      have e := isSmoothColouring_nil.1 L.2
      have e' := isSmoothColouring_nil.1 L'.2
      simp_all)⟩
  have h1 : Nat.card (Below (rows 0 []) (fun _ => false) []) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 this
  rw [h] at h1
  exact Nat.pow_right_injective le_rfl
    (le_antisymm h1 (Nat.one_le_pow _ _ (by omega)) : (2 : ℕ) ^ numCircles [] = 2 ^ 0)

end Diagram.FlatWord
