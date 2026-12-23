/-
Two q-tangle diagrams always stand side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Through

/-!
# A diagram beside another

Between the two parts the strands of the bottom line of the first run straight down and those of
the top line of the second straight up; so each component of a part becomes one of the whole.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_isBeside`.
* `FiniteTypeFoundations.QTangleDecomposition.IsBeside.mem_walk_inl`, `mem_walk_inr`: the points of a
  component of the whole.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich Diagram

namespace QTangleDecomposition

variable {X Y Z : Type}

/-! ### Facts about one diagram -/

/-- The row of a level fits the cuts above and below it. -/
theorem level_fits (A : QTangleDecomposition Z) {j : ℕ} (hj : j < A.levels.length) :
    Sliced.orientedRow A.levels[j].shape.row ((QTangle.dirs A.top A.levels).getD j [])
        ((QTangle.dirs A.top A.levels).getD (j + 1) []) = true ∧
      simpleEnds A.levels[j].shape.row true =
        ((QTangle.dirs A.top A.levels).getD j []).length ∧
      simpleEnds A.levels[j].shape.row false =
        ((QTangle.dirs A.top A.levels).getD (j + 1) []).length := by
  have h : (A.top :: A.levels.map Level.bottom)[j]? = some A.levels[j].top := by
    rw [← A.joins, List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  have e1 : (QTangle.dirs A.top A.levels).getD j [] = Level.signList A.levels[j].top := by
    simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
      Option.getD_some]
  have e2 : (QTangle.dirs A.top A.levels).getD (j + 1) [] = Level.signList A.levels[j].bottom := by
    simp [QTangle.dirs, hj]
  rw [e1, e2, Level.Shape.simpleEnds_row.1, Level.Shape.simpleEnds_row.2, length_signList,
    length_signList, A.levels[j].unsigned_top, A.levels[j].unsigned_bottom]
  exact ⟨A.levels[j].oriented, rfl, rfl⟩

/-- The successor of a point is a point, entered in the direction of the strand. -/
theorem next?_spec (A : QTangleDecomposition Z) {s s' : ℕ × ℕ}
    (hs : s ∈ QTangle.points A.top A.levels)
    (h : QTangle.next? A.top A.levels s = some s') :
    s' ∈ QTangle.points A.top A.levels ∧
      (A.isUp s' = true → s'.1 < A.levels.length) ∧ (A.isUp s' = false → 0 < s'.1) := by
  obtain ⟨j, i⟩ := s
  rw [mem_points_iff] at hs
  unfold QTangle.next? at h
  have key : ∀ (k : ℕ) (hk : k < A.levels.length) (side : Bool),
      i < simpleEnds A.levels[k].shape.row side →
      endDir ((QTangle.dirs A.top A.levels).getD k [])
        ((QTangle.dirs A.top A.levels).getD (k + 1) []) (side, i) = !side →
      s' = QTangle.exitPoint k (simpleThrough ((QTangle.rows A.levels).getD k []) (side, i)) →
      s' ∈ QTangle.points A.top A.levels ∧
        (A.isUp s' = true → s'.1 < A.levels.length) ∧ (A.isUp s' = false → 0 < s'.1) := by
    intro k hk side hi hd he
    obtain ⟨ho, ht, hb⟩ := A.level_fits hk
    have hrow : (QTangle.rows A.levels).getD k [] = A.levels[k].shape.row := by
      simp [QTangle.rows, hk]
    rw [hrow] at he
    have hlt := simpleThrough_snd_lt (s := A.levels[k].shape.row) (x := (side, i)) hi
    have hdir := dir_simpleThrough ho (x := (side, i)) hi
    rw [hd] at hdir
    generalize simpleThrough A.levels[k].shape.row (side, i) = e at he hlt hdir
    obtain ⟨c, p⟩ := e
    subst he
    cases c
    · simp only [QTangle.exitPoint, Bool.false_eq_true, if_false, mem_points_iff, endDir]
        at hlt hdir ⊢
      refine ⟨⟨hk, by omega⟩, fun hu => ?_, fun _ => Nat.succ_pos _⟩
      rw [QTangleDecomposition.isUp, QTangle.isUp, hdir] at hu
      cases side <;> simp at hu
    · simp only [QTangle.exitPoint, if_true, mem_points_iff, endDir] at hlt hdir ⊢
      refine ⟨⟨hk.le, by omega⟩, fun _ => hk, fun hu => ?_⟩
      rw [QTangleDecomposition.isUp, QTangle.isUp, hdir] at hu
      cases side <;> simp at hu
  rcases hu : QTangle.isUp A.top A.levels (j, i) with _ | _
  · simp only [hu, Bool.false_eq_true, if_false] at h
    split_ifs at h with hj
    obtain ⟨-, ht, -⟩ := A.level_fits hj
    exact key j hj true (by rw [ht]; exact hs.2) hu (Option.some.inj h).symm
  · simp only [hu, if_true] at h
    split_ifs at h with hj
    obtain ⟨-, -, hb⟩ := A.level_fits (show j - 1 < A.levels.length by omega)
    refine key (j - 1) (by omega) false ?_ ?_ (Option.some.inj h).symm
    · rw [hb, show j - 1 + 1 = j by omega]
      exact hs.2
    · simp only [endDir, Bool.false_eq_true, if_false, show j - 1 + 1 = j by omega]
      exact hu

/-- A list is the path of a partial successor map that stops at its end. -/
theorem map_eq_tail_iff {f : ℕ × ℕ → Option (ℕ × ℕ)} : ∀ {l : List (ℕ × ℕ)} (hl : l ≠ []),
    l.map f = l.tail.map some ++ [none] ↔
      l.IsChain (fun p q => f p = some q) ∧ f (l.getLast hl) = none
  | [p], _ => by simp
  | p :: q :: l, _ => by
    rw [List.isChain_cons_cons, List.getLast_cons (List.cons_ne_nil _ _), and_assoc,
      ← map_eq_tail_iff (l := q :: l) (List.cons_ne_nil _ _)]
    simp

/-- Every point of a component but the first of an arc follows another. -/
theorem exists_prev (A : QTangleDecomposition Z) {x : Z} {s : ℕ × ℕ} (hs : s ∈ A.walk x) :
    (∃ p ∈ A.walk x, QTangle.next? A.top A.levels p = some s) ∨
      (A.closed x = false ∧ (A.walk x).headD (0, 0) = s) := by
  cases hc : A.closed x with
  | true =>
    left
    have : some s ∈ (A.walk x).map (QTangle.next? A.top A.levels) := by
      rw [A.walk_circle x hc]
      exact List.mem_map_of_mem (List.mem_rotate.mpr hs)
    obtain ⟨p, hp, he⟩ := List.mem_map.mp this
    exact ⟨p, hp, he⟩
  | false =>
    have h := (A.walk_arc x hc).2
    rcases hw : A.walk x with _ | ⟨a, l⟩
    · exact absurd hw (A.walk_ne_nil x)
    rw [hw] at hs h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Or.inr ⟨rfl, rfl⟩
    · left
      have : some s ∈ (a :: l).map (QTangle.next? A.top A.levels) := by
        rw [h]
        exact List.mem_append_left _ (List.mem_map_of_mem hs)
      obtain ⟨p, hp, he⟩ := List.mem_map.mp this
      exact ⟨p, hp, he⟩

/-- A point without successor is the end of an arc. -/
theorem eq_last_of_next?_none (A : QTangleDecomposition Z) {x : Z} {s : ℕ × ℕ} (hs : s ∈ A.walk x)
    (h : QTangle.next? A.top A.levels s = none) :
    A.closed x = false ∧ (A.walk x).getLastD (0, 0) = s := by
  have hm : (none : Option (ℕ × ℕ)) ∈ (A.walk x).map (QTangle.next? A.top A.levels) :=
    h ▸ List.mem_map_of_mem hs
  cases hc : A.closed x with
  | true =>
    rw [A.walk_circle x hc] at hm
    simp at hm
  | false =>
    refine ⟨rfl, ?_⟩
    obtain ⟨hch, -⟩ := (map_eq_tail_iff (A.walk_ne_nil x)).mp (A.walk_arc x hc).2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (A.walk_ne_nil x),
      Option.getD_some, List.getLast_eq_getElem]
    have hlast : ¬ k + 1 < (A.walk x).length := fun hlt => by
      rw [List.isChain_iff_getElem.mp hch k hlt] at h
      exact absurd h (Option.some_ne_none _)
    congr 1
    omega

/-- On the top line the strands directed downwards begin, those directed upwards end. -/
theorem top_mem_walk (A : QTangleDecomposition Z) {x : Z} {i : ℕ} (hs : (0, i) ∈ A.walk x) :
    A.closed x = false ∧
      if A.isUp (0, i) then (A.walk x).getLastD (0, 0) = (0, i)
      else (A.walk x).headD (0, 0) = (0, i) := by
  cases hu : A.isUp (0, i) with
  | true =>
    exact A.eq_last_of_next?_none hs
      (by simp [QTangle.next?, show QTangle.isUp A.top A.levels (0, i) = true from hu])
  | false =>
    rcases A.exists_prev hs with ⟨p, hp, he⟩ | h
    · exact absurd ((A.next?_spec ((A.walk_nodup x).2 p hp) he).2.2 hu) (Nat.lt_irrefl _)
    · exact h

/-- On the bottom line the strands directed upwards begin, those directed downwards end. -/
theorem bottom_mem_walk (A : QTangleDecomposition Z) {x : Z} {i : ℕ}
    (hs : (A.levels.length, i) ∈ A.walk x) :
    A.closed x = false ∧
      if A.isUp (A.levels.length, i) then (A.walk x).headD (0, 0) = (A.levels.length, i)
      else (A.walk x).getLastD (0, 0) = (A.levels.length, i) := by
  cases hu : A.isUp (A.levels.length, i) with
  | true =>
    rcases A.exists_prev hs with ⟨p, hp, he⟩ | h
    · exact absurd ((A.next?_spec ((A.walk_nodup x).2 p hp) he).2.1 hu) (Nat.lt_irrefl _)
    · exact h
  | false =>
    exact A.eq_last_of_next?_none hs
      (by simp [QTangle.next?,
        show QTangle.isUp A.top A.levels (A.levels.length, i) = false from hu])

theorem isUp_head (A : QTangleDecomposition Z) (x : Z) :
    A.isUp ((A.walk x).headD (0, 0)) = !(A.entryPlace x).1 := by
  simp [entryPlace]

theorem isUp_last (A : QTangleDecomposition Z) (x : Z) :
    A.isUp ((A.walk x).getLastD (0, 0)) = (A.exitPlace x).1 := rfl

/-! ### Two diagrams -/

variable (A : QTangleDecomposition X) (B : QTangleDecomposition Y)

/-- The number of points of `A` on a cut of the picture of `A` beside another diagram. -/
def offset (j : ℕ) : ℕ :=
  ((QTangle.dirs A.top A.levels).getD (min j A.levels.length) []).length

theorem offset_of_ge {j : ℕ} (hj : A.levels.length ≤ j) :
    A.offset j = (Level.signList A.bottom).length := by
  simp only [offset, Nat.min_eq_right hj, QTangle.dirs, List.getD_eq_getElem?_getD,
    List.getElem?_map, getElem?_cuts_length, Option.map_some, Option.getD_some]

theorem besideShift_eq (s : ℕ × ℕ) :
    besideShift A s = (A.levels.length + s.1, A.offset (A.levels.length + s.1) + s.2) := by
  rw [offset_of_ge A (Nat.le_add_right _ _)]
  rfl

/-- A cut of two diagrams side by side carries a cut of each. -/
theorem dirs_besideLevels {j : ℕ} (hj : j ≤ A.levels.length + B.levels.length) :
    (QTangle.dirs (A.top * B.top) (besideLevels A B)).getD j [] =
      (QTangle.dirs A.top A.levels).getD (min j A.levels.length) [] ++
        (QTangle.dirs B.top B.levels).getD (j - A.levels.length) [] := by
  rcases Nat.le_total j A.levels.length with h | h
  · rw [dirs_besideLevels_left A B h, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [dirs_besideLevels_right A B (by omega), Nat.min_eq_right h, Nat.add_sub_cancel_left]
    congr 1
    simp only [QTangle.dirs, List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_cuts_length,
      Option.map_some, Option.getD_some]

theorem length_besideLevels :
    (besideLevels A B).length = A.levels.length + B.levels.length := by
  simp [besideLevels]

theorem mem_points_besideLevels {s : ℕ × ℕ} :
    s ∈ QTangle.points (A.top * B.top) (besideLevels A B) ↔
      s.1 ≤ A.levels.length + B.levels.length ∧
        ((s.2 < A.offset s.1 ∧ (min s.1 A.levels.length, s.2) ∈ QTangle.points A.top A.levels) ∨
          (A.offset s.1 ≤ s.2 ∧
            (s.1 - A.levels.length, s.2 - A.offset s.1) ∈ QTangle.points B.top B.levels)) := by
  rw [mem_points_iff, length_besideLevels, mem_points_iff, mem_points_iff]
  refine and_congr_right fun hj => ?_
  rw [dirs_besideLevels A B hj, List.length_append]
  simp only [offset]
  omega

theorem isUp_besideLevels_left {j i : ℕ} (hj : j ≤ A.levels.length + B.levels.length)
    (hi : i < A.offset j) :
    QTangle.isUp (A.top * B.top) (besideLevels A B) (j, i) =
      A.isUp (min j A.levels.length, i) := by
  unfold QTangleDecomposition.isUp QTangle.isUp
  rw [dirs_besideLevels A B hj, List.getD_append _ _ _ _ hi]

theorem isUp_besideLevels_right {j i : ℕ} (hj : j ≤ A.levels.length + B.levels.length) :
    QTangle.isUp (A.top * B.top) (besideLevels A B) (j, A.offset j + i) =
      B.isUp (j - A.levels.length, i) := by
  unfold QTangleDecomposition.isUp QTangle.isUp offset
  dsimp only
  rw [dirs_besideLevels A B hj, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- The rows of two diagrams side by side are padded rows of the two. -/
theorem rows_besideLevels {j : ℕ} :
    (∀ hj : j < A.levels.length, ∃ l, (QTangle.rows (besideLevels A B)).getD j [] = l.row ∧
      Level.Shape.IsPadding 0 (Level.signList B.top).length A.levels[j].shape l) ∧
    ∀ hj : j < B.levels.length,
      ∃ l, (QTangle.rows (besideLevels A B)).getD (A.levels.length + j) [] = l.row ∧
        Level.Shape.IsPadding (Level.signList A.bottom).length 0 B.levels[j].shape l := by
  constructor <;> intro hj
  · exact ⟨_, by simp [QTangle.rows, besideLevels, List.getD_eq_getElem?_getD,
      List.getElem?_append_left, hj], (Level.onRight_spec B.top A.levels[j]).2.2⟩
  · exact ⟨_, by simp [QTangle.rows, besideLevels, List.getD_eq_getElem?_getD,
      hj], (Level.onLeft_spec A.bottom B.levels[j]).2.2⟩

/-- The successor in two diagrams side by side. -/
theorem next?_besideLevels_left {s s' : ℕ × ℕ} (hs : s ∈ QTangle.points A.top A.levels)
    (h : QTangle.next? A.top A.levels s = some s') :
    QTangle.next? (A.top * B.top) (besideLevels A B) s = some s' := by
  obtain ⟨j, i⟩ := s
  rw [mem_points_iff] at hs
  have hup := isUp_besideLevels_left A B (j := j) (i := i) (by simp only at hs; omega)
    (by simp only [offset, Nat.min_eq_left hs.1]; exact hs.2)
  rw [Nat.min_eq_left hs.1] at hup
  have step : ∀ (k : ℕ) (hk : k < A.levels.length) (side : Bool),
      i < simpleEnds A.levels[k].shape.row side →
      simpleThrough ((QTangle.rows (besideLevels A B)).getD k []) (side, i) =
        simpleThrough ((QTangle.rows A.levels).getD k []) (side, i) := by
    intro k hk side hi
    obtain ⟨l, hl, hpad⟩ := (rows_besideLevels A B).1 hk
    have := hpad.simpleThrough_middle hi
    simp only [Nat.zero_add] at this
    rw [hl, this]
    simp [QTangle.rows, hk]
  unfold QTangle.next? at h ⊢
  unfold QTangleDecomposition.isUp at hup
  rw [hup]
  split_ifs at h ⊢ with hu h0 <;> simp only at * <;>
    first
      | (obtain ⟨-, -, hb⟩ := A.level_fits (show j - 1 < A.levels.length by omega)
         rw [step (j - 1) (by omega) false (by rw [hb, show j - 1 + 1 = j by omega]; exact hs.2)]
         exact h)
      | (obtain ⟨-, ht, -⟩ := A.level_fits (show j < A.levels.length by omega)
         rw [step j (by omega) true (by rw [ht]; exact hs.2)]
         exact h)
      | (rw [length_besideLevels] at *; omega)

theorem next?_besideLevels_right {s s' : ℕ × ℕ} (hs : s ∈ QTangle.points B.top B.levels)
    (h : QTangle.next? B.top B.levels s = some s') :
    QTangle.next? (A.top * B.top) (besideLevels A B) (besideShift A s) =
      some (besideShift A s') := by
  obtain ⟨j, i⟩ := s
  rw [mem_points_iff] at hs
  have hup : QTangle.isUp (A.top * B.top) (besideLevels A B) (besideShift A (j, i)) =
      B.isUp (j, i) := by
    rw [besideShift_eq, isUp_besideLevels_right A B (by simp only at hs ⊢; omega),
      Nat.add_sub_cancel_left]
  have step : ∀ (k : ℕ) (hk : k < B.levels.length) (side : Bool),
      i < simpleEnds B.levels[k].shape.row side →
      QTangle.exitPoint (A.levels.length + k)
          (simpleThrough ((QTangle.rows (besideLevels A B)).getD (A.levels.length + k) [])
            (side, (Level.signList A.bottom).length + i)) =
        besideShift A (QTangle.exitPoint k
          (simpleThrough ((QTangle.rows B.levels).getD k []) (side, i))) := by
    intro k hk side hi
    obtain ⟨l, hl, hpad⟩ := (rows_besideLevels A B).2 hk
    rw [hl, hpad.simpleThrough_middle hi,
      show (QTangle.rows B.levels).getD k [] = B.levels[k].shape.row by simp [QTangle.rows, hk]]
    generalize simpleThrough B.levels[k].shape.row (side, i) = e
    obtain ⟨c, p⟩ := e
    cases c <;> simp [QTangle.exitPoint, besideShift, Nat.add_assoc]
  unfold QTangle.next? at h ⊢
  unfold QTangleDecomposition.isUp at hup
  rw [hup]
  simp only [besideShift, length_besideLevels] at *
  cases hu : QTangle.isUp B.top B.levels (j, i) with
  | true =>
    simp only [hu, ↓reduceIte] at h ⊢
    split_ifs at h with h0
    obtain ⟨-, -, hb⟩ := B.level_fits (show j - 1 < B.levels.length by omega)
    refine (if_neg (show ¬A.levels.length + j = 0 by omega)).trans ?_
    rw [show A.levels.length + j - 1 = A.levels.length + (j - 1) by omega,
      step (j - 1) (by omega) false (by rw [hb, show j - 1 + 1 = j by omega]; exact hs.2),
      ← Option.some.inj h]
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split_ifs at h with hl
    obtain ⟨-, ht, -⟩ := B.level_fits hl
    split_ifs with h1
    · rw [step j hl true (by rw [ht]; exact hs.2), ← Option.some.inj h]
    · omega

/-- A strand of the bottom line of `A` runs straight below it. -/
theorem next?_besideLevels_below {i t : ℕ} (hi : i < (Level.signList A.bottom).length)
    (ht : t < B.levels.length) :
    (A.isUp (A.levels.length, i) = false →
      QTangle.next? (A.top * B.top) (besideLevels A B) (A.levels.length + t, i) =
        some (A.levels.length + t + 1, i)) ∧
    (A.isUp (A.levels.length, i) = true →
      QTangle.next? (A.top * B.top) (besideLevels A B) (A.levels.length + t + 1, i) =
        some (A.levels.length + t, i)) := by
  have hoff : ∀ j, A.levels.length ≤ j → i < A.offset j := fun j hj => by
    rw [offset_of_ge A hj]; exact hi
  obtain ⟨l, hl, hpad⟩ := (rows_besideLevels A B).2 ht
  constructor <;> intro hu <;> unfold QTangle.next?
  · rw [isUp_besideLevels_left A B (by omega) (hoff _ (by omega)),
      Nat.min_eq_right (by omega), hu, if_neg Bool.false_ne_true,
      if_pos (by rw [length_besideLevels]; omega)]
    simp only
    rw [hl, (hpad.simpleThrough_outside (side := true)).1 hi]
    rfl
  · rw [isUp_besideLevels_left A B (by omega) (hoff _ (by omega)),
      Nat.min_eq_right (by omega), hu, if_pos rfl, if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [hl, (hpad.simpleThrough_outside (side := false)).1 hi]
    rfl

/-- A strand of the top line of `B` runs straight above it. -/
theorem next?_besideLevels_above {i t : ℕ} (hi : i < (Level.signList B.top).length)
    (ht : t < A.levels.length) :
    (B.isUp (0, i) = false →
      QTangle.next? (A.top * B.top) (besideLevels A B) (t, A.offset t + i) =
        some (t + 1, A.offset (t + 1) + i)) ∧
    (B.isUp (0, i) = true →
      QTangle.next? (A.top * B.top) (besideLevels A B) (t + 1, A.offset (t + 1) + i) =
        some (t, A.offset t + i)) := by
  obtain ⟨-, h1, h2⟩ := A.level_fits ht
  obtain ⟨l, hl, hpad⟩ := (rows_besideLevels A B).1 ht
  have o1 : simpleEnds A.levels[t].shape.row true = A.offset t := by
    rw [h1, offset, Nat.min_eq_left ht.le]
  have o2 : simpleEnds A.levels[t].shape.row false = A.offset (t + 1) := by
    rw [h2, offset, Nat.min_eq_left ht]
  constructor <;> intro hu <;> unfold QTangle.next?
  · rw [isUp_besideLevels_right A B (by omega), Nat.sub_eq_zero_of_le ht.le, hu,
      if_neg Bool.false_ne_true, if_pos (by rw [length_besideLevels]; omega)]
    simp only
    have := (hpad.simpleThrough_outside (side := true) (a := i)).2 hi
    simp only [Nat.zero_add, o1, Bool.not_true, o2] at this
    rw [hl, this]
    rfl
  · rw [isUp_besideLevels_right A B (by omega), Nat.sub_eq_zero_of_le ht, hu, if_pos rfl,
      if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    have := (hpad.simpleThrough_outside (side := false) (a := i)).2 hi
    simp only [Nat.zero_add, o2, Bool.not_false, o1] at this
    rw [hl, this]
    rfl

/-- The straight stretches before a component of the first part. -/
def leadLeft (x : X) : List (ℕ × ℕ) :=
  if A.closed x = false ∧ (A.entryPlace x).1 = false then
    (List.range B.levels.length).map fun t =>
      (A.levels.length + B.levels.length - t, (A.entryPlace x).2)
  else []

/-- The straight stretches after a component of the first part. -/
def trailLeft (x : X) : List (ℕ × ℕ) :=
  if A.closed x = false ∧ (A.exitPlace x).1 = false then
    (List.range B.levels.length).map fun t => (A.levels.length + 1 + t, (A.exitPlace x).2)
  else []

/-- The straight stretches before a component of the second part. -/
def leadRight (y : Y) : List (ℕ × ℕ) :=
  if B.closed y = false ∧ (B.entryPlace y).1 = true then
    (List.range A.levels.length).map fun t => (t, A.offset t + (B.entryPlace y).2)
  else []

/-- The straight stretches after a component of the second part. -/
def trailRight (y : Y) : List (ℕ × ℕ) :=
  if B.closed y = false ∧ (B.exitPlace y).1 = true then
    (List.range A.levels.length).map fun t =>
      (A.levels.length - 1 - t, A.offset (A.levels.length - 1 - t) + (B.exitPlace y).2)
  else []

/-- The components of two diagrams side by side. -/
def besideWalk : X ⊕ Y → List (ℕ × ℕ) :=
  Sum.elim (fun x => leadLeft A B x ++ A.walk x ++ trailLeft A B x)
    fun y => leadRight A B y ++ (B.walk y).map (besideShift A) ++ trailRight A B y

theorem bottom_lt {x : X} {i : ℕ} (hs : (A.levels.length, i) ∈ A.walk x) :
    i < (Level.signList A.bottom).length := by
  have := (mem_points_iff.mp ((A.walk_nodup x).2 _ hs)).2
  rw [← offset_of_ge A le_rfl, offset, Nat.min_self]
  exact this

theorem entry_bottom {x : X} (hc : A.closed x = false) (he : (A.entryPlace x).1 = false) :
    (A.walk x).headD (0, 0) = (A.levels.length, (A.entryPlace x).2) ∧
      (A.levels.length, (A.entryPlace x).2) ∈ A.walk x ∧
      A.isUp (A.levels.length, (A.entryPlace x).2) = true := by
  have h := A.head_eq_of_entryPlace hc
  rw [he, if_neg Bool.false_ne_true] at h
  exact ⟨h, h ▸ A.walk_head_mem x, by rw [← h, isUp_head, he]; rfl⟩

theorem exit_bottom {x : X} (hc : A.closed x = false) (he : (A.exitPlace x).1 = false) :
    (A.walk x).getLastD (0, 0) = (A.levels.length, (A.exitPlace x).2) ∧
      (A.levels.length, (A.exitPlace x).2) ∈ A.walk x ∧
      A.isUp (A.levels.length, (A.exitPlace x).2) = false := by
  have h := A.last_eq_of_exitPlace hc
  rw [he, if_neg Bool.false_ne_true] at h
  exact ⟨h, h ▸ A.walk_last_mem x, by rw [← h, isUp_last, he]⟩

theorem entry_top {y : Y} (hc : B.closed y = false) (he : (B.entryPlace y).1 = true) :
    (B.walk y).headD (0, 0) = (0, (B.entryPlace y).2) ∧ (0, (B.entryPlace y).2) ∈ B.walk y ∧
      B.isUp (0, (B.entryPlace y).2) = false := by
  have h := B.head_eq_of_entryPlace hc
  rw [he, if_pos rfl] at h
  exact ⟨h, h ▸ B.walk_head_mem y, by rw [← h, isUp_head, he]; rfl⟩

theorem exit_top {y : Y} (hc : B.closed y = false) (he : (B.exitPlace y).1 = true) :
    (B.walk y).getLastD (0, 0) = (0, (B.exitPlace y).2) ∧ (0, (B.exitPlace y).2) ∈ B.walk y ∧
      B.isUp (0, (B.exitPlace y).2) = true := by
  have h := B.last_eq_of_exitPlace hc
  rw [he, if_pos rfl] at h
  exact ⟨h, h ▸ B.walk_last_mem y, by rw [← h, isUp_last, he]⟩

theorem top_lt {y : Y} {i : ℕ} (hs : (0, i) ∈ B.walk y) :
    i < (Level.signList B.top).length :=
  (mem_points_iff.mp ((B.walk_nodup y).2 _ hs)).2

/-- The points of a component of the first part. -/
theorem mem_besideWalk_inl {x : X} {s : ℕ × ℕ} :
    s ∈ besideWalk A B (.inl x) ↔ s.1 ≤ A.levels.length + B.levels.length ∧
      s.2 < A.offset s.1 ∧ (min s.1 A.levels.length, s.2) ∈ A.walk x := by
  simp only [besideWalk, Sum.elim_inl, List.mem_append, leadLeft, trailLeft]
  constructor
  · rintro ((h | h) | h)
    · split_ifs at h with hc
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        rw [List.mem_range] at ht
        obtain ⟨-, hm, -⟩ := entry_bottom A hc.1 hc.2
        refine ⟨by simp only; omega, ?_, ?_⟩
        · rw [offset_of_ge A (by simp only; omega)]
          exact bottom_lt A hm
        · rwa [Nat.min_eq_right (by simp only; omega)]
      · simp at h
    · obtain ⟨hj, hi⟩ := mem_points_iff.mp ((A.walk_nodup x).2 s h)
      rw [offset, Nat.min_eq_left hj]
      exact ⟨by omega, hi, h⟩
    · split_ifs at h with hc
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        rw [List.mem_range] at ht
        obtain ⟨-, hm, -⟩ := exit_bottom A hc.1 hc.2
        refine ⟨by simp only; omega, ?_, ?_⟩
        · rw [offset_of_ge A (by simp only; omega)]
          exact bottom_lt A hm
        · rwa [Nat.min_eq_right (by simp only; omega)]
      · simp at h
  · rintro ⟨hj, hi, hm⟩
    obtain ⟨j, i⟩ := s
    simp only at hj hi hm ⊢
    rcases le_or_gt j A.levels.length with h | h
    · rw [Nat.min_eq_left h] at hm
      exact Or.inl (Or.inr hm)
    · rw [Nat.min_eq_right h.le] at hm
      obtain ⟨hc, he⟩ := A.bottom_mem_walk hm
      cases hu : A.isUp (A.levels.length, i) with
      | true =>
        rw [hu, if_pos rfl] at he
        have e1 : (A.entryPlace x).1 = false := by
          have := A.isUp_head x
          rw [he, hu] at this
          simpa using this.symm
        have e2 : (A.entryPlace x).2 = i := by simp only [entryPlace, he]
        refine Or.inl (Or.inl ?_)
        rw [if_pos ⟨hc, e1⟩, e2, List.mem_map]
        exact ⟨A.levels.length + B.levels.length - j, List.mem_range.mpr (by omega),
          by simp only [Prod.mk.injEq, and_true]; omega⟩
      | false =>
        rw [hu, if_neg Bool.false_ne_true] at he
        have e1 : (A.exitPlace x).1 = false := by rw [← isUp_last, he, hu]
        have e2 : (A.exitPlace x).2 = i := by simp only [exitPlace, he]
        refine Or.inr ?_
        rw [if_pos ⟨hc, e1⟩, e2, List.mem_map]
        exact ⟨j - A.levels.length - 1, List.mem_range.mpr (by omega),
          by simp only [Prod.mk.injEq, and_true]; omega⟩

/-- The points of a component of the second part. -/
theorem mem_besideWalk_inr {y : Y} {s : ℕ × ℕ} :
    s ∈ besideWalk A B (.inr y) ↔ s.1 ≤ A.levels.length + B.levels.length ∧
      A.offset s.1 ≤ s.2 ∧ (s.1 - A.levels.length, s.2 - A.offset s.1) ∈ B.walk y := by
  simp only [besideWalk, Sum.elim_inr, List.mem_append, leadRight, trailRight]
  constructor
  · rintro ((h | h) | h)
    · split_ifs at h with hc
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        rw [List.mem_range] at ht
        obtain ⟨-, hm, -⟩ := entry_top B hc.1 hc.2
        refine ⟨by simp only; omega, Nat.le_add_right _ _, ?_⟩
        simp only [Nat.sub_eq_zero_of_le ht.le, Nat.add_sub_cancel_left]
        exact hm
      · simp at h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨hj, -⟩ := mem_points_iff.mp ((B.walk_nodup y).2 u hu)
      rw [besideShift_eq]
      simp only [Nat.add_sub_cancel_left]
      exact ⟨by omega, Nat.le_add_right _ _, hu⟩
    · split_ifs at h with hc
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        rw [List.mem_range] at ht
        obtain ⟨-, hm, -⟩ := exit_top B hc.1 hc.2
        refine ⟨by simp only; omega, Nat.le_add_right _ _, ?_⟩
        simp only [Nat.sub_eq_zero_of_le (show A.levels.length - 1 - t ≤ A.levels.length by omega),
          Nat.add_sub_cancel_left]
        exact hm
      · simp at h
  · rintro ⟨hj, hi, hm⟩
    obtain ⟨j, i⟩ := s
    simp only at hj hi hm ⊢
    rcases le_or_gt A.levels.length j with h | h
    · refine Or.inl (Or.inr (List.mem_map.mpr ⟨_, hm, ?_⟩))
      rw [besideShift_eq]
      simp only [Nat.add_sub_cancel' h, Nat.add_sub_cancel' hi]
    · rw [Nat.sub_eq_zero_of_le h.le] at hm
      obtain ⟨hc, he⟩ := B.top_mem_walk hm
      cases hu : B.isUp (0, i - A.offset j) with
      | true =>
        rw [hu, if_pos rfl] at he
        have e1 : (B.exitPlace y).1 = true := by rw [← isUp_last, he, hu]
        have e2 : (B.exitPlace y).2 = i - A.offset j := by simp only [exitPlace, he]
        refine Or.inr ?_
        rw [if_pos ⟨hc, e1⟩, e2, List.mem_map]
        refine ⟨A.levels.length - 1 - j, List.mem_range.mpr (by omega), ?_⟩
        rw [show A.levels.length - 1 - (A.levels.length - 1 - j) = j by omega,
          Nat.add_sub_cancel' hi]
      | false =>
        rw [hu, if_neg Bool.false_ne_true] at he
        have e1 : (B.entryPlace y).1 = true := by
          have := B.isUp_head y
          rw [he, hu] at this
          simpa using this.symm
        have e2 : (B.entryPlace y).2 = i - A.offset j := by simp only [entryPlace, he]
        refine Or.inl (Or.inl ?_)
        rw [if_pos ⟨hc, e1⟩, e2, List.mem_map]
        exact ⟨j, List.mem_range.mpr h, by rw [Nat.add_sub_cancel' hi]⟩

/-- A list with a chain before it and one after it is a chain without repetition that stops. -/
theorem isPath_extend {f : ℕ × ℕ → Option (ℕ × ℕ)} {p w s : List (ℕ × ℕ)} (hw : w ≠ [])
    (hp : p.IsChain fun a b => f a = some b) (hpw : ∀ a ∈ p.getLast?, f a = some (w.head hw))
    (hc : w.IsChain fun a b => f a = some b) (hws : ∀ b ∈ s.head?, f (w.getLast hw) = some b)
    (hs : s.IsChain fun a b => f a = some b)
    (hend : ∀ a, a = s.getLastD (w.getLast hw) → f a = none) :
    (p ++ w ++ s).map f = (p ++ w ++ s).tail.map some ++ [none] := by
  have hne : p ++ w ++ s ≠ [] := by simp [hw]
  rw [map_eq_tail_iff hne]
  refine ⟨List.isChain_append.mpr ⟨List.isChain_append.mpr ⟨hp, hc, fun a ha b hb => ?_⟩, hs,
    fun a ha b hb => ?_⟩, ?_⟩
  · rw [List.head?_eq_some_head hw] at hb
    obtain rfl : w.head hw = b := by simpa using hb
    exact hpw a ha
  · rw [List.getLast?_append, List.getLast?_eq_getLast_of_ne_nil hw] at ha
    obtain rfl : w.getLast hw = a := by simpa using ha
    exact hws b hb
  · refine hend _ ?_
    rcases s with _ | ⟨b, s⟩
    · simp [hw]
    · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _),
        Option.getD_some, List.getLast_append_of_ne_nil]

/-- A list of equally spaced points is a chain. -/
theorem isChain_range_map {R : ℕ × ℕ → ℕ × ℕ → Prop} {g : ℕ → ℕ × ℕ} {k : ℕ}
    (h : ∀ t, t + 1 < k → R (g t) (g (t + 1))) : ((List.range k).map g).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro t ht
  simp only [List.getElem_map, List.getElem_range]
  exact h t (by simpa using ht)

theorem getLast?_range_map {g : ℕ → ℕ × ℕ} {k : ℕ} {a : ℕ × ℕ}
    (ha : a ∈ ((List.range k).map g).getLast?) : 0 < k ∧ a = g (k - 1) := by
  rcases k with _ | k
  · simp at ha
  · simp [List.range_succ] at ha
    exact ⟨Nat.succ_pos _, ha.symm⟩

theorem head?_range_map {g : ℕ → ℕ × ℕ} {k : ℕ} {a : ℕ × ℕ}
    (ha : a ∈ ((List.range k).map g).head?) : 0 < k ∧ a = g 0 := by
  rcases k with _ | k
  · simp at ha
  · simp [List.range_succ_eq_map] at ha
    exact ⟨Nat.succ_pos _, ha.symm⟩

theorem getLastD_range_map {g : ℕ → ℕ × ℕ} {k : ℕ} (d : ℕ × ℕ) :
    ((List.range k).map g).getLastD d = if k = 0 then d else g (k - 1) := by
  rcases k with _ | k
  · simp
  · simp [List.range_succ]

theorem headD_eq_head {w : List (ℕ × ℕ)} (hw : w ≠ []) : w.head hw = w.headD (0, 0) := by
  rcases w with _ | ⟨a, w⟩
  · exact absurd rfl hw
  · rfl

theorem getLastD_eq_getLast {w : List (ℕ × ℕ)} (hw : w ≠ []) :
    w.getLast hw = w.getLastD (0, 0) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hw, Option.getD_some]

/-- A component of the first part, as an arc of the whole. -/
theorem besideWalk_inl_arc {x : X} (hc : A.closed x = false) :
    QTangle.enters (A.top * B.top) (besideLevels A B) ((besideWalk A B (.inl x)).headD (0, 0)) =
        true ∧
      (besideWalk A B (.inl x)).map (QTangle.next? (A.top * B.top) (besideLevels A B)) =
         (besideWalk A B (.inl x)).tail.map some ++ [none] := by
  have hwne := A.walk_ne_nil x
  obtain ⟨hch, hlast⟩ := (map_eq_tail_iff hwne).mp (A.walk_arc x hc).2
  constructor
  · have hup : ∀ {t}, A.levels.length ≤ t → t ≤ A.levels.length + B.levels.length →
        (A.entryPlace x).1 = false →
        QTangle.isUp (A.top * B.top) (besideLevels A B) (t, (A.entryPlace x).2) = true := by
      intro t h1 h2 he
      obtain ⟨-, hm, hu⟩ := entry_bottom A hc he
      rw [isUp_besideLevels_left A B h2 (by rw [offset_of_ge A h1]; exact bottom_lt A hm),
        Nat.min_eq_right h1, hu]
    simp only [besideWalk, Sum.elim_inl, leadLeft]
    unfold QTangle.enters
    cases he : (A.entryPlace x).1 with
    | false =>
      rw [if_pos ⟨hc, rfl⟩]
      rcases hm : B.levels.length with _ | k
      · have h := A.head_eq_of_entryPlace hc
        rw [he, if_neg Bool.false_ne_true] at h
        simp only [List.range_zero, List.map_nil, List.nil_append]
        rcases hw : A.walk x with _ | ⟨a, l⟩
        · exact absurd hw hwne
        rw [hw] at h
        simp only [List.cons_append, List.headD_cons] at h ⊢
        subst h
        simp [length_besideLevels, hm, hup le_rfl (by omega) he]
      · have := hup (t := A.levels.length + B.levels.length) (by omega) le_rfl he
        simp [List.range_succ_eq_map, length_besideLevels, hm] at this ⊢
        simp [this]
    | true =>
      rw [if_neg (by simp), List.nil_append]
      have h := A.head_eq_of_entryPlace hc
      rw [he, if_pos rfl] at h
      have hm : (0, (A.entryPlace x).2) ∈ A.walk x := h ▸ A.walk_head_mem x
      have hu : A.isUp (0, (A.entryPlace x).2) = false := by rw [← h, isUp_head, he]; rfl
      rcases hw : A.walk x with _ | ⟨a, l⟩
      · exact absurd hw hwne
      rw [hw] at h
      simp only [List.cons_append, List.headD_cons] at h ⊢
      subst h
      have hi := (mem_points_iff.mp ((A.walk_nodup x).2 _ hm)).2
      have := isUp_besideLevels_left A B (j := 0) (i := (A.entryPlace x).2) (Nat.zero_le _)
        (by simpa [offset] using hi)
      rw [Nat.zero_min, hu] at this
      simp [this]
  · refine isPath_extend hwne ?_ ?_ ?_ ?_ ?_ ?_
    · unfold leadLeft
      split_ifs with h
      · obtain ⟨-, hm, hu⟩ := entry_bottom A hc h.2
        refine isChain_range_map fun t ht => ?_
        have := (next?_besideLevels_below A B (bottom_lt A hm)
          (show B.levels.length - t - 1 < B.levels.length by omega)).2 hu
        rwa [show A.levels.length + (B.levels.length - t - 1) + 1 =
            A.levels.length + B.levels.length - t by omega,
          show A.levels.length + (B.levels.length - t - 1) =
            A.levels.length + B.levels.length - (t + 1) by omega] at this
      · exact List.isChain_nil
    · intro a ha
      unfold leadLeft at ha
      split_ifs at ha with h
      · obtain ⟨hk, rfl⟩ := getLast?_range_map ha
        obtain ⟨hh, hm, hu⟩ := entry_bottom A hc h.2
        rw [headD_eq_head, hh]
        have := (next?_besideLevels_below A B (bottom_lt A hm) hk).2 hu
        rwa [show A.levels.length + 0 + 1 =
          A.levels.length + B.levels.length - (B.levels.length - 1) by omega, Nat.add_zero] at this
      · simp at ha
    · refine (List.isChain_iff_getElem.mpr fun t ht => ?_)
      exact next?_besideLevels_left A B ((A.walk_nodup x).2 _ (List.getElem_mem _))
        (List.isChain_iff_getElem.mp hch t ht)
    · intro b hb
      unfold trailLeft at hb
      split_ifs at hb with h
      · obtain ⟨hk, rfl⟩ := head?_range_map hb
        obtain ⟨hh, hm, hu⟩ := exit_bottom A hc h.2
        rw [getLastD_eq_getLast, hh]
        exact (next?_besideLevels_below A B (bottom_lt A hm) hk).1 hu
      · simp at hb
    · unfold trailLeft
      split_ifs with h
      · obtain ⟨-, hm, hu⟩ := exit_bottom A hc h.2
        refine isChain_range_map fun t ht => ?_
        have := (next?_besideLevels_below A B (bottom_lt A hm)
          (show t + 1 < B.levels.length by omega)).1 hu
        rwa [show A.levels.length + (t + 1) + 1 = A.levels.length + 1 + (t + 1) by omega,
          show A.levels.length + (t + 1) = A.levels.length + 1 + t by omega] at this
      · exact List.isChain_nil
    · intro a ha
      rw [getLastD_eq_getLast] at ha
      cases he : (A.exitPlace x).1 with
      | false =>
        obtain ⟨hh, hm, hu⟩ := exit_bottom A hc he
        rw [trailLeft, if_pos ⟨hc, he⟩, getLastD_range_map, hh] at ha
        have key : a = (A.levels.length + B.levels.length, (A.exitPlace x).2) := by
          rw [ha]; split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
        subst key
        unfold QTangle.next?
        rw [isUp_besideLevels_left A B le_rfl
          (by rw [offset_of_ge A (Nat.le_add_right _ _)]; exact bottom_lt A hm),
          Nat.min_eq_right (Nat.le_add_right _ _), hu, if_neg Bool.false_ne_true,
          if_neg (by rw [length_besideLevels]; exact lt_irrefl _)]
      | true =>
        rw [trailLeft, if_neg (by simp [he])] at ha
        simp only [List.getLastD_nil] at ha
        have h := A.last_eq_of_exitPlace hc
        rw [he, if_pos rfl] at h
        rw [h] at ha
        subst ha
        have hm : (0, (A.exitPlace x).2) ∈ A.walk x := h ▸ A.walk_last_mem x
        have hu : A.isUp (0, (A.exitPlace x).2) = true := by rw [← h, isUp_last, he]
        have hi := (mem_points_iff.mp ((A.walk_nodup x).2 _ hm)).2
        unfold QTangle.next?
        rw [isUp_besideLevels_left A B (Nat.zero_le _) (by simpa [offset] using hi), Nat.zero_min,
          hu, if_pos rfl, if_pos rfl]

/-- A component of the second part, as an arc of the whole. -/
theorem besideWalk_inr_arc {y : Y} (hc : B.closed y = false) :
    QTangle.enters (A.top * B.top) (besideLevels A B) ((besideWalk A B (.inr y)).headD (0, 0)) =
        true ∧
      (besideWalk A B (.inr y)).map (QTangle.next? (A.top * B.top) (besideLevels A B)) =
         (besideWalk A B (.inr y)).tail.map some ++ [none] := by
  have hwne : (B.walk y).map (besideShift A) ≠ [] := by simpa using B.walk_ne_nil y
  obtain ⟨hch, hlast⟩ := (map_eq_tail_iff (B.walk_ne_nil y)).mp (B.walk_arc y hc).2
  have hhead : ((B.walk y).map (besideShift A)).head hwne =
      besideShift A ((B.walk y).headD (0, 0)) := by
    rw [List.head_map, headD_eq_head]
  have hgl : ((B.walk y).map (besideShift A)).getLast hwne =
      besideShift A ((B.walk y).getLastD (0, 0)) := by
    rw [List.getLast_map, getLastD_eq_getLast]
  constructor
  · simp only [besideWalk, Sum.elim_inr, leadRight]
    unfold QTangle.enters
    have h := B.head_eq_of_entryPlace hc
    rcases hw : B.walk y with _ | ⟨a, l⟩
    · exact absurd hw (B.walk_ne_nil y)
    rw [hw] at h
    simp only [List.headD_cons] at h
    cases he : (B.entryPlace y).1 with
    | true =>
      obtain ⟨-, -, hu⟩ := entry_top B hc he
      rw [if_pos ⟨hc, rfl⟩]
      have := isUp_besideLevels_right A B (j := 0) (i := (B.entryPlace y).2) (Nat.zero_le _)
      rw [Nat.zero_sub, hu] at this
      rw [he, if_pos rfl] at h
      subst h
      rcases hn : A.levels.length with _ | k
      · have : besideShift A (0, (B.entryPlace y).2) = (0, A.offset 0 + (B.entryPlace y).2) := by
          simp [besideShift_eq, hn]
        simp_all
      · simp [List.range_succ_eq_map, this]
    | false =>
      rw [if_neg (by simp), List.nil_append]
      have hu : B.isUp (B.levels.length, (B.entryPlace y).2) = true := by
        have e := B.isUp_head y
        rw [B.head_eq_of_entryPlace hc, he, if_neg Bool.false_ne_true] at e
        exact e
      rw [he, if_neg Bool.false_ne_true] at h
      subst h
      have := isUp_besideLevels_right A B (j := A.levels.length + B.levels.length)
        (i := (B.entryPlace y).2) le_rfl
      rw [Nat.add_sub_cancel_left, hu] at this
      simp [besideShift_eq, length_besideLevels, this]
  · refine isPath_extend hwne ?_ ?_ ?_ ?_ ?_ ?_
    · unfold leadRight
      split_ifs with h
      · obtain ⟨-, hm, hu⟩ := entry_top B hc h.2
        exact isChain_range_map fun t ht =>
          (next?_besideLevels_above A B (top_lt B hm) (show t < A.levels.length by omega)).1 hu
      · exact List.isChain_nil
    · intro a ha
      unfold leadRight at ha
      split_ifs at ha with h
      · obtain ⟨hk, rfl⟩ := getLast?_range_map ha
        obtain ⟨hh, hm, hu⟩ := entry_top B hc h.2
        rw [hhead, hh, besideShift_eq]
        have := (next?_besideLevels_above A B (top_lt B hm)
          (show A.levels.length - 1 < A.levels.length by omega)).1 hu
        rwa [show A.levels.length - 1 + 1 = A.levels.length + 0 by omega] at this
      · simp at ha
    · refine (List.isChain_iff_getElem.mpr fun t ht => ?_)
      simp only [List.getElem_map]
      exact next?_besideLevels_right A B ((B.walk_nodup y).2 _ (List.getElem_mem _))
        (List.isChain_iff_getElem.mp hch t (by simpa using ht))
    · intro b hb
      unfold trailRight at hb
      split_ifs at hb with h
      · obtain ⟨hk, rfl⟩ := head?_range_map hb
        obtain ⟨hh, hm, hu⟩ := exit_top B hc h.2
        rw [hgl, hh, besideShift_eq, Nat.sub_zero]
        have := (next?_besideLevels_above A B (top_lt B hm)
          (show A.levels.length - 1 < A.levels.length by omega)).2 hu
        rwa [show A.levels.length - 1 + 1 = A.levels.length + 0 by omega] at this
      · simp at hb
    · unfold trailRight
      split_ifs with h
      · obtain ⟨-, hm, hu⟩ := exit_top B hc h.2
        refine isChain_range_map fun t ht => ?_
        have := (next?_besideLevels_above A B (top_lt B hm)
          (show A.levels.length - 1 - (t + 1) < A.levels.length by omega)).2 hu
        rwa [show A.levels.length - 1 - (t + 1) + 1 = A.levels.length - 1 - t by omega] at this
      · exact List.isChain_nil
    · intro a ha
      rw [hgl] at ha
      cases he : (B.exitPlace y).1 with
      | true =>
        obtain ⟨hh, hm, hu⟩ := exit_top B hc he
        rw [trailRight, if_pos ⟨hc, he⟩, getLastD_range_map, hh, besideShift_eq] at ha
        have key : a = (0, A.offset 0 + (B.exitPlace y).2) := by
          rw [ha]
          split_ifs with h0
          · simp [h0]
          · rw [show A.levels.length - 1 - (A.levels.length - 1) = 0 by omega]
        subst key
        unfold QTangle.next?
        rw [isUp_besideLevels_right A B (Nat.zero_le _), Nat.zero_sub, hu, if_pos rfl, if_pos rfl]
      | false =>
        rw [trailRight, if_neg (by simp [he])] at ha
        have h := B.last_eq_of_exitPlace hc
        rw [he, if_neg Bool.false_ne_true] at h
        rw [List.getLastD_nil, h, besideShift_eq] at ha
        subst ha
        have hu : B.isUp (B.levels.length, (B.exitPlace y).2) = false := by
          rw [← h, isUp_last, he]
        unfold QTangle.next?
        rw [isUp_besideLevels_right A B le_rfl, Nat.add_sub_cancel_left, hu,
          if_neg Bool.false_ne_true, if_neg (by rw [length_besideLevels]; exact lt_irrefl _)]

/-- The successor on a circle of a part. -/
theorem exists_next?_of_closed {W : Type} (C : QTangleDecomposition W) {w : W}
    (hc : C.closed w = true) {s : ℕ × ℕ} (hs : s ∈ C.walk w) :
    ∃ u, QTangle.next? C.top C.levels s = some u := by
  have := List.mem_map_of_mem (f := QTangle.next? C.top C.levels) hs
  rw [C.walk_circle w hc, List.mem_map] at this
  obtain ⟨u, -, hu⟩ := this
  exact ⟨u, hu.symm⟩

theorem besideWalk_inl_closed {x : X} (hc : A.closed x = true) :
    besideWalk A B (.inl x) = A.walk x := by
  simp [besideWalk, leadLeft, trailLeft, hc]

theorem besideWalk_inr_closed {y : Y} (hc : B.closed y = true) :
    besideWalk A B (.inr y) = (B.walk y).map (besideShift A) := by
  simp [besideWalk, leadRight, trailRight, hc]

/-- A stretch never repeats a point. -/
theorem nodup_range_map {g : ℕ → ℕ × ℕ} {k : ℕ} (h : ∀ s < k, ∀ t < k, g s = g t → s = t) :
    ((List.range k).map g).Nodup :=
  List.Nodup.map_on (fun s hs t ht => h s (List.mem_range.mp hs) t (List.mem_range.mp ht))
    List.nodup_range

theorem nodup_besideWalk_inl (x : X) : (besideWalk A B (.inl x)).Nodup := by
  simp only [besideWalk, Sum.elim_inl, leadLeft, trailLeft]
  have hmid : ∀ s ∈ A.walk x, s.1 ≤ A.levels.length := fun s hs =>
    (mem_points_iff.mp ((A.walk_nodup x).2 s hs)).1
  split_ifs with h1 h2 h2
  · have hne : (A.entryPlace x).2 ≠ (A.exitPlace x).2 := fun e => by
      have a := (entry_bottom A h1.1 h1.2).2.2
      rw [e, (exit_bottom A h2.1 h2.2).2.2] at a
      exact Bool.false_ne_true a
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, (A.walk_nodup x).1, ?_⟩, ?_, ?_⟩
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at ht
      rintro rfl
      have := hmid _ hb
      simp only at this
      omega
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
        simp [hne]
      · rintro rfl
        have := hmid _ ha
        simp only at this
        omega
  · rw [List.append_nil]
    refine List.nodup_append.mpr ⟨?_, (A.walk_nodup x).1, ?_⟩
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at ht
      rintro rfl
      have := hmid _ hb
      simp only at this
      omega
  · rw [List.nil_append]
    refine List.nodup_append.mpr ⟨(A.walk_nodup x).1, ?_, ?_⟩
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rintro rfl
      have := hmid _ ha
      simp only at this
      omega
  · simpa using (A.walk_nodup x).1

theorem besideShift_injective : Function.Injective (besideShift A) := fun u v h => by
  simp only [besideShift, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem nodup_besideWalk_inr (y : Y) : (besideWalk A B (.inr y)).Nodup := by
  simp only [besideWalk, Sum.elim_inr, leadRight, trailRight]
  have hmid : ∀ s ∈ (B.walk y).map (besideShift A), A.levels.length ≤ s.1 := fun s hs => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hs
    exact Nat.le_add_right _ _
  have hB : ((B.walk y).map (besideShift A)).Nodup :=
    (B.walk_nodup y).1.map (besideShift_injective A)
  split_ifs with h1 h2 h2
  · have hne : (B.entryPlace y).2 ≠ (B.exitPlace y).2 := fun e => by
      have a := (entry_top B h1.1 h1.2).2.2
      rw [e, (exit_top B h2.1 h2.2).2.2] at a
      exact Bool.false_ne_true a.symm
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, hB, ?_⟩, ?_, ?_⟩
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at ht
      rintro rfl
      have := hmid _ hb
      simp only at this
      omega
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at ht
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
        intro e
        simp only [Prod.mk.injEq] at e
        rw [e.1] at e
        exact hne (by omega)
      · rintro rfl
        have := hmid _ ha
        simp only at this
        omega
  · rw [List.append_nil]
    refine List.nodup_append.mpr ⟨?_, hB, ?_⟩
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at ht
      rintro rfl
      have := hmid _ hb
      simp only at this
      omega
  · rw [List.nil_append]
    refine List.nodup_append.mpr ⟨hB, ?_, ?_⟩
    · exact nodup_range_map fun s hs t ht e => by simp only [Prod.mk.injEq] at e; omega
    · intro a ha b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at ht
      rintro rfl
      have := hmid _ ha
      simp only at this
      omega
  · simpa using hB

theorem joins_besideLevels :
    (besideLevels A B).map Level.top ++ [A.bottom * B.bottom] =
      (A.top * B.top) :: (besideLevels A B).map Level.bottom := by
  have hA := congrArg (List.map (· * B.top)) A.joins
  have hB := congrArg (List.map (A.bottom * ·)) B.joins
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil] at hA hB
  have e1 : (A.levels.map (Level.onRight B.top)).map Level.top =
      A.levels.map ((· * B.top) ∘ Level.top) := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => (Level.onRight_spec _ l).1
  have e2 : (B.levels.map (Level.onLeft A.bottom)).map Level.top =
      B.levels.map ((A.bottom * ·) ∘ Level.top) := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => (Level.onLeft_spec _ l).1
  rw [cuts_besideLevels, besideLevels, List.map_append, e1, e2, List.append_assoc, hB,
    List.map_cons, List.map_map, List.map_map, ← hA]
  simp

/-- **Two diagrams always stand side by side.** -/
theorem exists_isBeside : ∃ D : QTangleDecomposition (X ⊕ Y), D.IsBeside A B := by
  refine ⟨{ levels := besideLevels A B
            top := A.top * B.top
            bottom := A.bottom * B.bottom
            joins := joins_besideLevels A B
            closed := Sum.elim A.closed B.closed
            walk := besideWalk A B
            walk_nodup := ?_
            covers := ?_
            walk_ne_nil := ?_
            walk_arc := ?_
            walk_circle := ?_
            walk_start := ?_ }, rfl, rfl, rfl, rfl, fun x => ⟨_, _, rfl⟩, fun y => ⟨_, _, rfl⟩⟩
  · rintro (x | y)
    · refine ⟨nodup_besideWalk_inl A B x, fun s hs => ?_⟩
      rw [mem_besideWalk_inl] at hs
      rw [mem_points_besideLevels]
      exact ⟨hs.1, Or.inl ⟨hs.2.1, (A.walk_nodup x).2 _ hs.2.2⟩⟩
    · refine ⟨nodup_besideWalk_inr A B y, fun s hs => ?_⟩
      rw [mem_besideWalk_inr] at hs
      rw [mem_points_besideLevels]
      exact ⟨hs.1, Or.inr ⟨hs.2.1, (B.walk_nodup y).2 _ hs.2.2⟩⟩
  · intro s hs
    rw [mem_points_besideLevels] at hs
    obtain ⟨hj, ⟨hi, hA⟩ | ⟨hi, hB⟩⟩ := hs
    · obtain ⟨x, hx, hu⟩ := A.covers _ hA
      refine ⟨.inl x, (mem_besideWalk_inl A B).mpr ⟨hj, hi, hx⟩, ?_⟩
      rintro (x' | y) h
      · rw [mem_besideWalk_inl] at h
        rw [hu x' h.2.2]
      · rw [mem_besideWalk_inr] at h
        omega
    · obtain ⟨y, hy, hu⟩ := B.covers _ hB
      refine ⟨.inr y, (mem_besideWalk_inr A B).mpr ⟨hj, hi, hy⟩, ?_⟩
      rintro (x | y') h
      · rw [mem_besideWalk_inl] at h
        omega
      · rw [mem_besideWalk_inr] at h
        rw [hu y' h.2.2]
  · rintro (x | y) h <;> simp [besideWalk, A.walk_ne_nil, B.walk_ne_nil] at h
  · rintro (x | y) hc
    · exact besideWalk_inl_arc A B hc
    · exact besideWalk_inr_arc A B hc
  · rintro (x | y) hc
    · rw [besideWalk_inl_closed A B hc, ← A.walk_circle x hc]
      refine List.map_congr_left fun s hs => ?_
      obtain ⟨u, hu⟩ := exists_next?_of_closed A hc hs
      rw [hu, next?_besideLevels_left A B ((A.walk_nodup x).2 s hs) hu]
    · rw [besideWalk_inr_closed A B hc, ← List.map_rotate, List.map_map, List.map_map]
      have h := congrArg (List.map (Option.map (besideShift A))) (B.walk_circle y hc)
      rw [List.map_map, List.map_map] at h
      refine Eq.trans ?_ (h.trans ?_)
      · refine List.map_congr_left fun s hs => ?_
        obtain ⟨u, hu⟩ := exists_next?_of_closed B hc hs
        simp only [Function.comp_apply, hu, Option.map_some,
          next?_besideLevels_right A B ((B.walk_nodup y).2 s hs) hu]
      · exact List.map_congr_left fun s _ => rfl
  · rintro (x | y) hc
    · rw [besideWalk_inl_closed A B hc]
      intro s hs hd
      have hmem : ∀ u ∈ A.walk x,
          ((QTangle.dirs (A.top * B.top) (besideLevels A B)).getD u.1 []).getD u.2 false =
            A.isUp u := fun u hu => by
        obtain ⟨hj, hi⟩ := mem_points_iff.mp ((A.walk_nodup x).2 u hu)
        have := isUp_besideLevels_left A B (j := u.1) (i := u.2) (by omega)
          (by rw [offset, Nat.min_eq_left hj]; exact hi)
        rwa [Nat.min_eq_left hj] at this
      have hh : (A.walk x).headD s ∈ A.walk x := by
        rcases hw : A.walk x with _ | ⟨a, l⟩
        · simp [hw] at hs
        · simp
      rw [hmem s hs] at hd
      obtain ⟨h1, h2⟩ := A.walk_start x hc s hs hd
      exact ⟨(hmem _ hh).trans h1, h2⟩
    · rw [besideWalk_inr_closed A B hc]
      intro s hs hd
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
      have hmem : ∀ v ∈ B.walk y,
          ((QTangle.dirs (A.top * B.top) (besideLevels A B)).getD (besideShift A v).1 []).getD
            (besideShift A v).2 false = B.isUp v := fun v hv => by
        obtain ⟨hj, -⟩ := mem_points_iff.mp ((B.walk_nodup y).2 v hv)
        rw [besideShift_eq]
        have := isUp_besideLevels_right A B (j := A.levels.length + v.1) (i := v.2) (by omega)
        rwa [Nat.add_sub_cancel_left] at this
      have hh : (B.walk y).headD u ∈ B.walk y := by
        rcases hw : B.walk y with _ | ⟨a, l⟩
        · simp [hw] at hu
        · simp
      have hhead : ((B.walk y).map (besideShift A)).headD (besideShift A u) =
          besideShift A ((B.walk y).headD u) := by
        rcases hw : B.walk y with _ | ⟨a, l⟩ <;> simp
      rw [hmem u hu] at hd
      obtain ⟨h1, h2⟩ := B.walk_start y hc u hu hd
      rw [hhead]
      refine ⟨(hmem _ hh).trans h1, ?_⟩
      rcases h2 with h2 | ⟨h2, h3⟩
      · exact Or.inl (by simp only [besideShift]; omega)
      · exact Or.inr ⟨by simp only [besideShift]; omega, by simp only [besideShift]; omega⟩

end QTangleDecomposition

end FiniteTypeFoundations

end
