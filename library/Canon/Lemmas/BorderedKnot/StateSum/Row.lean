/-
The rows of an oriented closed row diagram: directions, strands and the two entering ends of a
crossing.
-/
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Diagram.SlicedLookup

/-!
# Rows of an oriented closed row diagram

A row of a closed row diagram has one piece that is not a vertical strand, at the place
`turnAt s`.  A point of a horizontal line is named by the end at which the strand through it
enters the next piece (`entry`), so that following the orientation is `Diagram.Sliced.next`.

## Main results

* `BorderedKnot.StateSum.RowShape.exists`: the shape of a row.
* `BorderedKnot.StateSum.next_entry_down`, `next_entry_up`: the strands follow the directions.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The place of the piece of a row that is not a vertical strand. -/
def turnAt (s : List Elementary) : ℕ := s.findIdx fun e => decide (e ≠ Elementary.id)

/-- The piece of a row that is not a vertical strand. -/
def turnPiece (s : List Elementary) : Elementary := s.getD (turnAt s) Elementary.id

/-- A row with one piece that is not a vertical strand. -/
theorem exists_eq_replicate {s : List Elementary}
    (h : s.countP (fun e => e ≠ Elementary.id) = 1) :
    ∃ q, turnPiece s ≠ Elementary.id ∧
      s = List.replicate (turnAt s) Elementary.id ++
        turnPiece s :: List.replicate q Elementary.id := by
  induction s with
  | nil => simp at h
  | cons e s ih =>
    by_cases he : e = Elementary.id
    · subst he
      rw [List.countP_cons] at h
      obtain ⟨q, h₁, h₂⟩ := ih (by simpa using h)
      have ht : turnAt (Elementary.id :: s) = turnAt s + 1 := by
        simp [turnAt, List.findIdx_cons]
      have hp : turnPiece (Elementary.id :: s) = turnPiece s := by simp [turnPiece, ht]
      refine ⟨q, hp ▸ h₁, ?_⟩
      rw [hp, ht, List.replicate_succ, List.cons_append, ← h₂]
    · have ht : turnAt (e :: s) = 0 := by simp [turnAt, List.findIdx_cons, he]
      have hs : s.countP (fun e => e ≠ Elementary.id) = 0 := by
        rw [List.countP_cons] at h
        simpa [he] using h
      refine ⟨s.length, by simpa [turnPiece, ht] using he, ?_⟩
      rw [List.countP_eq_zero] at hs
      simp [turnPiece, ht, List.eq_replicate_iff]
      simpa using hs

/-- The ends of a row of vertical strands. -/
theorem simpleEnds_replicate (n : ℕ) (side : Bool) :
    simpleEnds (List.replicate n Elementary.id) side = n := by
  simp [simpleEnds, Elementary.ends]

/-- The direction of the strand at the place `q` of the line above the row `j`. -/
def dir (o : List (List Bool)) (j q : ℕ) : Bool := (o.getD j []).getD q false

/-- The end at which the strand through a point of a line enters the next piece. -/
def entry (o : List (List Bool)) (j q : ℕ) : ℕ × Bool × ℕ :=
  if dir o j q then (j - 1, false, q) else (j, true, q)

/-- The rows of an oriented word. -/
theorem IsOrientation.orientedRow_layer {w : List (List Elementary)} {o : List (List Bool)}
    (ho : IsOrientation w o) {j : ℕ} (hj : j < w.length) :
    orientedRow (layer w j) (o.getD j []) (o.getD (j + 1) []) = true := by
  induction w generalizing o j with
  | nil => simp at hj
  | cons s w ih =>
    match o, ho with
    | [], h => simp [IsOrientation] at h
    | [_], h => simp [IsOrientation] at h
    | t :: b :: o, h =>
      cases j with
      | zero => simpa [layer] using h.1
      | succ j => simpa [layer] using ih h.2 (j := j) (by simpa using hj)

/-- A row of vertical strands keeps the directions. -/
theorem eq_of_orientedRow_replicate {q : ℕ} {t b : List Bool}
    (h : orientedRow (List.replicate q Elementary.id) t b = true) : t = b ∧ t.length = q := by
  induction q generalizing t b with
  | zero => cases t <;> cases b <;> simp_all [orientedRow]
  | succ q ih =>
    rw [List.replicate_succ] at h
    match t, b with
    | x :: t, y :: b =>
      simp only [orientedRow, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      simp [h.1]
    | [], _ => simp [orientedRow] at h
    | _ :: _, [] => simp [orientedRow] at h

/-- The vertical strands on the left of a row keep the directions. -/
theorem orientedRow_replicate_append {p : ℕ} {s : List Elementary} {t b : List Bool}
    (h : orientedRow (List.replicate p Elementary.id ++ s) t b = true) :
    (∀ i < p, b.getD i false = t.getD i false) ∧
      orientedRow s (t.drop p) (b.drop p) = true := by
  induction p generalizing t b with
  | zero => simpa using h
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append] at h
    match t, b with
    | x :: t, y :: b =>
      simp only [orientedRow, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h₁, h₂⟩ := ih h.2
      refine ⟨fun i hi => ?_, by simpa using h₂⟩
      cases i with
      | zero => simp [h.1]
      | succ i => simpa using h₁ i (by omega)
    | [], _ => simp [orientedRow] at h
    | _ :: _, [] => simp [orientedRow] at h

/-- The row `j` of an oriented closed row diagram: the piece `e` with `p` vertical strands on its
left and `q` on its right. -/
structure RowShape (w : List (List Elementary)) (o : List (List Bool)) (j p : ℕ) (e : Elementary)
    (q : ℕ) : Prop where
  row : w[j]? = some (List.replicate p Elementary.id ++ e :: List.replicate q Elementary.id)
  ne_id : e ≠ Elementary.id
  turnAt_eq : turnAt (layer w j) = p
  turnPiece_eq : turnPiece (layer w j) = e
  top : simpleEnds (layer w j) true = p + e.ends true + q
  bottom : simpleEnds (layer w (j + 1)) true = p + e.ends false + q
  left : ∀ i < p, dir o (j + 1) i = dir o j i
  right : ∀ i, dir o (j + 1) (p + e.ends false + i) = dir o j (p + e.ends true + i)
  cross : e.isCross = true →
    dir o (j + 1) p = dir o j (p + 1) ∧ dir o (j + 1) (p + 1) = dir o j p
  max_turn : e = Elementary.max → dir o (j + 1) (p + 1) = !dir o (j + 1) p
  min_turn : e = Elementary.min → dir o j (p + 1) = !dir o j p

/-- **The shape of a row of an oriented closed row diagram.** -/
theorem RowShape.exists (hw : IsSliced w 0 0)
    (hrow : ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1) (ho : IsOrientation w o) {j : ℕ}
    (hj : j < w.length) :
    ∃ q, RowShape w o j (turnAt (layer w j)) (turnPiece (layer w j)) q := by
  set s := layer w j with hs
  have hget : w[j]? = some s := by
    simp [hs, layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  obtain ⟨q, hne, heq⟩ := exists_eq_replicate (hrow s (List.mem_of_getElem? hget))
  set p := turnAt s with hp
  set e := turnPiece s with he
  have hbot : simpleEnds s false = simpleEnds (layer w (j + 1)) true := by
    by_cases h : j + 1 < w.length
    · exact simpleEnds_layer_succ hw h
    · rw [hs, simpleEnds_layer_last hw (by omega)]
      simp [layer, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show w.length ≤ j + 1 by omega),
        simpleEnds]
  have hends : ∀ side, simpleEnds s side = p + e.ends side + q := fun side => by
    conv_lhs => rw [heq]
    simp [simpleEnds, Elementary.ends, add_assoc]
  have h₀ := IsOrientation.orientedRow_layer ho hj
  rw [← hs, heq] at h₀
  obtain ⟨hleft, h₁⟩ := orientedRow_replicate_append h₀
  have hdrop : ∀ (l : List Bool) i, l.getD (p + i) false = (l.drop p).getD i false := fun l i => by
    simp [List.getD_eq_getElem?_getD]
  have hdrop₀ : ∀ l : List Bool, l.getD p false = (l.drop p).getD 0 false := fun l => hdrop l 0
  set t := (o.getD j []).drop p with ht
  set b := (o.getD (j + 1) []).drop p with hb
  refine ⟨q, heq ▸ hget, hne, rfl, rfl, hends true, hbot ▸ hends false, hleft, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [dir, Nat.add_assoc, hdrop, hdrop₀, ← ht, ← hb]
    clear_value t b e
  · intro i
    cases e
    · exact absurd rfl hne
    all_goals
      rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
        simp [orientedRow, Elementary.ends] at h₁ ⊢ <;>
        obtain ⟨rfl, -⟩ := eq_of_orientedRow_replicate h₁.2 <;>
        simp [Nat.add_comm 2 i]
  all_goals
    intro hkind
    cases e <;> simp [Elementary.isCross] at hkind hne ⊢
    all_goals
      rcases t with _ | ⟨x, _ | ⟨x', t⟩⟩ <;> rcases b with _ | ⟨y, _ | ⟨y', b⟩⟩ <;>
        simp [orientedRow] at h₁ ⊢
      all_goals first | exact ⟨h₁.1.2.symm, h₁.1.1.symm⟩ | exact Bool.eq_not.2 (Ne.symm h₁.1)

/-- A strand that runs down through a row. -/
theorem next_entry_down {j a a' : ℕ} (h : exit w (j, true, a) = (j, false, a'))
    (hd : dir o (j + 1) a' = false) : next w (j, true, a) = entry o (j + 1) a' := by
  simp [entry, hd, next, h, Sliced.cross]

/-- A strand that runs up through a row. -/
theorem next_entry_up {j a a' : ℕ} (h : exit w (j, false, a') = (j, true, a))
    (hd : dir o j a = true) : next w (j, false, a') = entry o j a := by
  simp [entry, hd, next, h, Sliced.cross]

variable {j p q : ℕ} {e : Elementary}

/-- The strands on the sides of the turn of a row go straight through. -/
theorem RowShape.exit_side (h : RowShape w o j p e q) :
    (∀ i < p, exit w (j, true, i) = (j, false, i) ∧ exit w (j, false, i) = (j, true, i)) ∧
      ∀ i < q, exit w (j, true, p + e.ends true + i) = (j, false, p + e.ends false + i) ∧
        exit w (j, false, p + e.ends false + i) = (j, true, p + e.ends true + i) := by
  constructor
  · intro i hi
    have hs : List.replicate p Elementary.id ++ e :: List.replicate q Elementary.id =
        List.replicate i Elementary.id ++ Elementary.id ::
          (List.replicate (p - i - 1) Elementary.id ++ e :: List.replicate q Elementary.id) := by
      obtain ⟨r, rfl⟩ : ∃ r, p = i + 1 + r := ⟨p - (i + 1), by omega⟩
      rw [show i + 1 + r - i - 1 = r by omega, List.replicate_add, List.replicate_add]
      simp
    have h₁ := exit_eq w j _ _ _ (hs ▸ h.row)
    constructor
    · simpa [simpleEnds_replicate, Elementary.through] using h₁ true 0 (by simp [Elementary.ends])
    · simpa [simpleEnds_replicate, Elementary.through] using h₁ false 0 (by simp [Elementary.ends])
  · intro i hi
    have hs : List.replicate p Elementary.id ++ e :: List.replicate q Elementary.id =
        (List.replicate p Elementary.id ++ e :: List.replicate i Elementary.id) ++ Elementary.id ::
          List.replicate (q - i - 1) Elementary.id := by
      rw [List.append_assoc, List.cons_append,
        ← List.replicate_succ, ← List.replicate_add,
        show i + (q - i - 1 + 1) = q by omega]
    have h₁ := exit_eq w j _ _ _ (hs ▸ h.row)
    have hends : ∀ side, simpleEnds (List.replicate p Elementary.id ++ e ::
        List.replicate i Elementary.id) side = p + e.ends side + i := fun side => by
      simp [simpleEnds, Elementary.ends, add_assoc]
    constructor
    · simpa [hends, Elementary.through] using h₁ true 0 (by simp [Elementary.ends])
    · simpa [hends, Elementary.through] using h₁ false 0 (by simp [Elementary.ends])

/-- The strands through the turn of a row. -/
theorem RowShape.exit_turn (h : RowShape w o j p e q) {side : Bool} {a : ℕ}
    (ha : a < e.ends side) :
    exit w (j, side, p + a) = (j, (e.through (side, a)).1, p + (e.through (side, a)).2) := by
  simpa [simpleEnds_replicate] using exit_eq w j _ _ _ h.row side a ha

end BorderedKnot.StateSum
