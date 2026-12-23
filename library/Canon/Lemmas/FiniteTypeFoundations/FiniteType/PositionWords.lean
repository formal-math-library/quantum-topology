/-
Words of crossings at positions.
-/
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-!
# Words of crossings at positions

A list of positions and signs is read as a word of crossings from the bottom up.  It permutes
lists of labels.  A word in the Artin generators gives one, its last letter the lowest.

## Main definitions

* `FiniteTypeFoundations.pairSigns`: the signs of the ends of arcs side by side.
* `FiniteTypeFoundations.swapAt`, `FiniteTypeFoundations.permuteBy`.
* `FiniteTypeFoundations.positions`, `FiniteTypeFoundations.braidWordOf`.
* `FiniteTypeFoundations.signSum`: the sum of signs times a weight of the labels at the crossings.
* `FiniteTypeFoundations.DeltaTangle.dirWeight`: a weight of labels, signed by their directions.
-/

namespace FiniteTypeFoundations

variable {α : Type*}

/-- The signs of the ends of `n` arcs side by side. -/
def pairSigns (n : ℕ) : List Bool :=
  (List.replicate n [true, false]).flatten

/-- The list with the entries at `i` and `i + 1` exchanged. -/
def swapAt : ℕ → List α → List α
  | 0, a :: b :: L => b :: a :: L
  | i + 1, a :: L => a :: swapAt i L
  | _, L => L

theorem length_swapAt : ∀ (i : ℕ) (L : List α), (swapAt i L).length = L.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: L => by simp [swapAt, length_swapAt i L]

theorem swapAt_append : ∀ (l : List α) (a b : α) (r : List α),
    swapAt l.length (l ++ a :: b :: r) = l ++ b :: a :: r
  | [], a, b, r => rfl
  | c :: l, a, b, r => by simp [swapAt, swapAt_append l a b r]

theorem swapAt_of_le : ∀ (i : ℕ) (L : List α), L.length ≤ i + 1 → swapAt i L = L
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => absurd h (by simp)
  | _ + 1, [], _ => rfl
  | i + 1, a :: L, h => by simp [swapAt, swapAt_of_le i L (by simpa using h)]

theorem getD_swapAt {i : ℕ} {L : List α} (h : i + 1 < L.length) (j : ℕ) (d : α) :
    (swapAt i L).getD j d = L.getD (Equiv.swap i (i + 1) j) d := by
  induction i generalizing L j with
  | zero =>
    match L with
    | [] | [_] => simp at h
    | a :: b :: L =>
      match j with
      | 0 => simp [swapAt]
      | 1 => simp [swapAt]
      | j + 2 =>
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        simp [swapAt]
  | succ i ih =>
    match L with
    | [] => simp at h
    | a :: L =>
      match j with
      | 0 =>
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        simp [swapAt]
      | j + 1 =>
        rw [show Equiv.swap (i + 1) (i + 1 + 1) (j + 1) = Equiv.swap i (i + 1) j + 1 by
          simp only [Equiv.swap_apply_def]; split_ifs <;> omega]
        simpa [swapAt] using ih (by simpa using h) j

theorem map_swapAt {β : Type*} (g : α → β) : ∀ (i : ℕ) (L : List α),
    (swapAt i L).map g = swapAt i (L.map g)
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: L => by simp [swapAt, map_swapAt g i L]

theorem swapAt_perm : ∀ (i : ℕ) (L : List α), (swapAt i L).Perm L
  | 0, [] => .refl _
  | 0, [_] => .refl _
  | 0, a :: b :: L => .swap a b L
  | _ + 1, [] => .refl _
  | i + 1, a :: L => (swapAt_perm i L).cons a

/-- The list carried along a word of crossings. -/
def permuteBy (w : List (ℕ × Bool)) (L : List α) : List α := w.foldl (fun M c => swapAt c.1 M) L

theorem length_permuteBy (w : List (ℕ × Bool)) (L : List α) :
    (permuteBy w L).length = L.length := by
  induction w generalizing L with
  | nil => rfl
  | cons c w ih => exact (ih _).trans (length_swapAt _ _)

theorem map_permuteBy {β : Type*} (g : α → β) (w : List (ℕ × Bool)) (L : List α) :
    (permuteBy w L).map g = permuteBy w (L.map g) := by
  induction w generalizing L with
  | nil => rfl
  | cons c w ih => exact (ih _).trans (congrArg (permuteBy w) (map_swapAt g _ _))

theorem permuteBy_perm (w : List (ℕ × Bool)) (L : List α) : (permuteBy w L).Perm L := by
  induction w generalizing L with
  | nil => exact .refl _
  | cons c w ih => exact (ih _).trans (swapAt_perm _ _)

theorem permuteBy_append (w w' : List (ℕ × Bool)) (L : List α) :
    permuteBy (w ++ w') L = permuteBy w' (permuteBy w L) := List.foldl_append ..

/-- A word moved `k` positions to the right. -/
def shiftBy (k : ℕ) (w : List (ℕ × Bool)) : List (ℕ × Bool) := w.map fun c => (c.1 + k, c.2)

theorem permuteBy_shiftBy (w : List (ℕ × Bool)) (l L : List α) :
    permuteBy (shiftBy l.length w) (l ++ L) = l ++ permuteBy w L := by
  have h : ∀ (l : List α) (i : ℕ) (L : List α),
      swapAt (i + l.length) (l ++ L) = l ++ swapAt i L := by
    intro l
    induction l with
    | nil => intro i L; rfl
    | cons a l ih => intro i L; exact congrArg (a :: ·) (ih i L)
  induction w generalizing L with
  | nil => rfl
  | cons c w ih =>
    show permuteBy (shiftBy l.length w) (swapAt (c.1 + l.length) (l ++ L)) = _
    rw [h, ih]
    rfl

/-- The word of crossings at positions of a braid word: the last letter is the lowest. -/
def positions {n : ℕ} (v : List (Fin (n - 1) × Bool)) : List (ℕ × Bool) :=
  v.reverse.map fun c => ((c.1 : ℕ), c.2)

/-- The braid word of a word of crossings at positions, forgetting crossings out of range. -/
def braidWordOf (n : ℕ) (w : List (ℕ × Bool)) :
    List (Fin (n - 1) × Bool) :=
  w.reverse.filterMap fun c => if h : c.1 < n - 1 then some (⟨c.1, h⟩, c.2) else none

theorem positions_cons {n : ℕ} (c : Fin (n - 1) × Bool) (v : List (Fin (n - 1) × Bool)) :
    positions (c :: v) = positions v ++ [((c.1 : ℕ), c.2)] := by
  simp [positions]

theorem permuteBy_braidWordOf {n : ℕ} (w : List (ℕ × Bool)) {L : List α} (hL : L.length = n) :
    permuteBy (positions (braidWordOf n w)) L = permuteBy w L := by
  induction w generalizing L with
  | nil => rfl
  | cons c w ih =>
    show _ = permuteBy w (swapAt c.1 L)
    by_cases h : c.1 < n - 1
    · rw [← ih ((length_swapAt _ _).trans hL)]
      simp [positions, braidWordOf, h, List.filterMap_append, permuteBy]
    · rw [swapAt_of_le _ _ (by omega), ← ih hL]
      simp [positions, braidWordOf, h, List.filterMap_append]

variable {G : α → α → ℤ}

/-- The weight of a crossing at the position `i`. -/
def signAt (G : α → α → ℤ) : ℕ → Bool → List α → ℤ
  | 0, p, a :: b :: _ => (if p then 1 else -1) * G a b
  | i + 1, p, _ :: L => signAt G i p L
  | _, _, _ => 0

theorem signAt_append : ∀ (l : List α) (p : Bool) (a b : α) (r : List α),
    signAt G l.length p (l ++ a :: b :: r) = (if p then 1 else -1) * G a b
  | [], p, a, b, r => rfl
  | c :: l, p, a, b, r => by simp [signAt, signAt_append l p a b r]

theorem signAt_of_le : ∀ (i : ℕ) (p : Bool) (L : List α), L.length ≤ i + 1 → signAt G i p L = 0
  | 0, _, [], _ => rfl
  | 0, _, [_], _ => rfl
  | 0, _, _ :: _ :: _, h => absurd h (by simp)
  | _ + 1, _, [], _ => rfl
  | i + 1, p, a :: L, h => by simp [signAt, signAt_of_le i p L (by simpa using h)]

/-- The sum over the crossings of a word of the sign times the weight of the two labels. -/
def signSum (G : α → α → ℤ) : List (ℕ × Bool) → List α → ℤ
  | [], _ => 0
  | c :: w, L => signAt G c.1 c.2 L + signSum G w (swapAt c.1 L)

theorem signSum_append (w w' : List (ℕ × Bool)) (L : List α) :
    signSum G (w ++ w') L = signSum G w L + signSum G w' (permuteBy w L) := by
  induction w generalizing L with
  | nil => simp [signSum, permuteBy]
  | cons c w ih =>
    rw [List.cons_append, signSum, signSum, ih, add_assoc]
    rfl

theorem signSum_map {β : Type*} (G : β → β → ℤ) (g : α → β) (w : List (ℕ × Bool)) (L : List α) :
    signSum G w (L.map g) = signSum (fun a b => G (g a) (g b)) w L := by
  have hat : ∀ (i : ℕ) (p : Bool) (L : List α),
      signAt G i p (L.map g) = signAt (fun a b => G (g a) (g b)) i p L := by
    intro i
    induction i with
    | zero => intro p L; match L with | [] | [_] | _ :: _ :: _ => rfl
    | succ i ih => intro p L; match L with | [] => rfl | a :: L => exact ih p L
  induction w generalizing L with
  | nil => rfl
  | cons c w ih => rw [signSum, signSum, hat, ← map_swapAt, ih]

theorem signSum_shiftBy (w : List (ℕ × Bool)) (l L : List α) :
    signSum G (shiftBy l.length w) (l ++ L) = signSum G w L := by
  have h : ∀ (l : List α) (i : ℕ) (p : Bool) (L : List α),
      signAt G (i + l.length) p (l ++ L) = signAt G i p L ∧
        swapAt (i + l.length) (l ++ L) = l ++ swapAt i L := by
    intro l
    induction l with
    | nil => intro i p L; exact ⟨rfl, rfl⟩
    | cons a l ih => intro i p L; exact ⟨(ih i p L).1, congrArg (a :: ·) (ih i p L).2⟩
  induction w generalizing L with
  | nil => rfl
  | cons c w ih =>
    show signAt G (c.1 + l.length) c.2 (l ++ L) +
      signSum G (shiftBy l.length w) (swapAt (c.1 + l.length) (l ++ L)) = _
    rw [(h l c.1 c.2 L).1, (h l c.1 c.2 L).2, ih]
    rfl

namespace DeltaTangle

/-- The weight of two labelled directed strands. -/
def dirWeight {κ : Type*} (H : κ → κ → ℤ) (a b : κ × Bool) : ℤ :=
  if a.2 = b.2 then H a.1 b.1 else -H a.1 b.1

theorem dirWeight_symm {κ : Type*} {H : κ → κ → ℤ} (hH : ∀ a b, H a b = H b a) (a b : κ × Bool) :
    dirWeight H a b = dirWeight H b a := by
  simp only [dirWeight, hH a.1, eq_comm (a := a.2)]

end DeltaTangle

end FiniteTypeFoundations
