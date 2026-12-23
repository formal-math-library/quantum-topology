import Canon.Diagram.StripTangle
import Canon.Lemmas.Diagram.SlicedStack
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# The state sum of the Kauffman bracket on tangles in the strip, at `A = 2` in `ℤ/19`

Every horizontal end of a sliced tangle diagram gets a Boolean colour.  A maximum and a minimum
have the weights of the deformed volume form of the plane, and the two crossings are
`2 I + 10 E` and `10 I + 2 E`, where `10` is the inverse of `2` modulo `19`.  The sum over the
colours is invariant under the second and third Reidemeister moves and the isotopies of the
strip, and gives matrices for the tangles.

## Main definitions

* `TangleEval.wordW`: the state sum of a word.
* `TangleEval.toMatrix`: the homomorphism of monoids from the tangles to matrices.
-/

open Diagram

namespace TangleEval

/-- The scalars of the evaluation. -/
abbrev K := ZMod 19

/-- The sum of `f` over the lists of Booleans of length `k`. -/
def sumStates : ℕ → (List Bool → K) → K
  | 0, f => f []
  | k + 1, f => sumStates k (fun x => f (false :: x)) + sumStates k (fun x => f (true :: x))

/-- The weight of a cap over the colours `b`. -/
def capW : List Bool → K
  | [false, true] => 2
  | [true, false] => -10
  | _ => 0

/-- The weight of a cup under the colours `t`. -/
def cupW : List Bool → K
  | [false, true] => -2
  | [true, false] => 10
  | _ => 0

/-- The weight of two vertical strands. -/
def straightW : List Bool → List Bool → K
  | [x, y], [x', y'] => if x = x' ∧ y = y' then 1 else 0
  | _, _ => 0

/-- The weight of an elementary piece with the colours `t` above and `b` below. -/
def pieceW : Elementary → List Bool → List Bool → K
  | .id, [x], [y] => if x = y then 1 else 0
  | .id, _, _ => 0
  | .crossPos, t, b => 2 * straightW t b + 10 * (cupW t * capW b)
  | .crossNeg, t, b => 10 * straightW t b + 2 * (cupW t * capW b)
  | .max, [], b => capW b
  | .max, _ :: _, _ => 0
  | .min, t, [] => cupW t
  | .min, _, _ :: _ => 0

/-- The weight of a row. -/
def rowW : List Elementary → List Bool → List Bool → K
  | [], t, b => if t = [] ∧ b = [] then 1 else 0
  | e :: s, t, b => pieceW e (t.take (e.ends true)) (b.take (e.ends false)) *
      rowW s (t.drop (e.ends true)) (b.drop (e.ends false))

/-- The state sum of a word with the colours `t` on top and `b` at the bottom. -/
def wordW : List (List Elementary) → List Bool → List Bool → K
  | [], t, b => if t = b then 1 else 0
  | s :: w, t, b => sumStates (simpleEnds s false) fun m => rowW s t m * wordW w m b

/-- The sum over the colours depends only on the values at lists of the given length. -/
theorem sumStates_congr {k : ℕ} {f g : List Bool → K}
    (h : ∀ x : List Bool, x.length = k → f x = g x) : sumStates k f = sumStates k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    simp only [sumStates]
    rw [ih fun x hx => h (false :: x) (by simp [hx]), ih fun x hx => h (true :: x) (by simp [hx])]

/-- The sum over the colours is additive. -/
theorem sumStates_add (k : ℕ) (f g : List Bool → K) :
    sumStates k (fun x => f x + g x) = sumStates k f + sumStates k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [sumStates, ih]; ring

/-- The sum over the colours commutes with differences. -/
theorem sumStates_sub (k : ℕ) (f g : List Bool → K) :
    sumStates k (fun x => f x - g x) = sumStates k f - sumStates k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [sumStates, ih]; ring

/-- A constant on the left comes out of the sum over the colours. -/
theorem sumStates_mul_left (k : ℕ) (c : K) (f : List Bool → K) :
    sumStates k (fun x => c * f x) = c * sumStates k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [sumStates, ih]; ring

/-- A constant on the right comes out of the sum over the colours. -/
theorem sumStates_mul_right (k : ℕ) (c : K) (f : List Bool → K) :
    sumStates k (fun x => f x * c) = sumStates k f * c := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [sumStates, ih]; ring

/-- The sum of zeros over the colours is zero. -/
theorem sumStates_zero (k : ℕ) : sumStates k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumStates, ih]

/-- Two sums over colours may be exchanged. -/
theorem sumStates_comm (k h : ℕ) (f : List Bool → List Bool → K) :
    sumStates k (fun x => sumStates h (fun y => f x y)) =
      sumStates h (fun y => sumStates k (fun x => f x y)) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [sumStates]
    rw [ih, ih, sumStates_add]

/-- The sum over lists of a total length is the iterated sum over the two parts. -/
theorem sumStates_append (k h : ℕ) (f : List Bool → K) :
    sumStates (k + h) f = sumStates k (fun x => sumStates h (fun y => f (x ++ y))) := by
  induction k generalizing f with
  | zero => simp [sumStates]
  | succ k ih =>
    rw [Nat.add_right_comm k 1 h]
    simp only [sumStates]
    rw [ih, ih]
    rfl

/-- A Kronecker delta picks its term out of the sum over the colours. -/
theorem sumStates_ite {k : ℕ} {x : List Bool} (hx : x.length = k) (f : List Bool → K) :
    sumStates k (fun y => if x = y then f y else 0) = f x := by
  induction k generalizing x f with
  | zero => rw [List.length_eq_zero_iff] at hx; subst hx; simp [sumStates]
  | succ k ih =>
    obtain ⟨a, x, rfl⟩ : ∃ a x', x = a :: x' := by
      cases x with
      | nil => simp at hx
      | cons a x => exact ⟨a, x, rfl⟩
    have hx' : x.length = k := by simpa using hx
    cases a <;> simp [sumStates, ih hx', sumStates_zero]

/-- A Kronecker delta written the other way round picks its term out of the sum. -/
theorem sumStates_ite' {k : ℕ} {x : List Bool} (hx : x.length = k) (f : List Bool → K) :
    sumStates k (fun y => if y = x then f y else 0) = f x := by
  simp only [eq_comm (b := x)]
  exact sumStates_ite hx f

/-- The ends of a row are those of its first piece and of the rest. -/
theorem simpleEnds_cons (e : Elementary) (s : List Elementary) (c : Bool) :
    simpleEnds (e :: s) c = e.ends c + simpleEnds s c := by
  simp [simpleEnds]

/-- A row of vertical strands has one end on each side for every strand. -/
theorem simpleEnds_replicate (l : ℕ) (c : Bool) :
    simpleEnds (List.replicate l Elementary.id) c = l := by
  simp [simpleEnds, Elementary.ends]

/-- The ends of two rows side by side add up. -/
theorem simpleEnds_append' (s s' : List Elementary) (c : Bool) :
    simpleEnds (s ++ s') c = simpleEnds s c + simpleEnds s' c := by
  simp [simpleEnds]

/-- The weight of two rows side by side is the product of their weights. -/
theorem rowW_append {s s' : List Elementary} {t t' b b' : List Bool}
    (ht : t.length = simpleEnds s true) (hb : b.length = simpleEnds s false) :
    rowW (s ++ s') (t ++ t') (b ++ b') = rowW s t b * rowW s' t' b' := by
  induction s generalizing t b with
  | nil =>
    have h1 : t = [] := List.length_eq_zero_iff.1 (by simpa [simpleEnds] using ht)
    have h2 : b = [] := List.length_eq_zero_iff.1 (by simpa [simpleEnds] using hb)
    subst h1 h2; simp [rowW]
  | cons e s ih =>
    rw [simpleEnds_cons] at ht hb
    simp only [List.cons_append, rowW]
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ih (by simp; omega) (by simp; omega)]
    ring

/-- A row of vertical strands weighs one when the colours above and below agree and zero
otherwise. -/
theorem rowW_replicate {l : ℕ} {t b : List Bool} (ht : t.length = l) (hb : b.length = l) :
    rowW (List.replicate l Elementary.id) t b = if t = b then 1 else 0 := by
  induction l generalizing t b with
  | zero =>
    rw [List.length_eq_zero_iff] at ht hb; subst ht hb; simp [rowW]
  | succ l ih =>
    match t, b, ht, hb with
    | x :: t, y :: b, ht, hb =>
      simp only [List.replicate_succ, rowW, Elementary.ends, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, pieceW]
      rw [ih (by simpa using ht) (by simpa using hb)]
      by_cases h₁ : x = y <;> by_cases h₂ : t = b <;> simp [h₁, h₂]

/-- A word in two parts is sliced exactly when the parts are sliced with a common middle. -/
theorem isSliced_append {u v : List (List Elementary)} {b t : ℕ} :
    IsSliced (u ++ v) b t ↔ ∃ k, IsSliced u k t ∧ IsSliced v b k := by
  induction u generalizing t with
  | nil =>
    exact ⟨fun h => ⟨t, rfl, h⟩, fun ⟨k, h1, h2⟩ => by
      have hk : k = t := h1
      subst hk
      exact h2⟩
  | cons s u ih =>
    simp only [List.cons_append, IsSliced, ih]
    exact ⟨fun ⟨h, k, h1, h2⟩ => ⟨k, ⟨h, h1⟩, h2⟩, fun ⟨k, ⟨h, h1⟩, h2⟩ => ⟨h, k, h1, h2⟩⟩

/-- The state sum of a word in two parts is summed over the colours between them. -/
theorem wordW_append {w w' : List (List Elementary)} {k h : ℕ} {t b : List Bool}
    (hw : IsSliced w k h) (ht : t.length = h) :
    wordW (w ++ w') t b = sumStates k fun m => wordW w t m * wordW w' m b := by
  induction w generalizing t h with
  | nil =>
    have hk : k = h := hw
    simp only [List.nil_append, wordW, ite_mul, one_mul, zero_mul]
    rw [sumStates_ite (by omega)]
  | cons s w ih =>
    simp only [List.cons_append, wordW]
    rw [sumStates_congr fun m hm => by rw [ih hw.2 hm, ← sumStates_mul_left], sumStates_comm]
    refine sumStates_congr fun m hm => ?_
    rw [← sumStates_mul_right]
    exact sumStates_congr fun p _ => by ring

/-- Vertical strands on both sides of a row weigh as Kronecker deltas. -/
theorem rowW_pad {l r : ℕ} {s : List Elementary} {x x' y y' t b : List Bool}
    (hx : x.length = l) (hx' : x'.length = l) (hy : y.length = r) (hy' : y'.length = r)
    (ht : t.length = simpleEnds s true) (hb : b.length = simpleEnds s false) :
    rowW (Sliced.pad l r s) (x ++ t ++ y) (x' ++ b ++ y') =
      (if x = x' then 1 else 0) * rowW s t b * (if y = y' then 1 else 0) := by
  rw [Sliced.pad, rowW_append (by rw [simpleEnds_append', simpleEnds_replicate]; simp; omega)
      (by rw [simpleEnds_append', simpleEnds_replicate]; simp; omega),
    rowW_append (by rw [simpleEnds_replicate]; omega) (by rw [simpleEnds_replicate]; omega),
    rowW_replicate hx hx', rowW_replicate hy hy']

/-- Padding adds the strands on both sides to the ends. -/
theorem simpleEnds_pad (l r : ℕ) (s : List Elementary) (c : Bool) :
    simpleEnds (Sliced.pad l r s) c = l + simpleEnds s c + r := by
  simp [Sliced.pad, simpleEnds_append', simpleEnds_replicate, add_assoc]

/-- Vertical strands on both sides of a word weigh as Kronecker deltas. -/
theorem wordW_pad {l r : ℕ} {L : List (List Elementary)} {k h : ℕ} {x x' y y' t b : List Bool}
    (hL : IsSliced L k h)
    (hx : x.length = l) (hx' : x'.length = l) (hy : y.length = r) (hy' : y'.length = r)
    (ht : t.length = h) (_hb : b.length = k) :
    wordW (L.map (Sliced.pad l r)) (x ++ t ++ y) (x' ++ b ++ y') =
      (if x = x' then 1 else 0) * wordW L t b * (if y = y' then 1 else 0) := by
  induction L generalizing x y t h with
  | nil =>
    have hk : k = h := hL
    simp only [List.map_nil, wordW]
    have key : x ++ t ++ y = x' ++ b ++ y' ↔ x = x' ∧ t = b ∧ y = y' := by
      refine ⟨fun hc => ?_, fun ⟨h₁, h₂, h₃⟩ => by rw [h₁, h₂, h₃]⟩
      obtain ⟨hc₁, hc₂⟩ := List.append_inj' hc (by omega)
      obtain ⟨hc₁, hc₃⟩ := List.append_inj hc₁ (by omega)
      exact ⟨hc₁, hc₃, hc₂⟩
    rw [if_congr key rfl rfl]
    by_cases h₁ : x = x' <;> by_cases h₂ : t = b <;> by_cases h₃ : y = y' <;>
      simp [h₁, h₂, h₃]
  | cons s L ih =>
    obtain ⟨hs, hL⟩ := hL
    simp only [List.map_cons, wordW, simpleEnds_pad]
    rw [sumStates_append, sumStates_append]
    calc _ = sumStates l fun p => sumStates (simpleEnds s false) fun m => sumStates r fun p' =>
          ((if x = p then 1 else 0) * rowW s t m * (if y = p' then 1 else 0)) *
            ((if p = x' then 1 else 0) * wordW L m b * (if p' = y' then 1 else 0)) := by
          refine sumStates_congr fun p hp => sumStates_congr fun m hm =>
            sumStates_congr fun p' hp' => ?_
          rw [rowW_pad hx hp hy hp' (ht.trans hs.symm) hm, ih hL hp hp' hm]
      _ = sumStates l fun p => if x = p then (if p = x' then
            sumStates (simpleEnds s false) (fun m => sumStates r fun p' => if y = p' then
              rowW s t m * wordW L m b * (if p' = y' then 1 else 0) else 0) else 0) else 0 := by
          refine sumStates_congr fun p _ => ?_
          by_cases h₁ : x = p
          · subst h₁
            by_cases h₂ : x = x'
            · simp only [h₂, if_true]
              refine sumStates_congr fun m _ => sumStates_congr fun p' _ => ?_
              by_cases h₃ : y = p' <;> simp [h₃]
            · simp [h₂, sumStates_zero]
          · simp [h₁, sumStates_zero]
      _ = _ := by
          rw [sumStates_ite hx, sumStates_congr fun m _ => sumStates_ite hy _,
            sumStates_mul_right]
          by_cases h₂ : x = x' <;> simp [h₂]

/-- The state sum of a local diagram between other rows is linear in that of the diagram. -/
theorem wordW_context {u v L : List (List Elementary)} {n l r k h : ℕ} {t b : List Bool}
    (hu : IsSliced u (l + h + r) n) (hL : IsSliced L k h) (ht : t.length = n) :
    wordW (u ++ L.map (Sliced.pad l r) ++ v) t b =
      sumStates l fun x => sumStates h fun m => sumStates r fun y => sumStates k fun m' =>
        wordW u t (x ++ m ++ y) * wordW L m m' * wordW v (x ++ m' ++ y) b := by
  have hLp : IsSliced (L.map (Sliced.pad l r)) (l + k + r) (l + h + r) := by
    clear hu
    induction L generalizing h with
    | nil => have hk : k = h := hL; subst hk; exact rfl
    | cons s L ih =>
      refine ⟨?_, ?_⟩
      · rw [simpleEnds_pad, hL.1]
      · rw [simpleEnds_pad]; exact ih hL.2
  rw [List.append_assoc, wordW_append hu ht, sumStates_append, sumStates_append]
  refine sumStates_congr fun x hx => sumStates_congr fun m hm => sumStates_congr fun y hy => ?_
  rw [wordW_append hLp (by simp [List.length_append]; omega), sumStates_append, sumStates_append]
  calc _ = wordW u t (x ++ m ++ y) * sumStates l (fun x' => if x = x' then
        sumStates k (fun m' => sumStates r fun y' => if y = y' then
          wordW L m m' * wordW v (x' ++ m' ++ y') b else 0) else 0) := by
        congr 1
        refine sumStates_congr fun x' hx' => ?_
        by_cases h₁ : x = x'
        · rw [if_pos h₁]
          refine sumStates_congr fun m' hm' => sumStates_congr fun y' hy' => ?_
          rw [wordW_pad hL hx hx' hy hy' hm hm']
          by_cases h₂ : y = y' <;> simp [h₁, h₂]
        · rw [if_neg h₁]
          rw [sumStates_congr fun m' hm' => sumStates_congr fun y' hy' => by
            rw [wordW_pad hL hx hx' hy hy' hm hm', if_neg h₁, zero_mul, zero_mul, zero_mul]]
          simp [sumStates_zero]
    _ = _ := by
        rw [sumStates_ite hx, sumStates_congr fun m' _ => sumStates_ite hy _, ← sumStates_mul_left]
        exact sumStates_congr fun m' _ => by ring

end TangleEval
