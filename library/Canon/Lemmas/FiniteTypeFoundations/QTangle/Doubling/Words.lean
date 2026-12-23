/-
The letters of words with marks, without the marks and doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.Basic
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Whisker

/-!
# Words with marks

The letters of a word with marks, without the marks and with the marked letters doubled, and the
letter of which a letter of the doubled word is a copy.
-/

namespace FiniteTypeFoundations

open Kontsevich
open Autonomous.WordCat (Slab Gen IsPath)
open TangleB (RibbonCat)

theorem markedSigns_one : markedSigns 1 = [] := rfl

theorem markedSigns_of (s : Bool × Bool) : markedSigns (.of s) = [(!s.1, s.2)] := rfl

theorem markedSigns_mul (u v : NonAssocWord (Bool × Bool)) :
    markedSigns (u * v) = markedSigns u ++ markedSigns v := by
  rw [markedSigns, NonAssocWord.toList_toFreeMonoid_mul, List.map_append]
  rfl

/-- A property of words with marks. -/
theorem markedWord_induction {P : NonAssocWord (Bool × Bool) → Prop} (h1 : P 1)
    (hof : ∀ s, P (.of s)) (hmul : ∀ u v, P u → P v → P (u * v)) (w : NonAssocWord (Bool × Bool)) :
    P w := by
  refine WithOne.cases_on w h1 fun u => ?_
  induction u using FreeMagma.recOnMul with
  | ih1 s => exact hof s
  | ih2 u v hu hv => exact hmul _ _ hu hv

/-- The signs of a word without marks. -/
theorem boundarySigns_plainWord (w : NonAssocWord (Bool × Bool)) :
    boundarySigns (plainWord w) = (markedSigns w).map Prod.fst := by
  induction w using markedWord_induction with
  | h1 => rfl
  | hof s => rfl
  | hmul u v hu hv =>
    rw [map_mul, boundarySigns_mul, hu, hv, markedSigns_mul, List.map_append]

/-- The signs of a word with the marked letters doubled. -/
theorem boundarySigns_doubleWord (w : NonAssocWord (Bool × Bool)) :
    boundarySigns (doubleWord w) = (markedSigns w).flatMap copies := by
  induction w using markedWord_induction with
  | h1 => rfl
  | hof s =>
    rcases s with ⟨s, _ | _⟩ <;> rfl
  | hmul u v hu hv =>
    rw [map_mul, boundarySigns_mul, hu, hv, markedSigns_mul, List.flatMap_append]

/-- The letters on the left come from the left. -/
theorem source_append_left {l l' : List (Bool × Bool)} {i : ℕ}
    (hi : i < (l.flatMap copies).length) : source (l ++ l') i = source l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons s l ih =>
    simp only [List.cons_append, source]
    split_ifs with h
    · rfl
    · rw [List.flatMap_cons, List.length_append] at hi
      rw [ih (by omega)]

/-- The letters on the right come from the right. -/
theorem source_append_right (l l' : List (Bool × Bool)) (i : ℕ) :
    source (l ++ l') ((l.flatMap copies).length + i) = l.length + source l' i := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.cons_append, source, List.flatMap_cons, List.length_append, if_neg (by omega),
      Nat.add_assoc, Nat.add_sub_cancel_left, ih, List.length_cons]
    omega

end FiniteTypeFoundations
