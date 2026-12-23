/-
The rows of many directed discs of knot diagrams at once.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Directions
import Canon.JonesUnknot.Proofs.Halves.Lanes.Vectors
import Canon.JonesUnknot.Proofs.Halves.Rows

/-!
# Rows of many discs at once

The vectors of many discs, one in each lane, are multiplied by the factors of their crossings.  For
each pattern of directions on a rim with six places this gives the rows of all discs with this
pattern.  They are read from the place from where the pattern is one of three.

* `RefinedNotions.Lanes.pick`: a product with a power of an element, which is another one in each lane.
* `RefinedNotions.JonesUnknot.Lanewise.Holds.hasRow`: the row of the disc in a lane.
* `RefinedNotions.JonesUnknot.Lanewise.Holds.hasRow_turnedRow`: the same for the disc, read from the
  place from where it has one of three patterns.
-/

namespace RefinedNotions

namespace Lanes

variable {E : Type} (L : Lanes E) (T : E → E)

/-- The function `T` is applied to `a`, as many times as there are masks before the first one that
has the lane. -/
def pick (ms : List ℕ) : E → E := ms.rec (fun _ => L.zero) fun m _ f a => L.select m a (f (T a))

/-- The lanes that belong to two masks of a list. -/
def repeated : List ℕ → ℕ
  | [] => 0
  | m :: ms => repeated ms ||| (m &&& ms.foldr (· ||| ·) 0)

variable {L T} {S : Type*} {val : E → ℕ → S} {j : ℕ}

/-- The lanes that belong to one mask of a list. -/
theorem testBit_foldr_or {ms : List ℕ} :
    (ms.foldr (· ||| ·) 0).testBit j = ms.any fun m => m.testBit j := by
  induction ms with
  | nil => simp
  | cons m ms ih => rw [List.foldr_cons, Nat.testBit_or, ih, List.any_cons]

/-- The element in a lane that belongs to one mask only. -/
theorem val_pick (hL : L.Selects val) (hj : j < L.width) : ∀ {ms : List ℕ} {i : ℕ} (a : E),
    (repeated ms).testBit j = false → (ms.getD i 0).testBit j →
      val (L.pick T ms a) j = val (T^[i] a) j
  | [], i, a, _, hi => by simp at hi
  | m :: ms, i, a, h, hi => by
    rw [repeated, Nat.testBit_or, Nat.testBit_and, testBit_foldr_or, Bool.or_eq_false_iff] at h
    refine (hL m a (pick L T ms (T a)) j hj).trans ?_
    cases i with
    | zero => exact if_pos hi
    | succ i =>
      rw [List.getD_cons_succ] at hi
      have h1 : ms.any fun m => m.testBit j := by
        refine List.any_eq_true.2 ⟨ms.getD i 0, ?_, hi⟩
        by_cases hl : i < ms.length
        · exact List.getD_eq_getElem _ _ hl ▸ List.getElem_mem hl
        · rw [List.getD_eq_default _ _ (not_lt.1 hl)] at hi
          simp at hi
      rw [h1, Bool.and_true] at h
      rw [if_neg (by rw [h.2]; exact Bool.false_ne_true), val_pick hL hj _ h.1 hi,
        Function.iterate_succ_apply]

end Lanes

namespace JonesUnknot

open Disc Lanes

variable {E : Type} {L : Lanes E} {S : Type*} [CommRing S] {x : Sˣ} {val : E → ℕ → S} {A : Disc}
  {s : ℕ → E} {s' : ℕ → ℕ} {j n : ℕ} {u : ℕ → Bool} {T : E → E}

/-- **The row of the disc in a lane**, but for its sign, if the lane belongs to one number of
negative crossings only and `T` is the product with `x⁻³`. -/
theorem Lanewise.Holds.hasRow (h : Holds x val A s j) (hL : L.Selects val) (hj : j < L.width)
    (hc : Directions.Covers L.width A s' j) (hu : A.IsDirected u) (hA : A.IsWellFormed)
    (hn : A.size < n) (hT : ∀ a, x ^ 3 * val (T a) j = val a j) {k : ℕ}
    (hk : Directions.index (A.rim.map u) = k)
    (h1 : (repeated (parts L.width (s' k) n)).testBit j = false) :
    A.HasRow u x fun κ =>
      (-1) ^ A.size * val (L.pick T (parts L.width (s' k) n) (s (keys.idxOf κ))) j := by
  subst hk
  obtain ⟨-, h2⟩ := hc u hu
  have h3 := Directions.negative_le hA u
  have hx : ∀ i a, (x : S) ^ (3 * i) * val (T^[i] a) j = val a j := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro a
      rw [Function.iterate_succ_apply', mul_add, mul_one, pow_add, mul_assoc, hT, ih]
  have h4 : ((parts L.width (s' (Directions.index (A.rim.map u))) n).getD
      (A.negative u) 0).testBit j := by
    rw [parts, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      testBit_low, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight, mul_comm]
    exact h2
  refine HasVector.congr h fun κ _ => ?_
  beta_reduce
  rw [val_pick hL hj _ h1 h4, ← hx (A.negative u) (s (keys.idxOf κ)), neg_pow ((x⁻¹ : Sˣ) : S)]
  have h5 : ((-1 : S) ^ A.size) * (-1) ^ A.size = 1 := by rw [← mul_pow]; simp
  linear_combination (-((x⁻¹ : Sˣ) : S) ^ A.size * x ^ (3 * A.negative u) *
    val (T^[A.negative u] (s (keys.idxOf κ))) j) * h5

/-- The place from where a rim with six places has one of the three patterns `010101`, `001011` and
`000111`, up to reversal, for each number of a pattern. -/
def Lanewise.patternPlaces : List ℕ := [0, 0, 0, 1, 1, 5, 2, 3, 0, 2, 4, 0, 0]

/-- From these places the patterns have the numbers of the three patterns. -/
theorem Lanewise.index_rotate_patternPlaces : ∀ P ∈ Directions.allPatterns, P.length = 6 →
    Directions.index (P.rotate (item 0 patternPlaces (Directions.index P))) ∈ [8, 11, 12] ∧
      item 0 patternPlaces (Directions.index P) < 6 := by
  decide +kernel

variable (L T) in
/-- The coefficients of the discs with six places on their rims and the directions with the number
`k`, read from the place from where they have one of the three patterns. -/
def Lanewise.turnedRow (n : ℕ) (s : ℕ → E) (s' : ℕ → ℕ) (k i : ℕ) : E :=
  L.pick T (parts L.width (s' k) n) (call s ((item 0 patternPlaces k).rec i fun _ i =>
    item 0 turnTable i))

/-- **The row of the disc in a lane**, read from the place from where it has one of the three
patterns. -/
theorem Lanewise.Holds.hasRow_turnedRow (h : Holds x val A s j) (hL : L.Selects val)
    (hj : j < L.width) (hc : Directions.Covers L.width A s' j) (hu : A.IsDirected u)
    (hA : A.IsWellFormed) (hnd : A.rim.Nodup) (h6 : A.rim.length = 6) (hn : A.size < n)
    (hT : ∀ a, x ^ 3 * val (T a) j = val a j) {k : ℕ} (hk : Directions.index (A.rim.map u) = k)
    (h1 : (repeated (parts L.width (s' k) n)).testBit j = false) :
    Directions.index ((A.rotate (item 0 patternPlaces k)).rim.map u) ∈ [8, 11, 12] ∧
      (A.rotate (item 0 patternPlaces k)).HasRow u x fun κ => (-1) ^ A.size *
        val (turnedRow L T n s s' k (keys.idxOf κ)) j := by
  have hp : ∀ p < 6, ∀ κ ∈ matchings 6, keys.idxOf (turnBack 6 p κ) =
      p.rec (keys.idxOf κ) fun _ i => item 0 turnTable i := by decide +kernel
  have h3 := index_rotate_patternPlaces _ (Directions.mem_allPatterns (hc u hu).1) (by simpa)
  rw [← List.map_rotate, Directions.index_map, Directions.index_map, ← List.map_rotate, hk] at h3
  refine ⟨h3.1, HasVector.congr ((h.hasRow hL hj hc hu hA hn hT hk h1).rotate hA hnd
    (h6 ▸ h3.2)) fun κ hκ => ?_⟩
  rw [show (A.rotate _).rim.length = A.rim.length from List.length_rotate _ _, h6] at hκ
  beta_reduce
  rw [turnedRow, call_eq, ← hp _ h3.2 κ hκ, h6]

end JonesUnknot

end RefinedNotions
