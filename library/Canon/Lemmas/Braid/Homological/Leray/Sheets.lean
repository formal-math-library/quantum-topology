import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Sheets of the Lawrence–Krammer cover over pairs of chambers

Let the disc carry `n` punctures on the real axis.  The vertical lines through the punctures
and the real axis cut the plane into `2 (n + 1)` *chambers*: a chamber is a pair of a sign
(`true` for the upper half plane) and of the index `k` of a vertical strip, the strip that has
exactly `k` punctures on its left.  Over the ordered pairs of points `(x, y)` with `x` and `y`
in two given chambers, the Lawrence–Krammer cover is a disjoint union of contractible sheets.
This file names the sheets by integers and records, as functions on these names, what happens
to a sheet when the second point is allowed to move in a whole half plane or in a whole strip,
when the two points are exchanged by the covering transformation `t`, and under the covering
transformation `q`.  The functions are those given by the branches of the logarithms described
at `Braid.Leray.Sheet`; nothing is proved about the cover here.

## Main definitions

* `Braid.Leray.Chamber n`, `Braid.Leray.Sheet n`: chambers and names of sheets.
* `Braid.Leray.Sheet.toHalf`, `Braid.Leray.Sheet.toStrip`: the sheet that contains a given sheet
  when the second point moves in a half plane, in a strip.
* `Braid.Leray.Sheet.swap`, `Braid.Leray.Sheet.shift`: the action of the covering
  transformations `t` and `q` on the sheets.
* `Braid.Leray.sheetKernel n`: the group of the finite integral combinations of sheets that
  vanish when either point is allowed to move in a half plane or in a strip.
-/

namespace Braid

namespace Leray

/-- A chamber of the plane cut by the real axis and by the vertical lines through `n` real
punctures: the pair of a sign, `true` for the upper and `false` for the lower half plane, and
of the index `k` of a vertical strip, the one with exactly `k` punctures on its left. -/
abbrev Chamber (n : ℕ) : Type :=
  Bool × Fin (n + 1)

/-- The name `(α, β, a, b)` of a sheet of the cover over the ordered pairs `(x, y)` with `x` in
the chamber `α` and `y` in the chamber `β`.  With `u` and `w` the logarithms of
`∏ (x - p) (y - p)` and of `x - y` at a point of the sheet, `2 π i a` is the difference of `u`
and of the sum of the principal logarithms of the numbers `x - p` and `y - p`, and, for
`α ≠ β`, `2 π i b` is the difference of `w` and of the following logarithm of `x - y`: if the
strips of `α` and `β` differ, it is `Log (x - y)` when `x` is to the right of `y` and
`Log (y - x) + π i` otherwise; if the strips agree, it is `Log (x - y)` when `x` is above `y`
and `Log (y - x) + π i` otherwise.  For `α = β` the sheet is named by `a` alone and `b = 0`. -/
abbrev Sheet (n : ℕ) : Type :=
  Chamber n × Chamber n × ℤ × ℤ

/-- The names of the sheets over the pairs `(x, y)` with `x` in a chamber and `y` in a half
plane. -/
abbrev HalfSheet (n : ℕ) : Type :=
  Chamber n × Bool × ℤ × ℤ

/-- The names of the sheets over the pairs `(x, y)` with `x` in a chamber and `y` in a vertical
strip. -/
abbrev StripSheet (n : ℕ) : Type :=
  Chamber n × Fin (n + 1) × ℤ × ℤ

namespace Sheet

variable {n : ℕ}

/-- A name is valid when its second integer vanishes if the two chambers agree. -/
def IsValid (j : Sheet n) : Prop :=
  j.1 = j.2.1 → j.2.2.2 = 0

/-- The sheet over `chamber × half plane` that contains a given sheet over
`chamber × chamber`.  If the two chambers lie in the same half plane the second integer is
forgotten; otherwise it is kept, except that it drops by one when the first point is below and
to the right of the second: there the two logarithms of `x - y` differ by `2 π i`. -/
def toHalf (j : Sheet n) : HalfSheet n :=
  (j.1, j.2.1.1, j.2.2.1,
    if j.1.1 = j.2.1.1 then 0
    else if j.2.1.2 < j.1.2 ∧ j.1.1 = false then j.2.2.2 - 1 else j.2.2.2)

/-- The sheet over `chamber × strip` that contains a given sheet over `chamber × chamber`.
The first integer is now counted from the branch of the logarithm of `∏ (y - p)` on the strip,
which on the lower half of the strip `l` exceeds the sum of the principal logarithms by
`2 π i (n - l)`; the second integer is forgotten if the two chambers lie in the same strip. -/
def toStrip (j : Sheet n) : StripSheet n :=
  (j.1, j.2.1.2, if j.2.1.1 = false then j.2.2.1 - ((n : ℤ) - (j.2.1.2 : ℕ)) else j.2.2.1,
    if j.1.2 = j.2.1.2 then 0 else j.2.2.2)

/-- The action on the sheets of the covering transformation `t`, which exchanges the two
points: the chambers are exchanged, and the second integer grows by one if the first chamber
comes before the second, the chambers being ordered by their strips and, in one strip, the
lower chamber before the upper one. -/
def swap (j : Sheet n) : Sheet n :=
  (j.2.1, j.1, j.2.2.1,
    if j.1.2 < j.2.1.2 ∨ (j.1.2 = j.2.1.2 ∧ j.1.1 = false ∧ j.2.1.1 = true) then j.2.2.2 + 1
    else j.2.2.2)

/-- The action on the sheets of the covering transformation `q`: the first integer grows by
one. -/
def shift (j : Sheet n) : Sheet n :=
  (j.1, j.2.1, j.2.2.1 + 1, j.2.2.2)

end Sheet

/-- The group of the finite integral combinations of valid sheets over the pairs of chambers
whose images vanish in the combinations of sheets over `chamber × half plane` and over
`chamber × strip`, and likewise after the exchange of the two points. -/
def sheetKernel (n : ℕ) : AddSubgroup (Sheet n →₀ ℤ) where
  carrier := {c | (∀ j ∈ c.support, j.IsValid) ∧ c.mapDomain Sheet.toHalf = 0 ∧
    c.mapDomain Sheet.toStrip = 0 ∧ (c.mapDomain Sheet.swap).mapDomain Sheet.toHalf = 0 ∧
    (c.mapDomain Sheet.swap).mapDomain Sheet.toStrip = 0}
  zero_mem' := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
    · simp at hj
    all_goals simp
  add_mem' := by
    rintro c d ⟨hc, hc1, hc2, hc3, hc4⟩ ⟨hd, hd1, hd2, hd3, hd4⟩
    refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hj) with h | h
      · exact hc j h
      · exact hd j h
    · rw [Finsupp.mapDomain_add, hc1, hd1, add_zero]
    · rw [Finsupp.mapDomain_add, hc2, hd2, add_zero]
    · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, hc3, hd3, add_zero]
    · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, hc4, hd4, add_zero]
  neg_mem' := by
    rintro c ⟨hc, hc1, hc2, hc3, hc4⟩
    have key : ∀ {α β : Type} (f : α → β) (x : α →₀ ℤ),
        Finsupp.mapDomain f (-x) = -Finsupp.mapDomain f x := fun f x =>
      map_neg (Finsupp.mapDomain.addMonoidHom f) x
    refine ⟨fun j hj => hc j (by simpa using hj), ?_, ?_, ?_, ?_⟩
    · rw [key, hc1, neg_zero]
    · rw [key, hc2, neg_zero]
    · rw [key, key, hc3, neg_zero]
    · rw [key, key, hc4, neg_zero]

end Leray

end Braid
