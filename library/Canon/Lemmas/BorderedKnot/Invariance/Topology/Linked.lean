/-
Words of slabs with all their points on one strand.
-/
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# Linked words of slabs

A set of points of the lines of a word of slabs respects the word when it holds both ends of each
strand of every slab or neither.  A word is linked when such a set holds all points or none, as
for the word of a knot diagram.

This file contains auxiliary definitions only.
-/

open Autonomous.WordCat TangleB

namespace BorderedKnot

/-- The two ends of every strand of the slab `s`, lying between the lines `k` and `k + 1`, are
both in `Z` or neither is. -/
def RespectsSlab (Z : ℕ → ℕ → Prop) (k : ℕ) (s : Slab RibbonCat.sig) : Prop :=
  (∀ i < s.left.length, Z k i ↔ Z (k + 1) i) ∧
    (∀ i < s.right.length,
      Z k (s.left.length + s.gen.dom.length + i) ↔
        Z (k + 1) (s.left.length + s.gen.cod.length + i)) ∧
    match s.gen with
    | .box _ => (Z k s.left.length ↔ Z (k + 1) (s.left.length + 1)) ∧
        (Z k (s.left.length + 1) ↔ Z (k + 1) s.left.length)
    | .cup _ => Z (k + 1) s.left.length ↔ Z (k + 1) (s.left.length + 1)
    | .cap _ => Z k s.left.length ↔ Z k (s.left.length + 1)

/-- The points of the lines of a path from the empty line: line `k` lies above `k` slabs. -/
def IsPoint (W : List (Slab RibbonCat.sig)) (k i : ℕ) : Prop :=
  ∃ l, k ≤ W.length ∧ IsPath [] (W.take k) l ∧ i < l.length

/-- All points of the word lie on one strand. -/
def IsLinked (W : List (Slab RibbonCat.sig)) : Prop :=
  ∀ Z : ℕ → ℕ → Prop, (∀ k s, W[k]? = some s → RespectsSlab Z k s) →
    ∀ k i k' i', IsPoint W k i → IsPoint W k' i' → (Z k i ↔ Z k' i')

end BorderedKnot
