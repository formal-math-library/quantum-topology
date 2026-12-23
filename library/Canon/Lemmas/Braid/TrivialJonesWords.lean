import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# Braid words on eight strands whose closures have the Jones polynomial of an unlink

The words of this file close to links of two components that are not split although their Jones
polynomial is that of the unlink of two components.  They are closed-braid forms of satellites of
the Hopf link in the manner of Eliahou, Kauffman and Thistlethwaite: the two twist regions
`σ₄ ^ a` and `σ₄ ^ (-b)` sit on two parallel strands, so that the whole family lives in the braid
group on eight strands.

A braid word on eight strands is a list of letters `(i, true)` for the generator `σ i` and
`(i, false)` for its inverse, with `i : Fin (8 - 1)` counted from `0`.

## Main definitions

* `Braid.TrivialJones.coreWord a b`: the word `P σ₄ ^ a σ₅⁻¹ σ₄ ^ (-b) S`, for two fixed words
  `P = headWord` and `S = tailWord`.
* `Braid.TrivialJones.blockWord n`: the word `C (coreWord (n + 1) (n + 2)) C⁻¹`; the conjugation
  by `C = conjWord` brings the two strands of the trefoil component of the closure to the first
  and to the last place.
-/

namespace Braid

namespace TrivialJones

/-- The first part `P` of the words of the family, nineteen letters. -/
def headWord : List (Fin (8 - 1) × Bool) :=
  [(0, false), (1, false), (2, false), (3, true), (4, true), (5, false), (6, false), (5, true),
    (4, true), (3, true), (2, true), (1, true), (3, false), (0, true), (4, false), (3, false),
    (3, false), (2, false), (3, false)]

/-- The last part `S` of the words of the family, seventeen letters. -/
def tailWord : List (Fin (8 - 1) × Bool) :=
  [(3, true), (5, true), (2, true), (5, true), (1, false), (6, true), (2, false), (3, false),
    (4, false), (5, true), (4, false), (3, true), (2, true), (1, true), (3, false), (4, false),
    (3, false)]

/-- The word `P σ₄ ^ a σ₅⁻¹ σ₄ ^ (-b) S` on eight strands.  Its closure has the Jones polynomial
of the unlink of two components when `b = a + 1` and when `a = b + 1`, and that of the unlink of
three components when `a = b`. -/
def coreWord (a b : ℕ) : List (Fin (8 - 1) × Bool) :=
  headWord ++ List.replicate a (4, true) ++ [(5, false)] ++ List.replicate b (4, false) ++
    tailWord

/-- The word `C = σ₀ σ₁ σ₂ σ₃ σ₆ σ₅` by which the words of the family are conjugated. -/
def conjWord : List (Fin (8 - 1) × Bool) :=
  [(0, true), (1, true), (2, true), (3, true), (6, true), (5, true)]

/-- The inverse `C⁻¹ = σ₅⁻¹ σ₆⁻¹ σ₃⁻¹ σ₂⁻¹ σ₁⁻¹ σ₀⁻¹` of `conjWord`. -/
def conjInvWord : List (Fin (8 - 1) × Bool) :=
  [(5, false), (6, false), (3, false), (2, false), (1, false), (0, false)]

/-- The word `C P σ₄ ^ (n + 1) σ₅⁻¹ σ₄ ^ (-(n + 2)) S C⁻¹` on eight strands.  Its closure is a
link of two components, a trefoil through the first and the last strand at the top of the braid
and a knot through the other six strands. -/
def blockWord (n : ℕ) : List (Fin (8 - 1) × Bool) :=
  conjWord ++ coreWord (n + 1) (n + 2) ++ conjInvWord

end TrivialJones

end Braid
