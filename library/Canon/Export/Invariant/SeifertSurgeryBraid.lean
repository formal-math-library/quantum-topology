import Canon.Braid.Pure
import Mathlib.Algebra.Group.Commutator

/-!
# The surgery link of Seifert type as the closure of a pure braid

A surgery link of Seifert type over an oriented base of genus `h` consists of a central unknot,
one linear chain for each leg and `h` handles. A chain is a run of unknots, the first linked once
with the central one and each with the next, framed by the integers of the leg. A handle is a pair
of unknots which with the central one form Borromean rings, both framed `0`; the centre has
any integer as its framing.
This is the closure of a pure braid on `1 + m + 2 * h` strands, for `m` the number of entries of
the legs: the strand `0` is the centre, then come the legs one after another, then the handles.

## Main definitions

* `Export.seifertSurgeryFraming`: the framing of each strand.
* `Export.seifertSurgeryBraid`: the pure braid.
-/

namespace Export

open Braid
open scoped commutatorElement

/-- The full twist of the strands numbered `s` and `t` on `n` strands, positions out of range
counting as the trivial braid. -/
def fullTwistAt (n s t : ℕ) : BraidGroup n :=
  if h : s < n ∧ t < n then PureBraidGroup.A ⟨s, h.1⟩ ⟨t, h.2⟩ else 1

/-- The linear chain of `l` strands at the positions after `o`: the first makes a full twist with
the strand `0` and each later one with the one before it. -/
def legBraid (n o l : ℕ) : BraidGroup n :=
  ((List.range l).map fun j => fullTwistAt n (if j = 0 then 0 else o + j) (o + j + 1)).prod

/-- The chains of the lengths listed, the first at the positions after `o`. -/
def legsBraid (n : ℕ) : List ℕ → ℕ → BraidGroup n
  | [], _ => 1
  | l :: ls, o => legBraid n o l * legsBraid n ls (o + l)

/-- The `h` handles, each a commutator of the full twists of two strands with the strand `0`, the
first at the positions after `o`. -/
def handlesBraid (n : ℕ) : ℕ → ℕ → BraidGroup n
  | 0, _ => 1
  | h + 1, o =>
    ⁅fullTwistAt n 0 (o + 1), fullTwistAt n 0 (o + 2)⁆ * handlesBraid n h (o + 2)

/-- The framings of the surgery link of Seifert type with the legs `cs`, `h` handles and the central
framing `b`, strand by strand: `b` for the central unknot, then the integers of the legs, one leg
after another and each from the centre outwards, then `0` for the two strands of each handle.
Without handles they are the weights of a star-shaped plumbing graph.

See more: gukov-manolescu-two-variable-series p.15
Convention: a leg is any list of framings, so the page's arm with the continued fraction `k₁, …, k_s` is the leg `-k₁, …, -k_s`; the page's base, the sphere, is `h = 0`, and each handle of another base adds two unknots framed `0`. -/
def seifertSurgeryFraming (cs : List (List ℤ)) (h : ℕ) (b : ℤ) :
    Fin (1 + cs.flatten.length + 2 * h) → ℤ :=
  fun p => (b :: cs.flatten).getD p.val 0

/-- The pure braid whose closure is the surgery link of Seifert type with the legs `cs` and `h`
handles: the strand `0` is the central unknot; the strands of a leg follow one another, the first
making one positive full twist with the centre and each later one with the one before it; each
handle is a pair of strands entering by the commutator of their full twists with the centre, so
that the three closed strands form Borromean rings.

See more: standard textbooks
Convention: `PureBraidGroup.A s t` is the positive full twist of two strands; the framings are not in the braid but are `Export.seifertSurgeryFraming`, each strand closing to an unknot. -/
def seifertSurgeryBraid (cs : List (List ℤ)) (h : ℕ) :
    BraidGroup (1 + cs.flatten.length + 2 * h) :=
  legsBraid _ (cs.map List.length) 0 * handlesBraid _ h cs.flatten.length

end Export
