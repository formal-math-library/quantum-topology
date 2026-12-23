import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# Short ways of a strand

A strand that is the upper one, or the lower one, at some visits in a row can be laid anew through
the faces of the shadow.

* `RefinedNotions.JonesUnknot.Way`: a way through the faces of a shadow that crosses some arcs.
* `RefinedNotions.JonesUnknot.IsShortWay`: a way for a strand that crosses fewer arcs than the strand.
-/

namespace RefinedNotions.JonesUnknot

open VolumeConjecture.Expansion.SignedWord

/-- The ends `x` and `y` lie on one face of a shadow: from `x` one comes to `y` round the face. -/
def OnOneFace (p : List ℕ) (t : List Bool) (x y : ℕ) : Prop := ∃ i, (faceStep p t)^[i] x = y

/-- A way through the faces of a shadow, from that of the end `x` to that of the end `y`, which
crosses `m` arcs. -/
inductive Way (p : List ℕ) (t : List Bool) : ℕ → ℕ → ℕ → Prop
  | stay {x y : ℕ} : OnOneFace p t x y → Way p t 0 x y
  | cross {m x y z : ℕ} : OnOneFace p t x z → Way p t m (shadowArc p.length z) y →
      Way p t (m + 1) x y

/-- **A short way of a strand** in the word of a shadow with upper strands.  The strand makes the
`k` visits from the position `i` on, is the upper one at all of them or the lower one at all of
them, and does not cross itself.  The way leads from the arc before these visits to the arc behind
them, the ends `x` and `y` belonging to these arcs, and it crosses fewer than `k` arcs. -/
structure IsShortWay (p : List ℕ) (t o : List Bool) (i k m x y : ℕ) : Prop where
  lt_length : i < p.length
  lt : m < k
  agree : ∀ r < k, (ofShadow p t o).word.getD ((i + r) % p.length) 0 % 2 =
    (ofShadow p t o).word.getD i 0 % 2
  ne : ∀ r < k, ∀ s < k, p.getD ((i + r) % p.length) 0 ≠ (i + s) % p.length
  start : x = 2 * i ∨ x = shadowArc p.length (2 * i)
  stop : y = 2 * ((i + k - 1) % p.length) + 1 ∨
    y = shadowArc p.length (2 * ((i + k - 1) % p.length) + 1)
  way : Way p t m x y

end RefinedNotions.JonesUnknot
