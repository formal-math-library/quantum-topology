/-
Insertion of a straight string into a string link.
-/
import Canon.Knot.DiscStringLink.HomotopyClass

/-!
# Insertion of a straight string

To adjoin the vertical string over a point to a string link over the other points, the string link
is first moved off an arc from that point to the circle.  The complement of such an arc in the
disc is again a disc, so the class of the result is well defined.

## Main definitions

* `DiscStringLink.IsEscapeArc p i α`: the arc `α` runs from `p i` to the circle, off the other
  points.
* `DiscStringLink.HomotopyClass.IsStraightInsertion i α τ u`: the class `u` arises from `τ` by
  adjoining the straight `i`-th string.
-/

open Set unitInterval

noncomputable section

namespace DiscStringLink

variable {n : ℕ}

/-- The arc `α` is an escape arc of the `i`-th point: it is embedded, starts at `p i`, ends on the
unit circle, stays otherwise in the open disc and passes through no other point.

See more: Habegger–Lin 1990, §1
-/
def IsEscapeArc (p : Fin n ↪ openDisc) (i : Fin n) (α : C(I, ℂ)) : Prop :=
  α 0 = (p i : ℂ) ∧ ‖α 1‖ = 1 ∧ (∀ t, t ≠ 1 → ‖α t‖ < 1) ∧ Function.Injective α ∧
    ∀ j, j ≠ i → ∀ t, α t ≠ (p j : ℂ)

/-- The class `u` is obtained from the class `τ` of a string link over the points other than
`p i` by adjoining the straight `i`-th string `{p i} × [0, 1]` along the arc `α`, which runs from
`p i` to the circle (`DiscStringLink.IsEscapeArc`): some string link of the class `u` has this
`i`-th string, its other strings stay off the wall over `α`, and deleting the `i`-th string leaves
a member of the class `τ`.

See more: cdm-vassiliev-book p.378
See more: kotorii-mizusawa-implementation-habegger-lin p.2
Convention: adjoining a straight string is well defined only for representatives kept off an arc from its point to the circle, so such an arc is part of the data; different arcs give sections that differ by conjugation. -/
def HomotopyClass.IsStraightInsertion {p : Fin (n + 1) ↪ openDisc} (i : Fin (n + 1))
    (α : C(I, ℂ)) (τ : HomotopyClass (i.succAboveEmb.trans p)) (u : HomotopyClass p) : Prop :=
  IsEscapeArc p i α ∧ ∃ γ : DiscStringLink p, γ.IsStraight i ∧
    (∀ j, j ≠ i → ∀ s t, (γ.strand j s : ℂ) ≠ α t) ∧
    mk γ = u ∧ mk (γ.sublink i.succAboveEmb) = τ

end DiscStringLink
