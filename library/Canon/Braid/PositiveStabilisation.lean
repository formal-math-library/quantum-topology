import Canon.Braid.Stabilisation

/-!
# Positive Markov moves

A positive Markov move adds a strand to a braid together with one positive crossing.  With
conjugations and with their inverses these moves keep the transverse link type of the closed
braid.

## Main definitions

* `Braid.PositiveMarkovMove x y`: the braid `y` is the positive stabilisation of the braid `x`.
* `Braid.PositiveMarkovEquiv x y`: a finite sequence of conjugations, positive stabilisations and
  positive destabilisations turns `x` into `y`.
-/

namespace Braid

/-- A **positive Markov move**, or positive stabilisation, turns the braid `x = γ` of `B_n`, where
`n ≥ 1`, into the braid `y = γ σ_n` of `B_{n+1}`, with `σ_n` the last generator of `B_{n+1}`.

See more: orevkov-shevchishin-markov-theorem-transversal p.1
Convention: generators are numbered from `0` and `γ` is read in `B_{n+1}` with the added strand last, as for `Braid.MarkovMove`; a braid on no strand has no stabilisation. -/
def PositiveMarkovMove (x y : Σ n, BraidGroup n) : Prop :=
  ∃ i : Fin x.1, i.val + 1 = x.1 ∧
    y = ⟨x.1 + 1, BraidGroup.inclSucc x.1 x.2 * BraidGroup.σ (n := x.1 + 1) i⟩

/-- The braid `y` can be reached from the braid `x` by a finite sequence of conjugations in braid
groups, positive Markov moves and inverses of positive Markov moves.

See more: orevkov-shevchishin-markov-theorem-transversal p.1 -/
def PositiveMarkovEquiv (x y : Σ n, BraidGroup n) : Prop :=
  Relation.EqvGen (fun a b => (∃ α : BraidGroup a.1, b = ⟨a.1, α⁻¹ * a.2 * α⟩) ∨
    PositiveMarkovMove a b ∨ PositiveMarkovMove b a) x y

end Braid
