import Canon.LMO.IotaFormula
import Canon.Lemmas.LMO.Respects

/-!
# The map of Le, Murakami and Ohtsuki from chord diagrams on circles to trivalent graphs

The map `ι_n` removes the circles of a chord diagram: each circle with `m` feet of chords on it is
replaced by the element `T_m^n`, whose `m` legs are joined to the chords at these feet. The
formula, on the chord diagrams themselves, is in `Canon.LMO.IotaFormula`. It vanishes on the
four-term relations (`LMO.iota.respects`, by Propositions 2.6, 2.7 and 2.8 of the source), so that
it induces a linear map on the space of chord diagrams.

Where an edge of some `T_2` joins the two feet of one chord, a circle without vertices arises.
The source sets such a circle equal to `-2n`, its relation `O_n`, and so does the map `ι_n` here.

## Main definitions

* `LMO.iota.withLoop R δ n k`: the map induced by the formula when a circle without vertices
  counts `δ`.
* `LMO.iota R n k`: the map `ι_n` on the space of chord diagrams on `k` circles, a circle without
  vertices counting `-2n`.
-/

noncomputable section

namespace LMO

open Jacobi

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The linear map that the formula for `ι_n` induces on the space of chord diagrams on `k`
circles when every circle without vertices that arises is counted as the factor `δ`: the class
of a chord diagram goes to the mean, over the codes of the diagram, of the value of the formula
on the code. The formula vanishes on the four-term relations for every `δ`. -/
def iota.withLoop (δ : R) (n k : ℕ) : ChordDiagram.Space R k →ₗ[R] Space R Empty :=
  Submodule.liftQ _ (iota.free R δ n k) (iota.respects R δ n k)

/-- The map `ι_n` of Le, Murakami and Ohtsuki from the space of chord diagrams on `k` circles to
the space of trivalent graphs: in a chord diagram each circle, with `m` feet of chords on it, is
replaced by the element `T_m^n`, the `m` legs of which are joined to the chords at these feet in
the order in which they lie on the circle. Where an edge of some `T_2` joins the two feet of one
chord, a circle without vertices arises, which is not a trivalent graph: it is replaced by the
factor `-2n`, the relation `O_n` of the source.

The points of a circle are numbered from a starting point, and the value on a chord diagram is
the mean over the starting points, that is over the standard codes of the diagram; all of them
give the same value. This formula on chord diagrams vanishes on the four-term relations, and the
map `ι_n` is the linear map that it induces on their quotient, the space of chord diagrams.

See more: le-murakami-ohtsuki p.19
See more: le-murakami-ohtsuki p.23
Convention: the source's chord diagrams have no dashed component that is a circle (§1.1), so `A(∅)` holds none; a trivial dashed circle that arises is removed by the source's relation `O_n`, circle = `-2n` (Prop. 3.3, Lemma 3.4); the value is the mean over a diagram's codes, never empty, all equal (Prop. 2.6); words that are no Gauss code, which no diagram has, give zero. -/
def iota (n k : ℕ) : ChordDiagram.Space R k →ₗ[R] Space R Empty :=
  iota.withLoop R (-2 * (n : R)) n k

end LMO

end
