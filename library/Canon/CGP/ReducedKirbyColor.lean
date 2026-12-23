/-
The reduced Kirby colours of the unrolled quantum group of `sl(2)` at `r = 2`.
-/
import Canon.CGP.ModifiedDim
import Canon.QuantumGroup.UnrolledSimple
import Mathlib.Data.Finsupp.Defs

/-!
# The reduced Kirby colour at `r = 2`

At `r = 2`, so `q = i`, the Kirby colour of Costantino, Geer and Patureau-Mirand is
`Ω_α = d(α - 1) V_{α - 1} + d(α + 1) V_{α + 1}`.  Blanchet, Costantino, Geer and Patureau-Mirand
replace it by half of its second summand, the reduced Kirby colour
`Ω̃_α = (d(α + 1) / 2) V_{α + 1}`, which makes sense for every `α` that is not an even integer,
odd integers included.

## Main definitions

* `CGP.reducedKirbyColor α`: the reduced Kirby colour `Ω̃_α`.
-/

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2

/-- The reduced Kirby colour `Ω̃_α = (d(α + 1) / 2) V_{α + 1}` of the unrolled quantum group of
`sl(2)` at `r = 2`, `q = i`: the module `V_{α + 1}` with the coefficient `d(α + 1) / 2`, half of
its modified dimension, as a formal linear combination of modules.  As
`d(β) = 2i / {β - 1}` with `{x} = i^x - i^{-x}`, the coefficient is `i / (i^α - i^{-α})`.  It is
half of the half Kirby colour `Ω^+_α = d(α + 1) V_{α + 1}`, the part of the Kirby colour
`Ω_α = d(α - 1) V_{α - 1} + d(α + 1) V_{α + 1}` over the positive element of `H_2 = {-1, 1}`.

It is used for `α` in `ℂ ∖ 2ℤ`, odd integers included: then `α + 1` is not an integer or is an
even integer, `V_{α + 1}` is a projective simple module of dimension `2` whose degree is the
class of `α` in `ℂ/2ℤ`, and the coefficient is not zero.  For instance `Ω̃_1 = (1 / 2) V_2`.

See more: bcgp-non-semisimple-tqft p.52
See more: bcgp-non-semisimple-tqft p.52
Convention: a formal linear combination of modules is a finitely supported function on the objects of `WeightModuleB 2`, as for `CGP.kirbyColor`; the same expression is written for every complex `α`; for `α` an even integer, outside the source's range, it is zero. -/
def reducedKirbyColor (α : ℂ) : WeightModuleB 2 →₀ ℂ :=
  Finsupp.single (typicalModule 2 (α + 1)) (modifiedDim 2 (α + 1) / 2)

end CGP
