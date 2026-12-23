/-
The four base values of the coloured Jones polynomial of the words with trivial Jones polynomial.
-/
import Canon.Lemmas.ColoredJones.TrivialJonesBase.OneOne
import Canon.Lemmas.ColoredJones.TrivialJonesBase.OneZero
import Canon.Lemmas.ColoredJones.TrivialJonesBase.ZeroOne
import Canon.Lemmas.ColoredJones.TrivialJonesBase.ZeroZero

/-!
# Base values for the braid words with the Jones polynomial of an unlink

The coloured Jones polynomial for the colour `2` of the words
`Braid.TrivialJones.coreWord a b = P σ₄ ^ a σ₅⁻¹ σ₄ ^ (-b) S` on eight strands is determined, by
the skein relation at the two twist regions, by its values at `a, b ∈ {0, 1}`.  These four values
are `(T² + T⁻²)²` for `a = b` and `T² + T⁻²` for `a ≠ b`; each is computed in a file of its own:

* `Braid.TrivialJones.normalized_two_coreWord_zero_zero`,
  `Braid.TrivialJones.normalized_two_coreWord_one_one`: the value `(T² + T⁻²)²`.
* `Braid.TrivialJones.normalized_two_coreWord_one_zero`,
  `Braid.TrivialJones.normalized_two_coreWord_zero_one`: the value `T² + T⁻²`.
-/
