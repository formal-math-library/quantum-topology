/-
The Jones polynomial of a tangle diagram, with values in the skein module.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.BarNatan.PlanarSmoothing
import Canon.BarNatan.SkeinModule

/-!
# The Jones polynomial of a tangle diagram

The Jones polynomial of an oriented tangle diagram with `k` ends, in the normalisation in which
Khovanov's complex has it as its graded Euler characteristic.  It is an element of the skein
module `S_k` of the crossingless tangles with `k` ends, given by the skein relations that
replace a positive crossing by `q` times its `0`-smoothing minus `q²` times its `1`-smoothing,
and a negative crossing by `-q⁻²` times its `0`-smoothing plus `q⁻¹` times its `1`-smoothing.

## Main definitions

* `BarNatan.OrientedTangleDiagram.jones`: the Jones polynomial of an oriented tangle diagram, an
  element of `BarNatan.SkeinModule`.
-/

open LaurentPolynomial

namespace BarNatan

/-- The coefficient with which the skein relations of the Jones polynomial replace a crossing of
sign `ε` by one of its two smoothings, `b` being `false` for the `0`-smoothing and `true` for
the `1`-smoothing: `q` and `-q²` at a positive crossing, `-q⁻²` and `q⁻¹` at a negative one. -/
noncomputable def jonesWeight (ε : ℤ) (b : Bool) : ℤ[T;T⁻¹] :=
  if ε = 1 then (if b then -T 2 else T 1) else (if b then T (-1) else -T (-2))

/-- The Jones polynomial `Ĵ(D)` of an oriented tangle diagram `D` with `k` ends, an element of
the skein module `S_k` of the crossingless tangles with `k` ends: the result of replacing every
positive crossing of `D` by `q` times its `0`-smoothing minus `q²` times its `1`-smoothing, and
every negative crossing by `-q⁻²` times its `0`-smoothing plus `q⁻¹` times its `1`-smoothing.
So `Ĵ(D)` is the sum over the states of `D`, which choose a smoothing of every crossing, of the
class of the smoothing of `D` that the state prescribes, multiplied by the product of these
coefficients over the crossings.  The variable `q` is `T 1`.

See more: bar-natan-tangles-cobordisms p.48
Convention: the normalisation of the source: a crossingless diagram is its own class and a loop is worth `q + q⁻¹`; the `0`-smoothing of a crossing turns right on entering along the under strand (`BarNatan.crossingSmoothing`): it is the smoothing `H` of the source's positive crossing, `1` of its negative one. -/
noncomputable def OrientedTangleDiagram.jones {s : List Bool} (D : OrientedTangleDiagram s) :
    SkeinModule s.length :=
  ∑ t : D.State, (∏ c, jonesWeight (D.sign c) (t c)) • SkeinModule.mk (D.smoothing t)

end BarNatan
