import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Good Laurent polynomials on a positive space

A positive space of Fock and Goncharov is covered by coordinate tori glued along birational maps
without subtraction. All the coordinate systems can be read inside one field `K` that contains
the rational functions of the space: a chart is a family `x : E → K` of coordinate functions,
and the atlas is a family `T : ι → E → K` of charts. The charts form a positive atlas when each
of them is a coordinate system and the coordinates of any chart are positive rational functions
of the coordinates of any other. A rational function is a Laurent polynomial in a chart when it
is a polynomial in the coordinates of the chart and their inverses.

## Main definitions

* `FockGoncharov.goodLaurent T`: the ring of the functions that are Laurent polynomials with
  integer coefficients in every chart.
* `FockGoncharov.goodPositive T`: the semiring of the functions that are Laurent polynomials
  with non-negative integer coefficients in every chart.
* `FockGoncharov.extremal T`: the extremal elements of that semiring.

The positive atlases are the helper definitions `IsPositiveIn` and `IsPositiveAtlas`.
-/

namespace FockGoncharov

variable {ι E K : Type*} [Field K]

/-- The positive rational functions in the coordinates `x`: the elements of the field obtained
from the coordinates `x e` and `1` by sums, products and inverses. They are the elements that
belong to every set which contains the coordinates and `1` and is closed under sums, products
and inverses. -/
def IsPositiveIn (x : E → K) (f : K) : Prop :=
  ∀ S : Set K, (∀ e, x e ∈ S) → 1 ∈ S → (∀ g ∈ S, ∀ h ∈ S, g + h ∈ S) →
    (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) → (∀ g ∈ S, g⁻¹ ∈ S) → f ∈ S

/-- The family `T` of charts is a positive atlas of a space whose rational functions lie in the
field `K`: there is a chart, every chart `T i` is a coordinate system, that is, its coordinates
`T i e` are algebraically independent over the integers, and the transition map between any two
charts is positive: every coordinate of the chart `T j` is a positive rational function of the
coordinates of the chart `T i`. In particular `K` has characteristic zero, and all the charts
generate the same subfield of `K`, the field of rational functions of the space. -/
def IsPositiveAtlas (T : ι → E → K) : Prop :=
  Nonempty ι ∧ (∀ i, AlgebraicIndependent ℤ (T i)) ∧ ∀ i j e, IsPositiveIn (T i) (T j e)

open Classical in
/-- The ring of good Laurent polynomials of a positive space, given by the positive atlas `T` of
its coordinate systems, read in a field `K` that contains the rational functions of the space:
the functions that, in every chart `T i`, are polynomials with integer coefficients in the
coordinates `T i e` and their inverses. It is a subring of `K`.

See more: fock-goncharov-moduli-local-systems p.55
See more: fock-goncharov-moduli-local-systems p.56
Convention: the space is given by its charts in a field containing its rational functions, one for each morphism of the coordinate groupoid into a fixed object; they must form a positive atlas (coordinate systems, positive transition maps); for any other family the definition gives the whole field. -/
noncomputable def goodLaurent (T : ι → E → K) : Subring K :=
  if IsPositiveAtlas T then
    ⨅ i, Subring.closure (Set.range (T i) ∪ Set.range fun e => (T i e)⁻¹)
  else ⊤

open Classical in
/-- The semiring of good positive Laurent polynomials of a positive space with the positive
atlas `T`: the functions that, in every chart `T i`, are sums of products of the coordinates
`T i e` and their inverses, that is, Laurent polynomials in the coordinates with non-negative
integer coefficients. It is a subsemiring of `K` and contains `0`.

See more: fock-goncharov-moduli-local-systems p.56
Convention: the space is given by its charts in a field containing its rational functions, one for each morphism of the coordinate groupoid into a fixed object; they must form a positive atlas (coordinate systems, positive transition maps); for any other family the definition gives the whole field. -/
noncomputable def goodPositive (T : ι → E → K) : Subsemiring K :=
  if IsPositiveAtlas T then
    ⨅ i, Subsemiring.closure (Set.range (T i) ∪ Set.range fun e => (T i e)⁻¹)
  else ⊤

/-- The extremal elements of a positive space with the positive atlas `T`: the good positive
Laurent polynomials, other than `0`, that are not the sum of two non-zero good positive Laurent
polynomials.

See more: fock-goncharov-moduli-local-systems p.56
Convention: the zero function is not extremal; the charts must form a positive atlas: for any other family goodPositive is the whole field (its stated default) and the definition is applied to it as written. -/
def extremal (T : ι → E → K) : Set K :=
  {f | f ∈ goodPositive T ∧ f ≠ 0 ∧
    ∀ g ∈ goodPositive T, ∀ h ∈ goodPositive T, f = g + h → g = 0 ∨ h = 0}

end FockGoncharov
