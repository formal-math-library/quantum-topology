/-
Setting the vertex variable of BF-like states to one.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Mathlib.RingTheory.LaurentSeries

/-!
# States as formal Laurent series in `ħ`

The library's states of BF-like theories are series in a variable that counts interaction vertices,
with Laurent polynomials in `ħ` as coefficients.  When on every list of variables each power of `ħ`
receives finitely many vertex numbers, the variable may be set to one; the value is then a formal
Laurent series in `ħ`.  An operator on vertex series acts on Laurent series order by order.

## Main definitions

* `FieldTheoryResults.BVBFV.IsValueAtOne F F'`: `F'` is `F` with the vertex variable set to one.
* `FieldTheoryResults.BVBFV.IsFormalImage T F F'`: `F'` is the image of `F` under `T` so summed.
-/

open BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {W : GradedSpace}

/-- The functional `F'` with values in formal Laurent series in `ħ` is the functional `F` with the
variable that counts vertices **set to one**: on every list and at every power of `ħ` only finitely
many vertex numbers contribute, and their coefficients add up to that of `F'`. That is, the terms of
the vertex numbers add up to `F'` as formal series in `ħ`: `FieldTheoryResults.BVBFV.isValueAtOne_iff_hasSum`.

See more: cmr-perturbative-quantum-gauge p.50
Convention: the vertex variable is the bookkeeping of the sum over graphs by vertex number; that the powers of `ħ` are bounded below is part of being a Laurent series. -/
def IsValueAtOne (F : List W.Point → StateRing) (F' : List W.Point → LaurentSeries ℂ) : Prop :=
  ∀ (l : List W.Point) (e : ℤ),
    {K : ℕ | (PowerSeries.coeff K (F l)).coeff e ≠ 0}.Finite ∧
      (F' l).coeff e = ∑ᶠ K : ℕ, (PowerSeries.coeff K (F l)).coeff e

/-- The part of order `e` in `ħ` of a functional with Laurent series as values, as a functional
with vertex series constant in the vertex variable. -/
def orderPart (F : List W.Point → LaurentSeries ℂ) (e : ℤ) : List W.Point → StateRing :=
  fun l => constantCoefficient ((F l).coeff e) e

/-- The functional `F'` is the **image of `F` under the operator `T`** with the vertex variable
set to one: `T` is applied to each order in `ħ` of `F`, at every power of `ħ` only finitely many
orders and vertex numbers contribute, and their coefficients add up to that of `F'`. The operator
`ħ² Δ + Ω` of a theory in dimension at least two whose vertices have valence at least three has an
image of every functional of bounded order
(`QuantisationTheory.BVBFV.RegularPrimitive.exists_isFormalImage_masterOperator`). Without interaction
it is the finite sum `ħ² Δ + (-1)^d i ħ` times the derivation by the differential, on series in `ħ`
(`QuantisationTheory.BVBFV.NormalisedMaster.isFormalImage_master_iff`).

See more: cmr-perturbative-quantum-gauge p.63
Convention: operators such as `Ω` are sums over graphs graded by vertex number; this is their action on series in `ħ`, linear over them; a relation, as the sums need not be finite on every functional. -/
def IsFormalImage (T : (List W.Point → StateRing) → List W.Point → StateRing)
    (F F' : List W.Point → LaurentSeries ℂ) : Prop :=
  ∀ (l : List W.Point) (e : ℤ),
    {p : ℤ × ℕ | (PowerSeries.coeff p.2 (T (orderPart F p.1) l)).coeff e ≠ 0}.Finite ∧
      (F' l).coeff e =
        ∑ᶠ p : ℤ × ℕ, (PowerSeries.coeff p.2 (T (orderPart F p.1) l)).coeff e

end FieldTheoryResults.BVBFV
