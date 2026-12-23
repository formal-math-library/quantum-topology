/-
Formal power series over a noncommutative algebra as an algebra over `k⟦X⟧`.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Lemmas.Hadic.PowerSeries

/-!
# The algebra `S[[h]]` over `k[[h]]`

For an algebra `S` over a commutative ring `k`, not necessarily commutative, the ring `S[[h]]`
of formal power series in a central variable `h` is an algebra over `k⟦X⟧`, with `X` acting as
`h`.  Mathlib's `PowerSeries S` is this ring; the type `Hadic.FormalSeries S` is a copy of it
that carries the algebra structure over `k⟦X⟧`.

## Main definitions

* `Hadic.FormalSeries S`: the ring `S[[h]]`, an algebra over `k⟦X⟧` when `S` is a `k`-algebra.
* `Hadic.FormalSeries.toPowerSeries`: the identification with `PowerSeries S`.
-/

open PowerSeries

namespace Hadic

noncomputable section

/-- The ring `S[[h]]` of formal power series `∑ aₙ hⁿ` in one central variable `h` with
coefficients in a ring `S`: Mathlib's ring `PowerSeries S` under another name, so that for an
algebra `S` over a commutative ring `k` it can carry the structure of algebra over `k⟦X⟧` given
below.  The cited page has the coefficients `S = ℂ`; here `S` is any ring, commutative or not.

See more: habiro-le-unified-simple-lie p.12 -/
def FormalSeries (S : Type*) [Ring S] : Type _ :=
  PowerSeries S
deriving Ring

end

namespace FormalSeries

variable {S : Type*} [Ring S]

/-- The identification of `S[[h]]` with Mathlib's ring of power series over `S`; the
coefficient of `hⁿ` of `x` is `PowerSeries.coeff n (toPowerSeries x)`. -/
noncomputable def toPowerSeries : FormalSeries S ≃+* PowerSeries S :=
  RingEquiv.refl (PowerSeries S)

variable {k : Type*} [CommRing k] [Algebra k S]

/-- The structure of algebra over `k⟦X⟧` on the ring `S[[h]]` of formal series over a
`k`-algebra `S`: the power series `∑ cₙ Xⁿ` of scalars goes to the series `∑ cₙ hⁿ`, which is
central, and acts on a series by the Cauchy product with it.

See more: standard textbooks -/
noncomputable instance instAlgebra : Algebra k⟦X⟧ (FormalSeries S) :=
  ((toPowerSeries (S := S)).symm.toRingHom.comp (PowerSeries.map (algebraMap k S))).toAlgebra'
    fun r x => map_algebraMap_mul_comm r (toPowerSeries x)

end FormalSeries

end Hadic
