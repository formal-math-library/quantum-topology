/-
The formal group law of a Weierstrass curve.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The formal group law of a Weierstrass curve

Near the point at infinity a Weierstrass curve over a commutative ring has the coordinate
`t = x / y`, and `w = 1 / y` is a power series in `t`.  Three points on a line have sum zero, so
the sum of the points with coordinates `s` and `t` is the negative of the third point on their
chord.  Its coordinate is a power series in `s` and `t`, the formal group law of the curve.

## Main definitions

* `FurtherTheory.Weierstrass.expansion W`: the power series `w` in `t`.
* `FurtherTheory.Weierstrass.formalGroupLaw W`: the formal group law.
* `FurtherTheory.Weierstrass.changeSeries W C`: the coordinate of `W` in terms of the coordinate
  of the curve `C • W` after a change of variables `C`.
-/

open WeierstrassCurve

noncomputable section

namespace FurtherTheory.Weierstrass

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The right-hand side of the Weierstrass equation, divided by `y ^ 3` and solved for the linear
term `w = 1 / y`, with `t = x / y` the variable. -/
def expansionStep (w : PowerSeries R) : PowerSeries R :=
  .X ^ 3 - .C W.a₁ * .X * w + .C W.a₂ * .X ^ 2 * w - .C W.a₃ * w ^ 2 + .C W.a₄ * .X * w ^ 2 +
    .C W.a₆ * w ^ 3

/-- The function `w = 1 / y` as a power series in `t = x / y`: the fixed point of
`expansionStep W`, each step of which makes one more coefficient right. -/
def expansion : PowerSeries R :=
  .mk fun n => ((expansionStep W)^[n] 0).coeff n

/-- The slope `(w(s) - w(t)) / (s - t)` of the chord through the points with coordinates `s` and
`t`. -/
def slope : MvPowerSeries (Fin 2) R :=
  fun m => (expansion W).coeff (m 0 + m 1 + 1)

/-- The value `w(s) - slope * s` of the chord at `0`. -/
def intercept : MvPowerSeries (Fin 2) R :=
  (expansion W).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) - slope W * .X 0

/-- The coordinate of the third point of the curve on the chord. -/
def third : MvPowerSeries (Fin 2) R :=
  (.C W.a₁ * slope W + .C W.a₃ * slope W ^ 2 - .C W.a₂ * intercept W -
      .C (2 * W.a₄) * slope W * intercept W - .C (3 * W.a₆) * slope W ^ 2 * intercept W) *
    .invOfUnit (1 + .C W.a₂ * slope W + .C W.a₄ * slope W ^ 2 + .C W.a₆ * slope W ^ 3) 1 -
    .X 0 - .X 1

/-- The formal group law of a Weierstrass curve: the group law, in which the point at infinity is
the identity and collinear points sum to zero, expanded in the coordinate `t = x / y`.

See more: hopkins-icm-2002 p.9 -/
def formalGroupLaw : MvPowerSeries (Fin 2) R :=
  -third W * .invOfUnit
    (1 + .C W.a₁ * third W + .C W.a₃ * (slope W * third W + intercept W)) 1

/-- The coordinate `x / y` of `W` as a power series in the coordinate of `C • W`, for the change
of variables `x = u²x' + r`, `y = u³y' + u²sx' + t`. -/
def changeSeries (C : VariableChange R) : PowerSeries R :=
  (.C (C.u ^ 2 : R) * .X + .C C.r * expansion (C • W)) * .invOfUnit
    (.C (C.u ^ 3 : R) + .C (C.u ^ 2 * C.s) * .X + .C C.t * expansion (C • W)) (C.u ^ 3)

end FurtherTheory.Weierstrass
