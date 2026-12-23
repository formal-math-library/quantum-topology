/-
The field of rational functions in the variables `a`, `q` and `t` of refined invariants.
-/
import Canon.Homfly.TwoVariableField

/-!
# The field `ℚ(a, q, t)`

* `KnotsQuivers.AQTField`: the field, with the units `a`, `q` and `t`.
-/

noncomputable section

namespace KnotsQuivers

open Homfly

/-- The field `ℚ(a, q, t)` in which refined coloured invariants of knots take their values; its
variables are `AQTField.a`, `AQTField.q` and `AQTField.t`.

See more: krss-knots-quivers-correspondence p.8
Convention: realised as the rational functions in `t` over `ℚ(a, q)`. -/
abbrev AQTField : Type := RatFunc AQField

namespace AQTField

/-- The inclusion of `ℚ(a, q)`. -/
def ofAQ : AQField →+* AQTField := RatFunc.C

/-- The variable `a` of `ℚ(a, q, t)`: the image of the variable `a` of `ℚ(a, q)`.

See more: krss-knots-quivers-correspondence p.8
Convention: an element of the field; integer powers are taken in the field. -/
def a : AQTField := ofAQ AQField.a

/-- The variable `q` of `ℚ(a, q, t)`: the image of the variable `q` of `ℚ(a, q)`.

See more: krss-knots-quivers-correspondence p.8
Convention: an element of the field; integer powers are taken in the field. -/
def q : AQTField := ofAQ AQField.q

/-- The variable `t`, which records the `t`-degree.

See more: krss-knots-quivers-correspondence p.8
Convention: an element of the field, transcendental over `ℚ(a, q)`; integer powers are taken in the field. -/
def t : AQTField := RatFunc.X

end AQTField

end KnotsQuivers
