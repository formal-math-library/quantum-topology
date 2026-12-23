/-
Directions of covectors.
-/
import Canon.KnotContact.Conormal

/-!
# Directions of covectors

The projection of the symplectisation of the unit cotangent bundle to the bundle.

## Main definition

* `KnotContact.direction`: the covector divided by its length.
-/

noncomputable section

namespace KnotContact

/-- The covector divided by its length. -/
def direction (x : Phase) : Space :=
  ‖x.2‖⁻¹ • x.2

end KnotContact
