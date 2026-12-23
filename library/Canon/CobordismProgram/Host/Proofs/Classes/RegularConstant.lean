import Canon.CobordismGeneral.Values.Proofs.Classes.RegularConstant
import Canon.CobordismProgram.Host.Proofs.Basic

/-!
# Hosts whose bordisms without critical points are constant in the last direction

Where critical points are absent the last time is a position, so the values of a theory on
bordisms without critical points can be read at any of its levels.  The computations of values
which use this hold in every host with this property.

## Main definitions

* `CobordismProgram.Host.IsConstantHost`: the property.
-/

open CategoryTheory HigherCat HigherBord Canon.Bordism

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

/-- In a constant host, the first class is constant in the last direction in every dimension. -/
class IsConstantHost : Prop where
  /-- The first class is constant in the last direction. -/
  constantLast : ∀ n, IsConstantLast (filtration n 0).toDiagram

/-- **The labelled bordisms without critical points of the last time are constant in the last
direction.** -/
theorem isConstantLast_filtration_zero [IsConstantHost] (n : ℕ) :
    IsConstantLast (filtration n 0).toDiagram :=
  IsConstantHost.constantLast n

end CobordismProgram.Host
