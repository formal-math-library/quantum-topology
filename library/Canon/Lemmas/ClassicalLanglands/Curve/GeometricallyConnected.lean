import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Curves over an algebraically closed field are geometrically connected

## Main results

* `AlgebraicGeometry.geometricallyConnected_of_isAlgClosed`: connected schemes locally of finite
  type over an algebraically closed field stay connected over every larger field.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A connected scheme locally of finite type over an algebraically closed field is geometrically
connected. -/
theorem geometricallyConnected_of_isAlgClosed [LocallyOfFiniteType f] [ConnectedSpace X] :
    GeometricallyConnected f :=
  ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun _ _ g =>
    connectedSpace_pullback_of_isAlgClosed f g⟩

/-- Curves over an algebraically closed field are geometrically connected. -/
instance (priority := low) [IsSmoothProjectiveCurve f] : GeometricallyConnected f :=
  have := IsSmoothProjectiveCurve.connectedSpace f
  geometricallyConnected_of_isAlgClosed f

end AlgebraicGeometry
