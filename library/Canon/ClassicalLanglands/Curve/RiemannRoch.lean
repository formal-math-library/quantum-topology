import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme

/-!
# Riemann–Roch on a curve: the properties of the curve that divisors need

The divisor of a rational section is defined on integral locally Noetherian schemes. A smooth
projective connected curve over a field is such a scheme, so a statement about divisors on a curve
takes the curve alone as its datum.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

include f

/-- A smooth projective connected curve over a field is integral. -/
theorem isIntegral_of_curve : IsIntegral X :=
  have := IsSmoothProjectiveCurve.connectedSpace f
  ClassicalLanglands.CurveBridge.isIntegral_of_connected f

/-- A smooth projective connected curve over a field is locally Noetherian. -/
theorem isLocallyNoetherian_of_curve : IsLocallyNoetherian X :=
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  LocallyOfFiniteType.isLocallyNoetherian f

end StatementNotions
