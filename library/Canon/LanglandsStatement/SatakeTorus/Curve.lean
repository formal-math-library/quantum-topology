import Canon.Lemmas.ClassicalLanglands.Curve.Square.Diagonal

/-!
# Curves for the divisor of a point of the Beilinson–Drinfeld Grassmannian

The divisor of a trivialised torsor is defined on integral locally Noetherian schemes. A smooth
connected curve over a field is one, so a statement about these divisors takes the curve alone.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom]

/-- A smooth connected curve over a field is integral. -/
theorem isIntegral_of_smoothCurve [ConnectedSpace X.left] : IsIntegral X.left :=
  ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom

/-- A smooth curve over a field is locally Noetherian. -/
theorem isLocallyNoetherian_of_smoothCurve : IsLocallyNoetherian X.left :=
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  LocallyOfFiniteType.isLocallyNoetherian X.hom

end StatementNotions.SatakeTorus
