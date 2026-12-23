import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.ClassicalLanglands.Curve

/-!
# Elliptic curves are smooth projective curves
-/

universe u

open AlgebraicGeometry

namespace ComplementaryLemmas

/-- An elliptic curve over a field is a smooth projective curve. -/
instance isSmoothProjectiveCurve_ellipticCurve {k : Type u} [Field k] (E : EllipticCurve (.of k)) :
    IsSmoothProjectiveCurve E.obj.right.hom :=
  have := E.property.1
  have := E.property.2.1
  have := E.property.2.2.1
  { connectedSpace := GeometricallyConnected.connectedSpace_of_subsingleton E.obj.right.hom }

end ComplementaryLemmas
