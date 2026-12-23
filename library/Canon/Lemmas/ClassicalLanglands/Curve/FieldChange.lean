/-
A geometrically connected curve stays a curve over every larger field.
-/
import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-!
# Curves over a larger field

A smooth projective curve over a field `k` that is geometrically connected gives a smooth projective
curve over every field over `k`, which is again geometrically connected.

## Main results

* `AlgebraicGeometry.IsSmoothProjectiveCurve.of_isPullback`: every fibre product with the spectrum
  of a field is a curve over that field.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.IsSmoothProjectiveCurve

variable {k K : Type u} [Field k] [Field K]

/-- **Curves over a larger field**: the fibre product of a geometrically connected curve with the
spectrum of a field is a smooth projective curve over that field. -/
theorem of_isPullback {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsSmoothProjectiveCurve f]
    [GeometricallyConnected f] {f' : X' ⟶ Spec (.of K)} {g : X' ⟶ X}
    {i : Spec (.of K) ⟶ Spec (.of k)} (h : IsPullback g f' f i) : IsSmoothProjectiveCurve f' :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1
  { toSmoothOfRelativeDimension := this.of_isPullback h inferInstance
    toIsProper := MorphismProperty.of_isPullback h inferInstance
    connectedSpace := GeometricallyConnected.geometrically_connectedSpace i _ _ h }

/-- The curve over a larger field is a curve. -/
instance {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    [GeometricallyConnected X.hom] (i : Spec (CommRingCat.of K) ⟶ Spec (.of k)) :
    IsSmoothProjectiveCurve ((Over.pullback i).obj X).hom :=
  of_isPullback (.of_hasPullback X.hom i)

/-- The curve over a larger field is geometrically connected. -/
instance {X : Over (Spec (CommRingCat.of k))} [GeometricallyConnected X.hom]
    (i : Spec (CommRingCat.of K) ⟶ Spec (.of k)) :
    GeometricallyConnected ((Over.pullback i).obj X).hom :=
  inferInstanceAs (GeometricallyConnected (pullback.snd X.hom i))

/-- The product of the curve with the spectrum of a larger field is a curve over that field. -/
theorem snd_specOver (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    [GeometricallyConnected X.hom] (K : Type u) [Field K] [Algebra k K] :
    IsSmoothProjectiveCurve (snd X (ClassicalLanglands.Picard.specOver k K)).left :=
  of_isPullback (.of_hasPullback X.hom (ClassicalLanglands.Picard.specOver k K).hom)

end AlgebraicGeometry.IsSmoothProjectiveCurve
