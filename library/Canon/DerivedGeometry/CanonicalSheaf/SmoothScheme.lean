import Canon.DerivedGeometry.AffineOpenCover
import Canon.DerivedGeometry.DerivedStack
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth schemes among prestacks

## Main definitions

* `DerivedGeometry.Prestack.IsSmoothOfDimension Y d`: `Y` is a smooth scheme of pure dimension `d`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The prestack `Y` is a *smooth scheme of pure dimension `d`* over `k`: it is a derived stack,
affine opens cover it, and each of them is the spectrum of an ordinary algebra, smooth of relative
dimension `d` over `k`.  Descent is part of the definition, also in `IsCanonicalSheafInDegree`; no
sheaf is lost by it, since a prestack has the quasi-coherent sheaves of its stack. -/
def IsSmoothOfDimension (Y : Prestack k) (d : ℕ) : Prop :=
  IsDerivedStack Y.obj ∧ HasAffineOpenCover Y ∧ ∀ y, IsAffineOpenPoint Y y →
    animatedAlgebras.IsTruncated 0 (Y.proj.app _ y) ∧
      AlgebraicGeometry.SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj y))))

end DerivedGeometry.Prestack
