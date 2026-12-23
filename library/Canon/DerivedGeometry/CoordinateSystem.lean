import Mathlib.RingTheory.Kaehler.Basic

/-!
# Local coordinates

A coordinate system of an algebra `A` over `k` is a family of elements of `A` whose differentials
form a basis of the Kähler differentials.  For a smooth algebra this says that the map to affine
space with these components is étale.

## Main definitions

* `DerivedGeometry.CoordinateSystem`: coordinates of an algebra.
-/

noncomputable section

namespace DerivedGeometry

open KaehlerDifferential

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] (ι : Type*)

/-- A family of elements of `A` whose differentials form a basis of `Ω[A⁄k]`. -/
structure CoordinateSystem where
  /-- The coordinates. -/
  coord : ι → A
  /-- The basis of differentials of the coordinates. -/
  basis : Module.Basis ι A Ω[A⁄k]
  basis_apply : ∀ i, basis i = D k A (coord i)

end DerivedGeometry

end
