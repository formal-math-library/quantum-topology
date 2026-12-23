import Canon.AlgebraicGeometry.Modules.KaehlerSheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The canonical bundle of a smooth curve

For a smooth curve `f : X ⟶ Spec R`, that is a morphism smooth of relative dimension one, the
canonical bundle `ω` is the sheaf of relative differentials `Ω¹_{X/R}`, with its universal
derivation `d : O_X → ω`.

## Main definitions

* `AlgebraicGeometry.Scheme.canonicalBundle f`: the canonical bundle.
* `AlgebraicGeometry.Scheme.canonicalDifferential f U`: the differential `a ↦ da` on sections.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)

/-- The canonical bundle `ω` of a smooth curve `X` over `R`: its sheaf `Ω¹_{X/R}` of relative
differentials, that of the ring map `f⁻¹O_{Spec R} → O_X`; over an affine open `Spec A` it is the
sheaf of the module `Ω[A⁄R]`.

See more: standard notion (canonical bundle of a smooth curve, the invertible sheaf of differentials)
Convention: defined only for a morphism smooth of relative dimension one; in higher relative dimension the canonical bundle is the top exterior power of this sheaf. -/
@[nolint unusedArguments]
def canonicalBundle [SmoothOfRelativeDimension 1 f] : X.Modules :=
  f.relativeDifferentialsSheaf

/-- The differential `a ↦ da` from functions on an open to sections of the canonical bundle. -/
def canonicalDifferential [SmoothOfRelativeDimension 1 f] (U : X.Opens) :
    Γ(X, U) →+ Γ(canonicalBundle f, U) :=
  f.relativeDifferentialsSheafDerivation.d (X := op U)

end AlgebraicGeometry.Scheme

end
