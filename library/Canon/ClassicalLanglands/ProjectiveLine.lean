import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The projective line over a ring

## Main definitions

* `AlgebraicGeometry.projectiveLine k`: the scheme `Proj k[X₀, X₁]` over `Spec k`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line over a commutative ring `k`: the homogeneous spectrum of `k[X₀, X₁]` with
its structure morphism to `Spec k`.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 01ND) -/
noncomputable def projectiveLine (k : Type u) [CommRing k] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0))))

end AlgebraicGeometry
