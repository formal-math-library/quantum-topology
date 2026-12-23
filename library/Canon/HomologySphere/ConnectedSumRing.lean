/-
The ring of integral homology 3-spheres under connected sum.
-/
import Canon.HomologySphere.HomeoClass
import Canon.Manifold3.ConnectedSum
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.HomologySphere.ThreeSphere
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The ring `ℤ𝓜` of integral homology spheres

Let `𝓜` be the set of integral homology 3-spheres up to orientation-preserving homeomorphism
(`HomologySphere.HomeoClass`).  The free abelian group `ℤ𝓜` on `𝓜` is a ring: the product of
two basis elements is the class of a connected sum of the two homology spheres, and the product
of two linear combinations is found by distributing.  Multiplicative invariants of integral
homology spheres, such as the unified invariant of Witten, Reshetikhin and Turaev, are the ring
homomorphisms out of `ℤ𝓜`.

## Main definitions

* `HomologySphere.HomeoClass.sphere`: the element of `𝓜` given by the 3-sphere.
* `HomologySphere.HomeoClass.IsSum x y z`: the element `z` of `𝓜` is given by a connected sum
  of homology spheres which give `x` and `y`.
* `HomologySphere.IsSumRing S R ι`: for a set `X` with a relation `S`, read as `z` is a sum of
  `x` and `y`, the ring `R` is free as an abelian group on the family `ι : X → R`, and products
  of members of the family follow `S`.
* `HomologySphere.IsConnectedSumRing R ι`: the ring `R`, with the family `ι` of its elements
  indexed by `𝓜`, is the ring `ℤ𝓜`.

## Implementation notes

The ring is given by its characteristic property, in the way of `IsLocalization`: the property
determines the ring and the family up to a unique isomorphism.  A ring with the property exists
exactly when the connected sum is a monoid operation on `𝓜`, and it is then the monoid ring of
that monoid; that the connected sum of integral homology spheres is such an operation is a
theorem of the topology of 3-manifolds, which is not proved here.
-/

namespace HomologySphere

open scoped Manifold ContDiff

/-- The element of the set `𝓜` of integral homology spheres given by the 3-sphere, the unit
sphere of `ℝ⁴` with its standard orientation. -/
noncomputable def HomeoClass.sphere : HomeoClass :=
  HomeoClass.mk
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    isIntegralHomologySphere_unitSphere

/-- The element `z` of the set `𝓜` of integral homology spheres is a **connected sum** of the
elements `x` and `y`: there are integral homology spheres `M`, `N` and `P` which give `x`, `y`
and `z`, such that `P` is an oriented connected sum of `M` and `N`. -/
def HomeoClass.IsSum (x y z : HomeoClass) : Prop :=
  ∃ (M N P : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier)
    (hP : Manifold3.IsIntegralHomologySphere (𝓡 3) P.carrier),
    Manifold3.IsConnectedSum M.orientation N.orientation P.orientation ∧
      HomeoClass.mk M hM = x ∧ HomeoClass.mk N hN = y ∧ HomeoClass.mk P hP = z

/-- Let `X` be a set with a relation `S` between three of its elements, read as: `z` is a sum of
`x` and `y`.  The ring `R` with the family `ι : X → R` of its elements is the ring of `X` when

* the family `ι` is a basis of the abelian group of `R`: every element of `R` is a linear
  combination of the `ι x` with integer coefficients, in exactly one way;
* every two elements of `X` have a sum;
* the product `ι x * ι y` is `ι z` for every sum `z` of `x` and `y`.

The product of two elements of `R` is then found from their coefficients by distributing.  For
the graph of the multiplication of a monoid `X` the ring is the monoid ring `ℤ[X]`. -/
def IsSumRing {X : Type*} (S : X → X → X → Prop) (R : Type*) [Ring R] (ι : X → R) : Prop :=
  (∃ b : Module.Basis X ℤ R, ⇑b = ι) ∧ (∀ x y, ∃ z, S x y z) ∧
    ∀ x y z, S x y z → ι x * ι y = ι z

/-- The ring `R`, with the family `ι` of its elements indexed by the set `𝓜` of integral
homology spheres up to orientation-preserving homeomorphism, is the **ring `ℤ𝓜` of integral
homology spheres**: the abelian group of `R` is free with the basis `ι`, and the product of two
basis elements is the basis element of the connected sum, `ι [Y] * ι [Y'] = ι [Y # Y']`.

In full, every element of `R` is a linear combination of the elements `ι x` with integer
coefficients in exactly one way; every two elements of `𝓜` are given by integral homology
spheres which have a connected sum that is again an integral homology sphere; and whenever the
integral homology sphere `P` is a connected sum of `Y` and `Y'`, the product of `ι [Y]` and
`ι [Y']` in `R` is `ι [P]`.  The product of two linear combinations is then found by
distributing.

See more: habiro-unified-wrt p.60; habiro-unified-wrt p.60
Convention: the ring is given, with its basis `ι`, by its characteristic property; two such pairs are related by exactly one ring isomorphism. That one exists means that connected sums stay in `𝓜` and are unique there, a theorem that the source uses and that is not proved here. -/
def IsConnectedSumRing (R : Type*) [Ring R] (ι : HomeoClass → R) : Prop :=
  IsSumRing HomeoClass.IsSum R ι

end HomologySphere
