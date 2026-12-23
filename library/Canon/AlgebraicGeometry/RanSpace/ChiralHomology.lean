import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.Ran
import Canon.InfinityCat.UnitTransformation

/-!
# Chiral homology

The compactly supported de Rham cohomology of a D-module on a prestack is its image under the left
adjoint of the pullback from the point, where that left adjoint is defined.  The chiral homology of
a factorization algebra on a curve is the compactly supported de Rham cohomology of the D-module
that it is on the Ran space.

## Main definitions

* `ComplementaryLemmas.IsCompactDeRhamCohomology F V`: the complex `V` is the compactly supported de Rham
  cohomology of the D-module `F`.
* `ComplementaryLemmas.IsChiralHomology X B V`: the complex `V` is the chiral homology of `B`.
-/

universe u

open CategoryTheory Simplicial SSet

namespace ComplementaryLemmas

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The complex `V` is the *compactly supported de Rham cohomology* of the D-module `F` on the
prestack `Y`: a map from `F` to the pullback `p^! V` along `p : Y ⟶ pt` is universal, that is, the
maps from `V` to a complex `W` are, as a space, the maps from `F` to `p^! W`.  So `V` is the value
at `F` of the left adjoint `p_!` of `p^!`, which need not be defined on all D-modules.

See more: gaitsgory-contractibility-rational-maps p.17 ; gaitsgory-contractibility-rational-maps p.16
Convention: complexes are taken as D-modules on the point. D-modules are quasi-coherent sheaves on the de Rham prestack, and for them `p^!` is the pullback of such sheaves. -/
def IsCompactDeRhamCohomology {Y : Prestack k} (F : (DMod Y : SSet.{u + 1}) _⦋0⦌)
    (V : (DMod (point k) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ e : Edge F ((underlyingPullback (deRhamMap (toPoint Y))).app _ V),
    InfinityCat.IsUniversalArrow (underlyingPullback (deRhamMap (toPoint Y))) e

/-- The complex `V` is the *chiral homology* of `B` over `X`: the compactly supported de Rham
cohomology of the Ran space of `X` with coefficients in `B`.

See more: gaitsgory-contractibility-rational-maps p.68
Convention: in the source `X` is a smooth connected curve over a field of characteristic zero and `B` is the factorization algebra of a chiral algebra on `X`, seen as a D-module on the Ran space. Here `X` is any scheme and `B` is any D-module on its Ran space, since only that D-module enters. -/
def IsChiralHomology (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    (B : (DMod (ranSpace X) : SSet.{u + 1}) _⦋0⦌)
    (V : (DMod (point k) : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsCompactDeRhamCohomology B V

end ComplementaryLemmas
