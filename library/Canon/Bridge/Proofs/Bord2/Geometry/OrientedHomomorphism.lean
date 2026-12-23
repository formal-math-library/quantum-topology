/-
The comparison of the two oriented models of bordisms of points as a homomorphism.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedCores
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedTight
import Canon.Bridge.Proofs.Bord2.Geometry.PositivePoint
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Equivalence

/-!
# The oriented bordism bicategory of points as the Moore model

The slab functor with its comparison of disjoint unions is a symmetric monoidal equivalence from
signed points, Moore bordisms and classes of 2-bordisms to the symmetric monoidal bicategory of
oriented bordisms in dimension zero, and it carries the point of sign `1` to the positive point.

## Main definitions

* `Bridge.Bord2.orientedSlabHomomorphism`: the homomorphism.

## Main results

* `Bridge.Bord2.isEquivalence_orientedSlabHomomorphism`.
* `Bridge.Bord2.nonempty_equivalence_orientedSlabHomomorphism_point`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2

open Canon Canon.Bridge BordismB Oriented Oriented.CobBicat

attribute [local instance] symMon

/-- The comparison satisfies the equations of a symmetric monoidal homomorphism. -/
theorem isCoherent_orientedComparison : orientedComparison.IsCoherent where
  chi_canonical f g := isCanonical_chiNat f g
  assoc_app := orientedComparison_assoc
  left_app := orientedComparison_left
  right_app := orientedComparison_right
  braid_app := orientedComparison_braid
  assoc_core := orientedComparison_assoc_core
  left_core := orientedComparison_left_core
  right_core := orientedComparison_right_core
  braid_core := orientedComparison_braid_core

/-- The slab functor, as a symmetric monoidal homomorphism. -/
def orientedSlabHomomorphism :
    SymmetricMonoidalHomomorphism (BordismPoints ℤˣ) (symMonCompanions 0).toSymMonBicat.carrier :=
  isCoherent_orientedComparison.homomorphism

/-- The homomorphism is an equivalence. -/
theorem isEquivalence_orientedSlabHomomorphism : orientedSlabHomomorphism.IsEquivalence :=
  isBiequivalence_orientedSlabFunctor

/-- It carries the point of sign `1` to an object equivalent to the positive point. -/
theorem nonempty_equivalence_orientedSlabHomomorphism_point :
    Nonempty (orientedSlabHomomorphism.obj (BordismPoints.point (1 : ℤˣ)) ≌
      CobBicat.of BordismB.point) :=
  nonempty_equivalence_point

end Bridge.Bord2
