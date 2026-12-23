import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Prestacks

A prestack over a commutative ring `k` is a functor from animated `k`-algebras to spaces, given
by its left fibration over the infinity-category of animated algebras.  The prestack `Spec A`
corepresented by an animated algebra `A` is the slice under `A`.

## Main definitions

* `DerivedGeometry.Prestack k`: prestacks, with `Prestack.points` and `Prestack.proj`.
* `DerivedGeometry.prestacks k`: the infinity-category of prestacks.
* `DerivedGeometry.Prestack.Spec A`: the affine prestack of an animated algebra, with its
  identity point `DerivedGeometry.Prestack.Spec.identityPoint A`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry

/-- Animated algebras form a quasicategory. -/
theorem animatedAlgebras.quasicategory (k : Type u) [CommRing k] :
    SSet.Quasicategory (animatedAlgebras k) :=
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  inferInstanceAs (SSet.Quasicategory (InfinityCat.fullSubcomplex
    ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _ :
      SSet.{u + 1}))

variable (k : Type u) [CommRing k]

/-- A *prestack* over `k` is a left fibration over the infinity-category of animated
`k`-algebras, that is, a functor from animated `k`-algebras to spaces: the fibre over an algebra
is the space of its points.  For a field `k` of characteristic zero these are the functors from
connective commutative dg algebras, the commutative algebra objects of connective complexes, to
spaces: `DerivedGeometry.Prestack.exists_equivalence_algebraFunctors`.

See more: gaitsgory-rozenblyum-vol1 p.136
Convention: a functor to spaces is given by its left fibration; k is any commutative ring; the simplicial sets of points lie in the universe of the infinity-category of animated algebras, in which that infinity-category is small, and no smaller bound is put on the spaces of points. -/
abbrev Prestack : Type (u + 2) :=
  SSet.LFib (animatedAlgebras k)

/-- The infinity-category of prestacks over `k`: the homotopy coherent nerve of the simplicial
category of left fibrations over animated algebras, with the maps over the base as mapping
spaces.  For a field `k` of characteristic zero it is equivalent to the infinity-category of
functors from connective commutative dg algebras to spaces:
`DerivedGeometry.Prestack.exists_equivalence_algebraFunctors`.

See more: gaitsgory-rozenblyum-vol1 p.136
Convention: functors to spaces are given by left fibrations, so their infinity-category is that of left fibrations over animated algebras; as for prestacks, the spaces of points lie in the universe in which animated algebras are small, and no smaller bound is put on them. -/
noncomputable abbrev prestacks : SSet.{u + 2} :=
  SSet.LFib.nerve (animatedAlgebras k)

namespace Prestack

variable {k}

/-- The simplicial set of all the points of a prestack. Those over an algebra `A` are the maps from
`Spec A`: `DerivedGeometry.Prestack.Spec.exists_trivialFibration_sHom`.

See more: gaitsgory-rozenblyum-vol1 p.136
Convention: the pairs of an algebra and a point over it, as the total space of the left fibration. -/
noncomputable abbrev points (Y : Prestack k) : SSet.{u + 1} :=
  Y.obj.left

/-- The map that sends a point of a prestack to its algebra. Its fibre over `A` is the space of maps
from `Spec A`: `DerivedGeometry.Prestack.Spec.exists_trivialFibration_sHom`.

See more: gaitsgory-rozenblyum-vol1 p.136 -/
noncomputable abbrev proj (Y : Prestack k) : Y.points ⟶ animatedAlgebras k :=
  Y.obj.hom

/-- The map on points of a map of prestacks. On the points over `A`, which are the maps from
`Spec A`, it is composition with the map:
`DerivedGeometry.Prestack.Spec.exists_forall_trivialFibrations_sHom`. For a map out of `Spec A` the
image of the identity point determines the map up to homotopy:
`DerivedGeometry.Prestack.Spec.exists_trivialFibration_sHom`. A map of prestacks is an equivalence
exactly when its map on points is a weak homotopy equivalence over every algebra:
`DerivedGeometry.Prestack.isInvertibleEdge_iff`.

See more: gaitsgory-rozenblyum-vol1 p.136 -/
noncomputable abbrev Hom.points {Y Z : Prestack k} (f : Y ⟶ Z) : Y.points ⟶ Z.points :=
  f.hom.left

/-- A map of prestacks lies over animated algebras. -/
theorem Hom.points_proj {Y Z : Prestack k} (f : Y ⟶ Z) : Hom.points f ≫ Z.proj = Y.proj :=
  Over.w f.hom

/-- The *affine prestack* `Spec A` of an animated algebra `A`, corepresented by it: a point over
an algebra `B` is a map of algebras from `A` to `B`. These are all its points
(`DerivedGeometry.Prestack.Spec.exists_isIso_fibre`), and the maps from `Spec A` to a prestack are
its points over `A` (`DerivedGeometry.Prestack.Spec.exists_trivialFibration_sHom`). Yoneda embeds
the affine derived schemes fully faithfully into prestacks, with the value `Spec A` at `A`
(`DerivedGeometry.Prestack.Spec.exists_isFullyFaithful`).

See more: gaitsgory-rozenblyum-vol1 p.137
Convention: the corepresented functor is given by its left fibration, the slice under A. -/
noncomputable def Spec (A : (animatedAlgebras k) _⦋0⦌) : Prestack k :=
  ⟨Over.mk (InfinityCat.altSlice.forget (SSet.const A : Δ[0] ⟶ animatedAlgebras k)),
    have := animatedAlgebras.quasicategory k
    InfinityCat.altSlice.leftFibrations_forget _⟩

/-- The identity of `A`, as a point of `Spec A`. The isomorphism of the points of `Spec A` over `A`
with the maps of algebras from `A` to `A` takes it to the identity of `A`:
`DerivedGeometry.Prestack.Spec.exists_isIso_fibre_identityPoint`.

See more: gaitsgory-rozenblyum-vol1 p.137 -/
noncomputable def Spec.identityPoint (A : (animatedAlgebras k) _⦋0⦌) : (Spec A).points _⦋0⦌ :=
  InfinityCat.altSlice.coconeVertexOf (p := (SSet.const A : Δ[0] ⟶ animatedAlgebras k))
    (SSet.const A) A (SSet.comp_const _ _) (SSet.comp_const _ _)

/-- The identity point lies over `A`. -/
theorem Spec.proj_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    (Spec A).proj.app _ (Spec.identityPoint A) = A :=
  SSet.yonedaEquiv_const A

end Prestack

end DerivedGeometry
