import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.Etale
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.EdgeSubcomplex

/-!
# Affines smooth over a prestack

A point `y` of a prestack `Y` over an algebra `A` is the map `Spec A ⟶ Y`.  The affines smooth
over `Y`, with the smooth maps between them, form a simplicial subset of the dg points of `Y`;
categories attached to a stack by smooth descent are limits over it.

## Main definitions

* `DerivedGeometry.Prestack.IsSmoothPoint Y y`: the map to `Y` from the affine of `y` is smooth.
* `DerivedGeometry.Prestack.smoothPoints Y`: the smooth dg points and the smooth maps between
  them, with their algebras `DerivedGeometry.Prestack.smoothPoints.algebra Y`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The point `y` of `Y` is *smooth*: the map to `Y` from its affine is smooth, in that its fibre
product with each affine point of `Y` is affine and smooth over that affine.  If `Y` has affine
diagonal, these are the points that are smooth of any level in the sense of Artin stacks
(`DerivedGeometry.Prestack.isSmoothOfLevel_iff_isSmoothPoint`).  Here `Y` is any prestack over any
commutative ring; in the source the ring is a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.148
Convention: as in the source the base changes are to be affine, as they are for every point when `Y` has affine diagonal. -/
def IsSmoothPoint (y : Y.points _⦋0⦌) : Prop :=
  IsAffineMorphismWith Y.proj {e | animatedAlgebras.IsSmooth e}
    (InfinityCat.altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points))

/-- The point of a dg point. -/
noncomputable abbrev dgPoints.point : (dgPoints Y : SSet.{u + 1}) ⟶ Y.points :=
  (dgPoints Y).ι ≫ fst _ _

/-- The affines smooth over `Y` with the smooth maps between them: the simplices of dg points of
`Y` all of whose vertices are smooth points and all of whose edges are smooth maps of algebras.
Here `Y` is any prestack over any commutative ring `k`, not only an Artin stack over a field of
characteristic zero; when `k` contains `ℚ` every affine is presented by a semifree dg algebra, up
to equivalence.  Only affines whose base changes are affine count: when `Y` is an Artin stack with
affine diagonal these are all that are smooth over `Y`
(`DerivedGeometry.Prestack.IsArtinStack.mem_smoothPoints_iff`), while the source admits others as
well.  When `k` contains `ℚ` the presentation by dg algebras is harmless
(`DerivedGeometry.Prestack.exists_isEquivalence_smoothAffinesSmoothMaps`).

The steps of geometric Langlands do not depend on the affines left out: on the stacks there, which
are stacks of local systems and fibre products of Artin stacks with affine diagonal, these are all
affines smooth over the stack (`LanglandsSpectral.isFormedFromAllSmooth_localSystems`,
`LanglandsSpectral.isFormedFromAllSmooth_localSystems_parabolic`,
`DerivedGeometry.Prestack.isFormedFromAllSmooth_pathFibreProduct`).

See more: arinkin-gaitsgory-singular-support p.77
Convention: only affines are kept whose fibre products with all affines over `Y` are affine (over an Artin stack with affine diagonal: all affines smooth over it); presented by semifree dg algebras; almost of finite type is not asked, as it follows when `Y` is locally almost of finite type. -/
noncomputable def smoothPoints : (dgPoints Y : SSet.{u + 1}).Subcomplex :=
  InfinityCat.edgeSubcomplex (dgPoints Y) {e |
    IsSmoothPoint Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 1 e)) ∧
      IsSmoothPoint Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).δ 0 e)) ∧
      animatedAlgebras.IsSmooth ((dgPoints.point Y ≫ Y.proj).app _ e)}

/-- The dg algebras of the smooth points. -/
noncomputable abbrev smoothPoints.algebra : (smoothPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (smoothPoints Y).ι ≫ dgPoints.algebra Y

end DerivedGeometry.Prestack
