import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.SmoothPoints
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp

/-!
# Artin stacks with affine diagonal

An Artin stack is here a derived stack with affine diagonal that receives a smooth surjection
from a disjoint union of affines.  Such a surjection is given by its family of points: the
members are the affines of the points, and as the diagonal is affine each of them is affine over
the stack, so that smoothness is asked of the affine base changes.

Sheaves on such a stack are limits over two categories of affine schemes: those smooth over it
with all maps over it, and with the smooth maps only.  Both lie in the affine schemes over the
stack, which form the opposite of its points, and the limits are taken over their opposites, which
are diagrams of points.

## Main definitions

* `DerivedGeometry.Prestack.IsSmoothAtlas Y u`: the points `u i` give a smooth surjection.
* `DerivedGeometry.Prestack.IsArtinStack Y`: Artin stacks.
* `SSet.Subcomplex.unop A`: the opposite of a simplicial subset.
* `DerivedGeometry.Prestack.AffineSubcomplex Y`: simplicial subsets of the affine schemes over `Y`,
  with their diagrams of points `DerivedGeometry.Prestack.AffineSubcomplex.ι`.
* `DerivedGeometry.Prestack.smoothAffines Y`: the affine schemes smooth over `Y`;
  `DerivedGeometry.Prestack.smoothAffinesSmoothMaps Y`: the same with smooth maps between them.
-/

universe u

open CategoryTheory Simplicial SSet

/-- The opposite of a simplicial subset `A` of `X.op`, as a simplicial subset of `X`: it has the
simplices of `A`, with the order of their vertices turned back.

See more: standard textbooks -/
protected def SSet.Subcomplex.unop {X : SSet.{u}} (A : X.op.Subcomplex) : X.Subcomplex where
  obj := A.obj
  map {n m} f x hx := by
    have h : X.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op x ∈ A.obj m :=
      A.map (SimplexCategory.rev.map f.unop).op hx
    rwa [SimplexCategory.rev_map_rev_map] at h

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The family of points `u i` is a *smooth atlas* of `Y`: each affine of a point is smooth over
`Y`, and together they are surjective, every prime of `π₀` of the algebra of a point of `Y` being
reached from one of them. Over a stack with affine diagonal the affines smooth of any level in the
source's inductive sense are those with affine smooth base changes
(`DerivedGeometry.Prestack.isSmoothOfLevel_iff_isSmoothPoint`), and the stacks with such an atlas
are the Artin stacks of the source whose diagonal is affine
(`DerivedGeometry.Prestack.isArtinStack_iff`).

See more: gaitsgory-rozenblyum-vol1 p.167
See more: gaitsgory-rozenblyum-vol1 p.185
Convention: the special setting of affine diagonal, where each map from an affine to `Y` is affine, so each member is asked affine base changes; the disjoint union of affines is given by the family of its points in `Y`; k is any commutative ring, and surjectivity is read on spectra of π₀. -/
def IsSmoothAtlas {ι : Type (u + 1)} (u : ι → Y.points _⦋0⦌) : Prop :=
  (∀ i, IsSmoothPoint Y (u i)) ∧ IsJointlySurjective (animatedAlgebras.piZero k) Y.proj u

/-- A prestack is an *Artin stack* here if it is a derived stack, its diagonal is affine, and it
has a smooth atlas by a family of affines that is small for the universe of the algebras: an
algebraic stack with affine diagonal, not assumed quasi-compact. These are the k-Artin stacks of the
source, for all k, whose diagonal is affine: `DerivedGeometry.Prestack.isArtinStack_iff`.

See more: ben-zvi-sakellaridis-venkatesh-relative p.392
See more: ben-zvi-francis-nadler-integral-transforms p.14
See more: gaitsgory-rozenblyum-vol1 p.185
Convention: the special setting of affine diagonal: these are all k-Artin stacks of gaitsgory-rozenblyum-vol1 p.167 with affine diagonal, for every k; they are 1-Artin, and an atlas by affines is affine over the stack; the atlas may have any small number of affines; the ground ring k is any commutative ring. -/
def IsArtinStack : Prop :=
  IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧
    ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (u : ι → Y.points _⦋0⦌), IsSmoothAtlas Y u

/-- A simplicial subset of the affine schemes over `Y`.  These form the opposite of the points of
`Y`: a point over `A` is an affine scheme `Spec A` over `Y`, and maps of points go against the maps
of affine schemes. -/
abbrev AffineSubcomplex : Type (u + 1) :=
  Y.points.op.Subcomplex

variable {Y} in
/-- The affine schemes in `D` with their maps to `Y`, as a diagram of points of `Y` on the opposite
of `D`: the inclusion of this opposite in the points.  The limit of the modules over these affine
schemes is taken over it.

See more: standard textbooks
Convention: the opposite of `D` has the simplices of `D`, as simplices of the points of `Y`. -/
noncomputable abbrev AffineSubcomplex.ι (D : AffineSubcomplex Y) :
    (Subcomplex.unop D : SSet.{u + 1}) ⟶ Y.points :=
  (Subcomplex.unop D).ι

/-- The affine schemes smooth over `Y`, with all maps over `Y`: the full simplicial subset, on the
smooth ones, of the affine schemes over `Y`.  For an Artin stack `Y` these are the affine schemes
whose map to `Y` is smooth as a representable map:
`DerivedGeometry.Prestack.IsArtinStack.smoothAffines_eq`.  Here `Y` is any prestack over any
commutative ring, not only an Artin stack over a field of characteristic zero; when its diagonal is
not affine, only the points whose base changes to affines are affine count as smooth.

See more: gaitsgory-rozenblyum-vol1 p.185
Convention: the setting is that of affine diagonal, where each map from an affine to `Y` is affine, so smoothness over `Y` is read on affine base changes; a point over an algebra A is the affine Spec A over Y, and a map of points goes against the map of affines; Y is any prestack, k any commutative ring. -/
noncomputable def smoothAffines : AffineSubcomplex Y :=
  (InfinityCat.fullSubcomplex Y.points {y | IsSmoothPoint Y y}).op

/-- The affine schemes smooth over `Y`, with the smooth maps between them over `Y`: the simplices
of affine schemes over `Y` whose vertices are smooth over `Y` and whose edges lie over smooth maps
of algebras.  For an Artin stack `Y` these are the affine schemes whose map to `Y` is smooth as a
representable map, with the smooth maps between them:
`DerivedGeometry.Prestack.IsArtinStack.smoothAffinesSmoothMaps_eq`. If `Y` is such a stack over a
field of characteristic zero, the quasi-coherent sheaves on it are the limit of those on these
affine schemes along these maps, as on the page:
`DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack`.
Here `Y` is any prestack over any commutative ring, not only an Artin stack over a field of
characteristic zero; when its diagonal is not affine, only the points whose base changes to affines
are affine count as smooth.

See more: gaitsgory-rozenblyum-vol1 p.185
Convention: the setting is that of affine diagonal, where each map from an affine to `Y` is affine, so smoothness over `Y` is read on affine base changes; a point over an algebra A is the affine Spec A over Y, and a map of points goes against the map of affines; Y is any prestack, k any commutative ring. -/
noncomputable def smoothAffinesSmoothMaps : AffineSubcomplex Y :=
  (InfinityCat.edgeSubcomplex Y.points {e |
    IsSmoothPoint Y (Y.points.δ 1 e) ∧ IsSmoothPoint Y (Y.points.δ 0 e) ∧
      animatedAlgebras.IsSmooth (Y.proj.app _ e)}).op

end DerivedGeometry.Prestack
