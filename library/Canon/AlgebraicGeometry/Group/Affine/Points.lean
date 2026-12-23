import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Points of an affine group scheme

Over a commutative ring `k`, an affine group scheme is taken in its functorial form: a functor
`G` from commutative `k`-algebras to groups whose underlying set-valued functor is
corepresentable, by a `k`-algebra `O(G)`. For a `k`-algebra `R` the group of `R`-points is the
value `G(R)`.

## Main definitions

* `AlgebraicGeometry.AffineGroupScheme.pointsGroup`: the group `G(R)` of `R`-points.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The group `G(R)` of `R`-points of an affine group scheme `G` over a commutative ring `k`,
for a commutative `k`-algebra `R`: the value at `R` of the functor `G` from commutative
`k`-algebras to groups, with the group law that `G` supplies. That `G` is affine is the instance
argument: after forgetting the group structure `G` is corepresentable, so that the underlying
set of `G(R)` is in bijection with the `k`-algebra maps `O(G) → R`, naturally in `R`. For a
`k`-algebra map `φ : R → S` the group homomorphism `G(φ) : G(R) → G(S)` is
`G.map (CommAlgCat.ofHom φ)`.

Convention: one universe `u` holds `k`, the `k`-algebras and the groups; a morphism of affine
group schemes is a natural transformation of such functors.

See more: standard textbooks -/
def pointsGroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (R : Type u) [CommRing R] [Algebra k R] : GrpCat.{u} :=
  G.obj (CommAlgCat.of k R)

end AlgebraicGeometry.AffineGroupScheme
