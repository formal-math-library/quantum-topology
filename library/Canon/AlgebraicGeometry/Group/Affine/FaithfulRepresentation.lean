/-
Faithful representations of affine group schemes.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.Lemmas.AlgebraicGroup.GeneralLinear

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- A representation `ρ : G ⟶ GL_V` of an affine group scheme `G` over a commutative ring `k`
on a free `k`-module `V` of finite rank is **faithful** when it is a closed embedding of affine
group schemes: the map of coordinate rings `O(GL_V) → O(G)` that `ρ` induces is surjective.

An affine group scheme over `k` is a functor from commutative `k`-algebras to groups whose
underlying functor to sets is corepresentable, by its coordinate ring.  The group scheme `GL_V`
sends `R` to the group of automorphisms of the `R`-module `R ⊗ V`; it is affine because `V` is
free of finite rank.  A representation of `G` on `V` is a morphism of such functors from `G` to
`GL_V`, and the map of coordinate rings that it induces is the algebra map classifying the image
under `ρ` of the universal point of `G`.  One universe holds `k`, `V` and the `k`-algebras.

See more: getz-hahn p.8 -/
def IsFaithfulRepresentation {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {V : Type u} [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] (ρ : Representation G V) : Prop :=
  Function.Surjective (comorphism (Functor.whiskerRight ρ (forget GrpCat))).hom

end AlgebraicGeometry.AffineGroupScheme
