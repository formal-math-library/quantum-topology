import Canon.AlgebraicGeometry.Prestack.SeparatedScheme
import Canon.DerivedGeometry.ArtinStack.Levels
import Canon.DerivedGeometry.PrestackProduct

/-!
# `m`-Artin stacks and `m`-representable maps

Gaitsgory and Rozenblyum build Artin stacks in levels.  At level `0` there are the disjoint unions
of affine schemes.  A derived stack has level `m + 1` if its diagonal is representable by stacks of
level `m` and a disjoint union of affine schemes maps to it by a smooth surjection.  A map of
prestacks is `m`-representable if its base changes to affine schemes have level `m`.

The derived stacks that have some level are the Artin stacks
`DerivedGeometry.Prestack.IsHigherArtinStack` of the library, whose own levels start from the affine
schemes and so are shifted.

## Main definitions

* `ComplementaryLemmas.DerivedArtin.IsArtin m Y`: `Y` is an `m`-Artin stack.
* `ComplementaryLemmas.DerivedArtin.IsRepresentable m f`: `f` is `m`-representable.
* `ComplementaryLemmas.DerivedArtin.IsRepresentableWith m S f`: it is so with a property of maps of
  algebras, for instance flat or smooth.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack ComplementaryLemmas.DerivedScheme

namespace ComplementaryLemmas.DerivedArtin

variable {k : Type u} [CommRing k]

/-- The affine schemes `y i` over the derived stack `Y` make it their *disjoint union*: they are a
Zariski atlas, and only points over the zero ring lie in two of them. -/
def IsDisjointAtlas (Y : Prestack k) {ι : Type u} (y : ι → AffineOver Y.obj) : Prop :=
  IsZariskiAtlas Y y ∧ ∀ i j x, Nonempty (SSet.Edge (y i) x) → Nonempty (SSet.Edge (y j) x) →
    i = j ∨ Subsingleton (pointRing (animatedAlgebras.piZero k) Y.proj x)

/-- The affine schemes `v i` over `Y` form a *smooth atlas*: each of them is smooth over `Y` and
together they are surjective, so that their disjoint union maps to `Y` by a smooth surjection. -/
def IsAtlas (Y : Prestack k) {ι : Type (u + 1)} (v : ι → AffineOver Y.obj) : Prop :=
  (∀ i, IsSmoothOver Y (v i)) ∧ IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v

/-- The derived stack `Y` is an *`m`-Artin stack*.  For `m = 0` it is a disjoint union of affine
schemes.  For `m + 1` the base changes of its diagonal to affine schemes are `m`-Artin stacks, and
it has a smooth atlas by a small family of affine schemes.

See more: gaitsgory-rozenblyum-vol1 p.167
Convention: a disjoint union, formed in derived stacks, is given by its Zariski atlas. The source takes an atlas of level m and notes that one of level 0 can be chosen, which is taken here. k is any commutative ring. -/
def IsArtin : ℕ → Prestack k → Prop
  | 0, Y => IsDerivedStack Y.obj ∧ ∃ (ι : Type u) (y : ι → AffineOver Y.obj), IsDisjointAtlas Y y
  | m + 1, Y => IsDerivedStack Y.obj ∧ (∀ z, IsArtin m (baseChange (prod.lift (𝟙 Y) (𝟙 Y)) z)) ∧
      ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (v : ι → AffineOver Y.obj), IsAtlas Y v

variable {Y Z : Prestack k}

/-- The map of prestacks `f` is *`m`-representable*: its base changes to affine schemes are
`m`-Artin stacks.

See more: gaitsgory-rozenblyum-vol1 p.168 -/
def IsRepresentable (m : ℕ) (f : Y ⟶ Z) : Prop :=
  ∀ x, IsArtin m (baseChange f x)

open Simplicial in
/-- The `m`-representable map `f` *has the property* `S` of maps of algebras: each of its base
changes `Y ×_Z Spec A` has a smooth atlas of affine schemes `Spec B i` with all the maps `A → B i`
in `S`.  For `S` the flat or the smooth maps of animated algebras these are the flat and the smooth
`m`-representable maps.

See more: gaitsgory-rozenblyum-vol1 p.168
Convention: S is any set of edges between animated algebras. The atlas plays no part if S can be tested after a smooth surjection, as for flat, ppf and smooth maps; the source has étale maps too, for which it does play a part, and surjective ones, which are no such property. -/
def IsRepresentableWith (m : ℕ) (S : Set ((animatedAlgebras k) _⦋1⦌)) (f : Y ⟶ Z) : Prop :=
  IsRepresentable m f ∧ ∀ x, ∃ (ι : Type (u + 1)) (_ : Small.{u} ι)
    (v : ι → AffineOver (baseChange f x).obj), IsAtlas (baseChange f x) v ∧
      ∀ i, Z.proj.app _ (pointFibreProduct.edge (v i)) ∈ S

end ComplementaryLemmas.DerivedArtin
