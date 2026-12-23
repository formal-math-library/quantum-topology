import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.Prestack

/-!
# Artin stacks of all levels

Artin stacks form a hierarchy.  At level `0` there are the affine ones.  At level `n + 1` the
diagonal is representable by stacks of level `n`, and there is a smooth surjection from a disjoint
union of affines.  A map to `Y` from an affine is smooth when every affine smooth over its base
change to another affine is smooth over that one; as these base changes have smaller level, this
is a recursion, which starts from base changes that are affine.

## Main definitions

* `DerivedGeometry.IsSmoothOfLevel n Y y`, `DerivedGeometry.IsArtinOfLevel n Y`: the recursion.
* `DerivedGeometry.Prestack.IsHigherArtinStack Y`: Artin stacks.
* `DerivedGeometry.Prestack.IsSmoothOver Y y`: the affine `y` is smooth over `Y`.
-/

universe u

open CategoryTheory CartesianMonoidalCategory SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section

open Simplicial

/-- The affines over `Y`: a map to `Y` from the affine of an algebra is a point of `Y` over that
algebra. -/
abbrev AffineOver (Y : Over (animatedAlgebras k)) : Type (u + 1) :=
  Y.left _⦋0⦌

/-- The map to `Y` from an affine over it. -/
noncomputable abbrev AffineOver.toStack {Y : Over (animatedAlgebras k)} (y : AffineOver Y) :
    InfinityCat.altSlice (const y : Δ[0] ⟶ Y.left) ⟶ Y.left :=
  InfinityCat.altSlice.forget (const y : Δ[0] ⟶ Y.left)

/-- The fibre product over `Y` of two affines, over animated algebras. -/
noncomputable abbrev AffineOver.fibreProduct {Y : Over (animatedAlgebras k)} (y z : AffineOver Y) :
    Over (animatedAlgebras k) :=
  Over.mk ((pointFibreProduct y.toStack z).ι ≫ fst _ _ ≫ y.toStack ≫ Y.hom)

/-- The base change of the diagonal of `Y` to the affine of a pair of points over one algebra. -/
noncomputable abbrev diagonalFibre (Y : Over (animatedAlgebras k))
    (z : (fibreProduct Y.hom Y.hom : SSet.{u + 1}) _⦋0⦌) : Over (animatedAlgebras k) :=
  Over.mk ((pointFibreProduct (diagonal Y.hom) z).ι ≫ fst _ _ ≫ Y.hom)

end

/-- The map from the affine `y` to the stack `Y` of level `n` is smooth: at level `0` its base
changes to affines are affine and smooth; at level `n + 1`, for every affine `z` over `Y`, all
affines smooth over the base change to `z` are smooth over `z`. -/
def IsSmoothOfLevel : ℕ → ∀ Y : Over (animatedAlgebras k), AffineOver Y → Prop
  | 0, Y, y => IsAffineMorphismWith Y.hom {e | animatedAlgebras.IsSmooth e} y.toStack
  | n + 1, Y, y => ∀ (z : AffineOver Y) (w : AffineOver (y.fibreProduct z)),
      IsSmoothOfLevel n (y.fibreProduct z) w →
        animatedAlgebras.IsSmooth (Y.hom.app _ (pointFibreProduct.edge w))

/-- The stack `Y` is Artin of level `n`: it is affine at level `0`; at level `n + 1` the base
changes of its diagonal to affines have level `n`, and it has an atlas, a small family of affines
smooth over `Y` that is jointly surjective. -/
def IsArtinOfLevel : ℕ → Over (animatedAlgebras k) → Prop
  | 0, Y => ∃ y : AffineOver Y, InfinityCat.IsStronglyInitial y
  | n + 1, Y => (∀ z, IsArtinOfLevel n (diagonalFibre Y z)) ∧
      ∃ (ι : Type (u + 1)) (_ : Small.{u} ι) (v : ι → AffineOver Y),
        (∀ i, IsSmoothOfLevel (n + 1) Y (v i)) ∧
          IsJointlySurjective (animatedAlgebras.piZero k) Y.hom v

namespace Prestack

/-- An *Artin stack*: a derived stack that is Artin of some level. Its diagonal need not be affine,
so that higher stacks are included. That an atlas is smooth is tested on all affines smooth over its
base changes, where the source tests the members of one atlas of each.

See more: gaitsgory-rozenblyum-vol1 p.168
See more: gaitsgory-rozenblyum-vol1 p.167
Convention: level 0 consists of affine stacks and not of all disjoint unions of them, which have level 1; the source notes on p.136 that other numberings give the same Artin stacks. Descent is asked of Y alone, as it passes to fibre products. k is any commutative ring. -/
def IsHigherArtinStack (Y : Prestack k) : Prop :=
  IsDerivedStack Y.obj ∧ ∃ n, IsArtinOfLevel n Y.obj

/-- The affine `y` is *smooth over* the prestack `Y`: the base changes of its map to `Y` to affines
are Artin stacks, all of some level `n`, and smooth over these affines.

See more: gaitsgory-rozenblyum-vol1 p.185
See more: gaitsgory-rozenblyum-vol1 p.168
Convention: the notion is that of an affine scheme smooth over Y (p.185, Sect. 1.4.1), so the smooth maps of p.168 with affine source. The base change of y to an affine z over Y is smooth over z when all affines smooth over it are; the source asks this of the members of one atlas and notes that the atlas plays no part. The base changes are stacks if Y is one; if not, this is asked of them. Y is any prestack, k any commutative ring, in the source a field of characteristic zero. -/
def IsSmoothOver (Y : Prestack k) (y : AffineOver Y.obj) : Prop :=
  (IsDerivedStack Y.obj ∨ ∀ z : AffineOver Y.obj, IsDerivedStack (y.fibreProduct z)) ∧
    ∃ n, (∀ z : AffineOver Y.obj, IsArtinOfLevel n (y.fibreProduct z)) ∧
      ∀ (z : AffineOver Y.obj) (w : AffineOver (y.fibreProduct z)),
        IsSmoothOfLevel n (y.fibreProduct z) w →
          animatedAlgebras.IsSmooth (Y.proj.app _ (pointFibreProduct.edge w))

end Prestack

end DerivedGeometry
