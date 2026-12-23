import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.Perfect
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.Dualisable

/-!
# Perfect stacks

A quasi-coherent sheaf is perfect if its pullback to every affine is a perfect module.  A stack
with affine diagonal is perfect if its quasi-coherent sheaves are compactly generated and the
compact objects, the dualisable objects and the perfect objects are the same.

## Main definitions

* `DerivedGeometry.Prestack.IsPerfectObject Y x`: the quasi-coherent sheaf `x` is perfect.
* `DerivedGeometry.Prestack.IsPerfectStack Y`: the prestack `Y` is a perfect stack.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- A quasi-coherent sheaf on `Y` is *perfect* if its pullback to every affine over `Y` is a
perfect module.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: the affines over Y are its dg points, the points with their algebra presented by a semifree commutative dg algebra, and the pullback to one of them is the value of the sheaf there. -/
def IsPerfectObject (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, ∀ a,
    ((tupleOf ((evaluation Y y ≫ (Mod _).ι).app _ x.1)).obj a).toDGModule.IsPerfect

/-- A prestack is a *perfect stack* if it has affine diagonal, its quasi-coherent sheaves form a
compactly generated infinity-category, and among them the compact objects are the dualisable
ones and these are the perfect ones.

See more: ben-zvi-francis-nadler-integral-transforms p.17
See more: ben-zvi-francis-nadler-integral-transforms p.20
Convention: this is the source's criterion in terms of compact and dualisable objects; small means u-small and compact means ℵ₀-compact; the source applies it to derived stacks, other prestacks are allowed here. -/
def IsPerfectStack : Prop :=
  HasAffineDiagonal Y.proj ∧
    InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}) ∧
    (∀ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact Cardinal.aleph0.{u} x ↔ InfinityCat.IsDualisable (qcohProj Y) x) ∧
    ∀ x : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      InfinityCat.IsDualisable (qcohProj Y) x ↔ IsPerfectObject Y x

end DerivedGeometry.Prestack
