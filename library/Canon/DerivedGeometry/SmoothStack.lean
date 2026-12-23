import Canon.DerivedGeometry.ArtinStack.Levels
import Canon.DerivedGeometry.SmoothPoints

/-!
# Smooth stacks

An Artin stack is smooth if the affines smooth over it are smooth over the ground ring, that is, if
their animated algebras are flat over `k` with smooth `π₀`.

## Main definitions

* `DerivedGeometry.animatedAlgebras.IsSmoothOverBase A`: `A` is smooth over `k`.
* `DerivedGeometry.Prestack.IsSmoothStack Y`: `Y` is an Artin stack, smooth over `k`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An animated algebra is *smooth over `k`* if some map to it from `k` is smooth. The ring `k` is
any commutative ring; in the source it is a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.147
Convention: k is initial among animated k-algebras, so the map from it is unique up to homotopy. -/
def animatedAlgebras.IsSmoothOverBase (A : (animatedAlgebras k) _⦋0⦌) : Prop :=
  ∃ e : SSet.Edge (animatedAlgebras.ofAlgebra (k := k) k) A, animatedAlgebras.IsSmooth e.edge

/-- A prestack is a *smooth stack* if it is an Artin stack and smooth over `k`: every affine smooth
over it is smooth over `k`.

See more: gaitsgory-rozenblyum-vol1 p.168
Convention: an equivalent form of smoothness over Spec k. The source asks that the members of one atlas be smooth over k, and notes that those of every other atlas then are; so every affine smooth over Y is. k is any commutative ring. -/
def Prestack.IsSmoothStack (Y : Prestack k) : Prop :=
  IsHigherArtinStack Y ∧ ∀ y : Y.points _⦋0⦌, IsSmoothOver Y y →
    animatedAlgebras.IsSmoothOverBase (Y.proj.app _ y)

end DerivedGeometry
