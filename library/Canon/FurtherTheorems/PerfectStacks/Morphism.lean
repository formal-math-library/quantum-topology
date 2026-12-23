import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.SimplicialPerfectStack

/-!
# Perfect morphisms over an arbitrary commutative ring

A map of derived stacks over a commutative ring is perfect when its fibres over affine derived
schemes are perfect stacks.  Such maps are the families along which quasi-coherent sheaves push
forward well, although neither their source nor their target need be a perfect stack.

## Main definitions

* `FurtherTheorems.PerfectStacks.IsPerfectMorphism f`: the map `f` is a perfect morphism.
-/

universe u

open CategoryTheory Simplicial DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- A map `f : X ⟶ Y` of prestacks over a commutative ring is a *perfect morphism* if, for every
affine derived scheme `Spec A` and every map `u : Spec A ⟶ Y`, the fibre product of `Spec A` and
`X` over `Y` is a perfect stack.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: k is any commutative ring; affines over Y are the maps from Spec of an animated algebra, fibres are derived fibre products, formed with paths in Y; X and Y may be prestacks that are no stacks. -/
def IsPerfectMorphism (f : X ⟶ Y) : Prop :=
  ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y), IsPerfectQC (fibreProduct u f)

end FurtherTheorems.PerfectStacks
