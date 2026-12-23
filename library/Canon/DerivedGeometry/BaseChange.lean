import Canon.DerivedGeometry.PerfectStack
import Canon.DerivedGeometry.PrestackFibreProduct

/-!
# Perfect morphisms

A map of prestacks is a perfect morphism when its base change to every affine over the target is
a perfect stack.  Neither the source nor the target need be perfect.

## Main definitions

* `FurtherTheory.IsPerfectMorphism f`: the map `f` is a perfect morphism.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack

namespace FurtherTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}

/-- A map `f : X ⟶ Y` is a *perfect morphism* if for every affine `Spec A` with a map to `Y` the
fibre product of `Spec A` with `X` over `Y` is a perfect stack.

See more: ben-zvi-francis-nadler-integral-transforms p.17
Convention: affines over Y are the maps from the Spec of an animated algebra, fibres are fibre products by paths, and source and target may be any prestacks. -/
def IsPerfectMorphism (f : X ⟶ Y) : Prop :=
  ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y), IsPerfectStack (fibreProduct u f)

end FurtherTheory
