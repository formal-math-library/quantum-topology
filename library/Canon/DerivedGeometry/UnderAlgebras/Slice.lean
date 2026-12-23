import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.InfinityCat.AltSlice

/-!
# The infinity-category of algebras over an animated algebra

An algebra over an animated algebra `A` is an animated algebra with a map from `A`; these algebras
form the slice of the animated algebras under `A`.

## Main definitions

* `DerivedGeometry.animatedAlgebras.algebrasUnder A`: the slice under `A`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- The infinity-category of algebras over an animated algebra `A`: animated algebras with a map
from `A`.

See more: lurie-ha p.1374
Convention: algebras are animated commutative algebras over a commutative ring k, where the source has algebras over a ring spectrum; the slice under A is the alternative slice, which is equivalent to the slice. -/
abbrev algebrasUnder : SSet.{u + 1} :=
  InfinityCat.altSlice (SSet.const A : Δ[0] ⟶ animatedAlgebras k)

end DerivedGeometry.animatedAlgebras

end
