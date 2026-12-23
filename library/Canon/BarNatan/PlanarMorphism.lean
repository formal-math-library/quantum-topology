/-
Morphisms of oriented planar algebras from the oriented tangles to a planar algebra.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.BarNatan.TangleAlgebra

/-!
# Morphisms of planar algebras from the oriented tangles

A planar algebra can be regarded as an oriented one by ignoring directions, so there is a notion
of morphism to it from the oriented planar algebra of oriented tangles: a family of maps that
commutes with the operations of all oriented planar arc diagrams.

## Main definitions

* `BarNatan.PlanarAlgebraB.IsTangleMorphism B Φ`: the maps `Φ` form such a morphism.
-/

namespace BarNatan

universe u

/-- **Morphism of oriented planar algebras from the tangles to `B`.**  The maps
`Φ s : OrientedTangle s → P s.length` form a morphism of oriented planar algebras from the planar
algebra `C` of oriented tangles to the planar algebra `B` regarded as an oriented one, `B'`:
placing tangles into the holes of an oriented planar arc diagram and then applying `Φ` is the
same as applying `Φ` to each and then operating by the diagram in `B`.

Convention: the morphisms of the source, with the oriented tangles as the algebra mapped from and any unoriented planar algebra, regarded as an oriented one, as the algebra mapped to.

See more: bar-natan-tangles-cobordisms p.23 -/
def PlanarAlgebraB.IsTangleMorphism {P : ℕ → Type u} (B : PlanarAlgebraB P)
    (Φ : ∀ s, OrientedTangle s → P s.length) : Prop :=
  ∃ (C : OrientedPlanarAlgebra OrientedTangle) (B' : OrientedPlanarAlgebra fun s => P s.length),
    OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ

end BarNatan
