import Canon.ClassicalLanglands.Torsor

/-!
# Maps of torsors over maps of their bases

A map of torsors over `f : Y' → Y` is an equivariant map of total spaces that makes a cartesian
square over `f`. These are the arrows of the stacks of bundles and of their modifications.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.MapOver f Q P`: the maps of torsors `Q → P` over `f`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- A map of torsors over `f : Y' ⟶ Y`: an equivariant map of total spaces forming a cartesian
square over `f`.

See more: zhu-intro-affine-grassmannians p.6
Convention: the square is required to be cartesian, which for an equivariant map of torsors over `f` holds automatically. -/
@[ext]
structure MapOver (f : Y' ⟶ Y) (Q : SchemeTorsor G Y') (P : SchemeTorsor G Y) where
  /-- The map of total spaces. -/
  hom : Q.tot ⟶ P.tot
  /-- The square over `f` is cartesian. -/
  isPullback : IsPullback hom Q.proj P.proj f
  /-- The map is equivariant. -/
  act_hom : Q.act ≫ hom = lift (fst Q.tot G ≫ hom) (snd Q.tot G) ≫ P.act

end AlgebraicGeometry.SchemeTorsor

end
