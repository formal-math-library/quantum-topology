import Canon.AlgebraicGeometry.Adic.ValuedSpace
import Mathlib.Geometry.RingedSpace.PresheafedSpace
import Mathlib.Topology.Category.TopCommRingCat

/-!
# The topologically ringed space underlying an object of `(V)`

An object of the category `(V)` of valued locally ringed spaces over a complete nonarchimedean
field `k` has rings of sections that are topological rings, with continuous restriction maps.
Forgetting the maps from `k`, the valuations of the stalks and the fact that the stalks are
local rings leaves a space with a presheaf of topological rings; isomorphisms of `(V)` with
affinoid adic spaces are stated on these.

## Main definitions

* `AlgebraicGeometry.ValuedSpaceOver.toTopPresheafedSpace`: the space of an object of `(V)`
  with its structure sheaf of topological rings.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v

namespace AlgebraicGeometry.ValuedSpaceOver

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- The structure sheaf of an object of `(V)` as a presheaf of topological rings. -/
def topPresheaf (X : ValuedSpaceOver.{u, v} k) :
    TopCat.Presheaf TopCommRingCat.{u} X.toTopCat where
  obj U := TopCommRingCat.of (X.presheaf.obj (op U.unop))
  map i := ⟨(X.presheaf.map i.unop.op).hom, X.continuous_map i.unop⟩
  map_id _ := Subtype.ext (congrArg CommRingCat.Hom.hom (X.presheaf.map_id _))
  map_comp _ _ := Subtype.ext (congrArg CommRingCat.Hom.hom (X.presheaf.map_comp _ _))

/-- The topologically ringed space underlying an object of `(V)`: its space with its structure
sheaf of topological rings. -/
abbrev toTopPresheafedSpace (X : ValuedSpaceOver.{u, v} k) :
    PresheafedSpace TopCommRingCat.{u} :=
  ⟨X.toTopCat, X.topPresheaf⟩

end AlgebraicGeometry.ValuedSpaceOver
