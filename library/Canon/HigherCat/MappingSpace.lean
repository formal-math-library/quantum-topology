import Canon.HigherCat.ArrowSpace

/-!
# The mapping space between two objects of an n-uple simplicial space

For two objects `x`, `y` of an (n+1)-uple simplicial space `X`, the mapping space `Hom_X(x, y)`
is the n-uple simplicial space `{x} ×ʰ X_{1, •} ×ʰ {y}` over `X_{0, •}`: the arrows in the first
direction with source `x` and target `y`. For an (n+1)-fold Segal space it is an n-fold Segal
space, the morphism object from `x` to `y`.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.mappingSpace X x y`: the mapping space `Hom_X(x, y)`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The mapping space `Hom_X(x, y)` of an (n+1)-uple simplicial space `X` between two objects,
the morphism object from `x` to `y`: the n-uple simplicial space `{x} ×ʰ X_{1, •} ×ʰ {y}`, the
homotopy fibre product over `X_{0, •}` along the source map and the target map
`X_{1, •} ⟶ X_{0, •}` of the first direction, the two points being the degenerate images of `x`
and of `y`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.17
See more: calaque-scheimbauer-infinity-n-cobordisms p.17
Convention: stated for every (n+1)-uple simplicial space; the source takes an (n+1)-fold Segal space, for which this is an n-fold Segal space. The iterated homotopy fibre product is formed in one step, as the homotopy fibre of (source, target) over `(x, y)`, levelwise in the path-space model. -/
noncomputable def mappingSpace (x y : X.Obj) : NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (X.objPoint x) (X.objPoint y))

end NUpleSimplicialSpace

end HigherCat
