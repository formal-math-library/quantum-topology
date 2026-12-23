import Canon.HigherCat.PathSpace
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Homotopy fibre products of simplicial sets

The path-space model. For maps `f : X ⟶ Z` and `g : Y ⟶ Z` of simplicial sets the homotopy
fibre product `hoPullback f g` is `X ×_Z Z^{Δ[1]} ×_Z Y`: a simplex of it is a simplex `x` of
`X`, a simplex `y` of `Y` and a path in `Z` from `f x` to `g y`, a path being a simplex of the
internal hom `Z^{Δ[1]}`.

## Main definitions

* `HigherCat.hoPullback f g`, with `hoPullback.fst`, `hoPullback.snd`, `hoPullback.path` and the
  comparison map `hoPullback.lift` of a commuting square (by constant paths).
* `HigherCat.hoFiber f z`: the homotopy fibre of `f` over a vertex `z`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {W X Y Z : SSet.{u}}

/-- The homotopy fibre product `X ×_Z Z^{Δ[1]} ×_Z Y` of two maps `f : X ⟶ Z` and `g : Y ⟶ Z`
of simplicial sets: the pullback of the end point map `Z^{Δ[1]} ⟶ Z × Z` along
`f × g : X × Y ⟶ Z × Z`. Its simplices are triples of a simplex `x` of `X`, a simplex `y` of
`Y` and a path in `Z` from `f x` to `g y`.

See more: lurie-classification-tft-cobordism-hypothesis p.28
See more: calaque-scheimbauer-infinity-n-cobordisms p.41
Convention: spaces are simplicial sets and a path is a map from the standard 1-simplex; the path starts at `f x` (vertex `0`) and ends at `g y` (vertex `1`); the construction is invariant under weak equivalences of `X`, `Y`, `Z` only when these are Kan complexes. -/
noncomputable def hoPullback (f : X ⟶ Z) (g : Y ⟶ Z) : SSet.{u} :=
  pullback (lift (fst X Y ≫ f) (snd X Y ≫ g)) (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))

/-- The projection of the homotopy fibre product to `X`. -/
noncomputable def hoPullback.fst (f : X ⟶ Z) (g : Y ⟶ Z) : hoPullback f g ⟶ X :=
  pullback.fst _ _ ≫ CartesianMonoidalCategory.fst X Y

/-- The projection of the homotopy fibre product to `Y`. -/
noncomputable def hoPullback.snd (f : X ⟶ Z) (g : Y ⟶ Z) : hoPullback f g ⟶ Y :=
  pullback.fst _ _ ≫ CartesianMonoidalCategory.snd X Y

/-- The projection of the homotopy fibre product to the path space of `Z`. -/
noncomputable def hoPullback.path (f : X ⟶ Z) (g : Y ⟶ Z) : hoPullback f g ⟶ pathSpace Z :=
  pullback.snd _ _

/-- The comparison map of a commuting square `a ≫ f = b ≫ g` into the homotopy fibre product
of `f` and `g`: a simplex `w` goes to the triple of `a w`, `b w` and the constant path at
`f (a w) = g (b w)`. -/
noncomputable def hoPullback.lift {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : a ≫ f = b ≫ g) : W ⟶ hoPullback f g :=
  pullback.lift (CartesianMonoidalCategory.lift a b) (a ≫ f ≫ pathSpace.const Z) (by
    ext : 1
    · simp [pathSpace.const_ev]
    · simp [pathSpace.const_ev, w])

/-- The homotopy fibre of `f : X ⟶ Z` over a vertex `z` of `Z`, in the path-space model: its
simplices are pairs of a simplex `x` of `X` and a path in `Z` from `f x` to `z`. It is the
homotopy fibre product of `f` with the map `Δ[0] ⟶ Z` that picks `z`. -/
noncomputable def hoFiber (f : X ⟶ Z) (z : Z _⦋0⦌) : SSet.{u} :=
  hoPullback f (SSet.const z : Δ[0] ⟶ Z)

end HigherCat
