import Canon.HigherCat.HomotopyFiberProduct

/-!
# Maps into and between homotopy fibre products

The two standard maps of the path-space homotopy fibre product, each fixed by its three
components: the comparison map of a square and the map induced by a map of cospans.

## Main definitions

* `Export.IsComparisonMap a b f g φ`: `φ` sends `w` to `(a w, b w, constant path at f (a w))`.
* `Export.IsInducedMap f g f' g' a b c F`: `F` sends `(x, y, γ)` to `(a x, b y, c ∘ γ)`.
-/

universe u

open CategoryTheory Simplicial

namespace Export

variable {W X Y Z X' Y' Z' : SSet.{u}}

/-- The map `φ : W ⟶ hoPullback f g` is the comparison map of the square with top sides `a`, `b`
and bottom sides `f`, `g`: a simplex `w` goes to the triple of `a w`, `b w` and the constant path
at `f (a w)`.  There is one exactly when the square commutes, and then only one.

See more: standard textbooks -/
def IsComparisonMap (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (φ : W ⟶ HigherCat.hoPullback f g) : Prop :=
  φ ≫ HigherCat.hoPullback.fst f g = a ∧ φ ≫ HigherCat.hoPullback.snd f g = b ∧
    φ ≫ HigherCat.hoPullback.path f g = a ≫ f ≫ HigherCat.pathSpace.const Z

/-- The map `F` of homotopy fibre products is the one induced by the maps `a`, `b`, `c` from the
cospan `f`, `g` to the cospan `f'`, `g'`: a simplex `(x, y, γ)` goes to `(a x, b y, c ∘ γ)`.
There is one when `(a, b, c)` is a map of cospans, and at most one in any case.

See more: standard textbooks -/
def IsInducedMap (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z') (a : X ⟶ X')
    (b : Y ⟶ Y') (c : Z ⟶ Z')
    (F : HigherCat.hoPullback f g ⟶ HigherCat.hoPullback f' g') : Prop :=
  F ≫ HigherCat.hoPullback.fst f' g' = HigherCat.hoPullback.fst f g ≫ a ∧
    F ≫ HigherCat.hoPullback.snd f' g' = HigherCat.hoPullback.snd f g ≫ b ∧
    F ≫ HigherCat.hoPullback.path f' g' =
      HigherCat.hoPullback.path f g ≫ (ihom Δ[1]).map c

end Export
