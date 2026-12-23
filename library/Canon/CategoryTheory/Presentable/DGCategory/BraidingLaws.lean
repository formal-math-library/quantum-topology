import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The laws of a symmetric braiding

A symmetric braiding of a product `C × C ⟶ C` of infinity-categories is a natural transformation
`a ⊗ b ⟶ b ⊗ a` that is compatible with the associativity transformation, by Mac Lane's hexagon,
and is its own inverse.  These laws are equations between natural transformations up to homotopy,
stated for families of objects, that is for functors `K ⟶ C` out of any `K`.

## Main definitions

* `ComplementaryLemmas.BraidingLaws`: the hexagon and the symmetry of a braiding.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial

namespace ComplementaryLemmas

/-- **The laws of a symmetric braiding** of a product `a ⊗ b` on an infinity-category `C`, given its
associativity transformation `(a ⊗ b) ⊗ c ⟶ a ⊗ (b ⊗ c)`: the hexagon for `a`, `b`, `c`, and that
braiding twice is the identity.  At the pair `(x, y)` the braiding goes from `y ⊗ x` to `x ⊗ y`. -/
structure BraidingLaws {C : SSet.{u}} {tensor : C ⊗ C ⟶ C}
    (associator : Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor))
    (braiding : Homotopy (lift (snd C C) (fst C C) ≫ tensor) tensor) : Prop where
  /-- The two ways from `(a ⊗ b) ⊗ c` to `b ⊗ (c ⊗ a)` agree: `p` followed by `q` moves `a` past
  `b ⊗ c` at once, `r` followed by `s` moves it past `b` and then past `c`. -/
  hexagon {K : SSet.{u}} (a b c : K ⟶ C) : ∃ p q r s : K ⊗ Δ[2] ⟶ C,
    K ◁ stdSimplex.δ 2 ≫ p = lift a (lift b c) ▷ Δ[1] ≫ associator.h ∧
    K ◁ stdSimplex.δ 0 ≫ p = lift (lift b c ≫ tensor) a ▷ Δ[1] ≫ braiding.h ∧
    K ◁ stdSimplex.δ 2 ≫ q = K ◁ stdSimplex.δ 1 ≫ p ∧
    K ◁ stdSimplex.δ 0 ≫ q = lift b (lift c a) ▷ Δ[1] ≫ associator.h ∧
    K ◁ stdSimplex.δ 2 ≫ r = lift (lift b a ▷ Δ[1] ≫ braiding.h) (fst K Δ[1] ≫ c) ≫ tensor ∧
    K ◁ stdSimplex.δ 0 ≫ r = lift b (lift a c) ▷ Δ[1] ≫ associator.h ∧
    K ◁ stdSimplex.δ 2 ≫ s = K ◁ stdSimplex.δ 1 ≫ r ∧
    K ◁ stdSimplex.δ 0 ≫ s = lift (fst K Δ[1] ≫ b) (lift c a ▷ Δ[1] ≫ braiding.h) ≫ tensor ∧
    K ◁ stdSimplex.δ 1 ≫ s = K ◁ stdSimplex.δ 1 ≫ q
  /-- Braiding `a ⊗ b` to `b ⊗ a` and back is the identity. -/
  symmetry {K : SSet.{u}} (a b : K ⟶ C) : ∃ p : K ⊗ Δ[2] ⟶ C,
    K ◁ stdSimplex.δ 2 ≫ p = lift b a ▷ Δ[1] ≫ braiding.h ∧
    K ◁ stdSimplex.δ 0 ≫ p = lift a b ▷ Δ[1] ≫ braiding.h ∧
    K ◁ stdSimplex.δ 1 ≫ p = fst K Δ[1] ≫ lift a b ≫ tensor

end ComplementaryLemmas
