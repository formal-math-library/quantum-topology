import Canon.HigherCat.MonoidalFun

/-!
# Mapping spaces out of the representables between Γ-objects

For `Γ`-objects `A`, `C` in n-uple simplicial spaces, the spaces of coherent transformations
`A × Δ(k) → C` out of the products with the representables `Δ(k)` form an n-uple simplicial
space. It is the variant of `Fun⊗(A, C)` that uses the representables where `Fun⊗(A, C)` uses
the walking cells.

## Main definitions

* `CobordismLurie.representableFunctor n`: the representables, functorial in the multi-index.
* `CobordismLurie.uncollapsedFun A C`: the variant of `Fun⊗(A, C)` with representables.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

namespace CobordismLurie

variable {n : ℕ}

/-- The representable n-uple simplicial spaces as a functor of the multi-index: a morphism of
multi-indices acts by composition. -/
def representableFunctor (n : ℕ) :
    (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} n :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj
    (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u))

/-- The variant of the functor category in which the representables take the place of the walking
cells: the n-uple simplicial space whose level `k` is the space of homotopy coherent
transformations of `Γ`-objects `A × Δ(k) → C`, with `Δ(k)` the external product of the simplices
`Δ[k_i]`, constant in `Γ`, and in which a morphism of multi-indices acts through `Δ(k)`. It is
the n-uple simplicial space of maps of `Γ`-objects in n-uple simplicial spaces, and it need not be
constant in the directions after a `0`.

See more: standard textbooks
Convention: the internal mapping object of n-uple simplicial spaces over Γ, with mapping spaces given by coherent transformations, the derived ones when the levels of C are Kan complexes; used only as the middle of the zigzag to the functor category, whose levels use the walking cells. -/
def uncollapsedFun (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    NUpleSimplicialSpace.{u} n where
  obj k := coherentNat (Functor.uncurry.obj A ⊗
    (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{u} n).obj k.unop))
    (Functor.uncurry.obj C)
  map f := coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
    (CategoryTheory.Prod.snd SegalGamma _) ((representableFunctor.{u} n).map f.unop))
    (Functor.uncurry.obj C)
  map_id k := by
    rw [unop_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id',
      MonoidalCategory.whiskerLeft_id, coherentNat.precomp_id]
  map_comp f g := by
    rw [unop_comp, CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, coherentNat.precomp_comp]

end CobordismLurie
