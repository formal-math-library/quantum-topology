import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.MonoidalFunctorModule

/-!
# Maps of tensored infinity-categories induced by monoidal functors

A monoidal functor `w : B ⟶ B'` under `A` induces a map from `B` to `B'`, both tensored over `A`,
which sends a marked object to its image.  Following families of functors by such a map is how
naturality of constructions like the integral transform is expressed.

## Main definitions

* `InfinityCat.IsInducedModuleMap q q' g g' w S`: `S` is the map induced by `w`.
* `InfinityCat.CommutesWithPostcomposition S κ Φ Φ'`: following the family `Φ` by `S` is the
  family `Φ'` along the map `κ` of parameters, up to natural equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {A B B' : SSet.{u}} (q : B ⟶ NDelta.{u} 1) (q' : B' ⟶ NDelta.{u} 1) (g : A ⟶ B)
  (g' : A ⟶ B')

/-- A map `S` between `B` and `B'`, each tensored over `A` from the left, is *induced by* the map
`w : B ⟶ B'` if it keeps the family in `A` and sends the edge that gives an object to its image
under `w`; in particular the marked object `b` goes to `w b`.

See more: standard textbooks
Convention: being over `A` is an equality of maps; defined for any maps, the case of interest being a monoidal functor `w` with `g ≫ w = g'`, for which exactly one such map exists. -/
def IsInducedModuleMap (w : B ⟶ B')
    (S : leftModuleOfFunctor q g ⟶ leftModuleOfFunctor q' g') : Prop :=
  S ≫ leftModuleOfFunctor.toAlgebra q' g' = leftModuleOfFunctor.toAlgebra q g ∧
    S ≫ leftModuleOfFunctor.arrow q' g' =
      leftModuleOfFunctor.arrow q g ≫ (ihom (Δ[1] : SSet.{u})).map w

variable {M N N' T T' : SSet.{u}}

/-- For families `Φ` and `Φ'` of functors out of `M`, parametrised by `T` and `T'` with values in
subcategories `L` and `L'` of the infinity-categories of functors, and maps `S : N ⟶ N'` and
`κ : T ⟶ T'`, the square *commutes with postcomposition* if following each functor of `Φ` by `S`
stays in `L'` and is, naturally in the parameter, equivalent to the functor of `Φ'` at the
image.

See more: standard textbooks
Convention: the natural equivalence is taken in `L'`, with invertible components there; defined for any simplicial sets and simplicial subsets, the case of interest being infinity-categories and their subcategories. -/
def CommutesWithPostcomposition {L : ((ihom M).obj N).Subcomplex}
    {L' : ((ihom M).obj N').Subcomplex} (S : N ⟶ N') (κ : T ⟶ T') (Φ : T ⟶ (L : SSet.{u}))
    (Φ' : T' ⟶ (L' : SSet.{u})) : Prop :=
  ∃ Ψ : T ⟶ (L' : SSet.{u}),
    Ψ ≫ L'.ι = Φ ≫ L.ι ≫ (ihom M).map S ∧ AreNaturallyEquivalent Ψ (κ ≫ Φ')

end InfinityCat
