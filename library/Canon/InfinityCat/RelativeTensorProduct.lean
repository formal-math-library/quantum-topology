/-
The relative tensor product of two modules over an algebra in a monoidal infinity-category.
-/
import Canon.InfinityCat.RelativeTensor

/-!
# The relative tensor product `M ⊗_A N`

In a monoidal infinity-category, given as a map `p : C ⟶ N(Δᵒᵖ)`, a right module `M` and a left
module `N` over an algebra `A` have a two-sided bar construction: the simplicial object of the
underlying infinity-category whose value at `[a]` is `M ⊗ A ⊗ ⋯ ⊗ A ⊗ N` with `a` copies of
`A`, and whose face maps are the multiplication of `A` and its actions on `M` and on `N`.  The
relative tensor product `M ⊗_A N` is the colimit of this simplicial object, its geometric
realisation.

The triple `(M, A, N)` is an algebra over the cellular objects over `[2]`: it sends the
morphism `[a + 2] ⟶ [2]` with values `(0, 1, …, 1, 2)` to the family `(M, A, …, A, N)`, an object
of the total space `C` over `[a + 2]`.  These families form a simplicial object of `C`, and
pushing each of them forward along the active morphism `[1] ⟶ [a + 2]` tensors its members.

## Main definitions

* `InfinityCat.IsRelativeTensorProduct`: a vertex of the underlying infinity-category is a
  relative tensor product of a pair of modules over a common algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- A vertex `x` of the underlying infinity-category of `p : C ⟶ N(Δᵒᵖ)` *is a relative tensor
product* `M ⊗_A N` of the pair of modules `B` if

* `p` is a monoidal infinity-category;
* `B` is an algebra over the cellular objects over `[2]`: a module `M`, its value at the cell
  `{0, 1}`, and a module `N`, its value at the cell `{1, 2}`, with an algebra `A` that acts on
  `M` on the right and on `N` on the left;
* there is a map `G` from the cylinder on `N(Δᵒᵖ)` to `C` that starts at the two-sided bar
  construction of `B`, the simplicial object of `C` with the family `(M, A, …, A, N)` with `a`
  copies of `A` as value at `[a]`, all of whose edges along the cylinder are `p`-coCartesian
  over active edges, and that ends at a simplicial object `d` of the underlying
  infinity-category, so that the value of `d` at `[a]` is `M ⊗ A ⊗ ⋯ ⊗ A ⊗ N`;
* there is a colimit cocone `h` under `d` with vertex `x`.

So `x` is a colimit of the two-sided bar construction of `M` and `N` over `A`, its geometric
realisation.

See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: bzbj-integrating-quantum-groups p.25
See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: bzbj-integrating-quantum-groups p.25
Convention: a relation, the colimit being fixed only up to equivalence; the pair of modules is an algebra over the cellular objects over [2], which allows bimodules: M and N may carry outer actions of further algebras, trivial for the source's modules; goodness is not assumed: the colimit must exist. -/
def IsRelativeTensorProduct (p : C ⟶ NDelta.{u} 1) (B : NDelta.cellOver.{u} DeltaN.two ⟶ C)
    (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) : Prop :=
  IsDeltaMonoidal 1 p ∧ IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p B ∧
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u})),
      IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x

end InfinityCat
