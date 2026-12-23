import Canon.InfinityCat.SymmetricMonoidal

/-!
# Multilinear natural transformations

Let `q : E ⟶ N(Fin_*)` be a symmetric monoidal infinity-category.  A natural transformation from
the tensor product of functors `a₁, …, aₙ` to a functor `b`, all with values in the underlying
infinity-category, is given without choosing a tensor product: as a transformation into `b`, over
the map that sends all `n` points to one, out of a functor to the fibre over `n` points whose
projections are the `aᵢ`.

## Main definitions

* `InfinityCat.IsTupleOf q a x r`: the transformations `r` exhibit `x` as the tuple of the `a i`.
* `InfinityCat.IsMultilinearTransformation q n x b u`: `u` is a multilinear transformation.
* `InfinityCat.IsTensorTransformation q n x b u`: one that exhibits `b` as the tensor product.
* `InfinityCat.IsPointwiseTensorOf q a x r b u`: `b` is the tensor product of the `a i`.
* `InfinityCat.IsCompositeTransformation u v w`: `w` is a composite of `u` and `v`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {E K : SSet.{u}}

/-- The natural transformations `r i` exhibit the functor `x` to the fibre over `n` points as the
tuple of the functors `a i` to the underlying infinity-category: `r i` goes from `x` to `a i` and
is coCartesian over the projection to the `i`-th point.

See more: lurie-ha p.169
Convention: the source's equivalence of the fibre over n points with the n-fold product, read on functors out of K, with the projections chosen as part of the tuple. -/
structure IsTupleOf (q : E ⟶ NFin.{u}) {n : ℕ} (a : Fin n → (K ⟶ (underlying q : SSet.{u})))
    (x : K ⟶ E) (r : Fin n → (K ⊗ Δ[1] ⟶ E)) : Prop where
  over : x ≫ q = SSet.const (NFin.pt n)
  ι₀_proj : ∀ i, ι₀ ≫ r i = x
  ι₁_proj : ∀ i, ι₁ ≫ r i = a i ≫ (underlying q).ι
  isCoCartesian : ∀ i, IsCoCartesianTransformation q (NFin.rho n i).edge (r i)

/-- The transformation `u` goes from the tuple `x` to `b` over the map that sends all `n` points
to one: a natural transformation from the tensor product of the members of `x` to `b`.

See more: lurie-ha p.169
Convention: multimorphisms of the operad of a symmetric monoidal infinity-category, natural in the parameter K. -/
structure IsMultilinearTransformation (q : E ⟶ NFin.{u}) (n : ℕ) (x : K ⟶ E)
    (b : K ⟶ (underlying q : SSet.{u})) (u : K ⊗ Δ[1] ⟶ E) : Prop where
  ι₀_eq : ι₀ ≫ u = x
  ι₁_eq : ι₁ ≫ u = b ≫ (underlying q).ι
  over : u ≫ q = snd K Δ[1] ≫ yonedaEquiv.symm (NFin.fold n).edge

/-- The transformation `u` exhibits `b` as the tensor product of the members of the tuple `x`: it
is multilinear and coCartesian at every object.

See more: lurie-ha p.183
Convention: the tensor product of functors, determined up to natural equivalence, given as a condition. -/
def IsTensorTransformation (q : E ⟶ NFin.{u}) (n : ℕ) (x : K ⟶ E)
    (b : K ⟶ (underlying q : SSet.{u})) (u : K ⊗ Δ[1] ⟶ E) : Prop :=
  IsMultilinearTransformation q n x b u ∧
    IsCoCartesianTransformation q (NFin.fold n).edge u

/-- The transformation `u` exhibits `b` as the tensor product of the functors `a i`: it is a tensor
transformation out of their tuple, exhibited by `r`.

See more: lurie-ha p.183
Convention: the tensor product of functors, determined up to natural equivalence, given as a condition. -/
def IsPointwiseTensorOf (q : E ⟶ NFin.{u}) {n : ℕ} (a : Fin n → (K ⟶ (underlying q : SSet.{u})))
    (x : K ⟶ E) (r : Fin n → (K ⊗ Δ[1] ⟶ E)) (b : K ⟶ (underlying q : SSet.{u}))
    (u : K ⊗ Δ[1] ⟶ E) : Prop :=
  IsTupleOf q a x r ∧ IsTensorTransformation q n x b u

/-- The natural transformation `w` is a composite of `u` followed by `v`: some prism has them as
its faces.

Original citation: Riehl (2014), Categorical homotopy theory, p.273.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.2.2,
Definition 3.2.1; Riehl, Homotopy coherent structures, arXiv:1801.07404, Definition I.3.6; Riehl,
Homotopical categories, arXiv:1904.00886
Convention: composites of natural transformations are determined up to homotopy, so they are given as a condition, witnessed by a map from the product with the 2-simplex. -/
def IsCompositeTransformation (u v w : K ⊗ Δ[1] ⟶ E) : Prop :=
  ∃ σ : K ⊗ Δ[2] ⟶ E,
    (K ◁ stdSimplex.δ 2) ≫ σ = u ∧ (K ◁ stdSimplex.δ 0) ≫ σ = v ∧
      (K ◁ stdSimplex.δ 1) ≫ σ = w

end InfinityCat
