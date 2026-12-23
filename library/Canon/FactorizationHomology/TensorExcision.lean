/-
The ∞-category of the homology theories for topological manifolds: the symmetric monoidal
functors that satisfy ⊗-excision.
-/
import Canon.FactorizationHomology.Basic

/-!
# Homology theories for topological manifolds as ⊗-excisive functors

Let `Mfld_n` be the symmetric monoidal ∞-category of topological `n`-manifolds that have a
finite good cover, with the spaces of embeddings for morphisms and disjoint union for tensor
product.  A homology theory for topological `n`-manifolds with values in a symmetric monoidal
∞-category `V` is a symmetric monoidal functor `F` from `Mfld_n` to `V` that satisfies
⊗-excision: it turns every collar-gluing `M' ∪_{M₀ × ℝ} M'' ≅ M` into a relative tensor
product, the gluing morphism `F(M') ⊗_{F(M₀ × ℝ)} F(M'') → F(M)` being an equivalence.  These
functors are the vertices of a full ∞-subcategory `H(Mfld_n, V)` of the ∞-category of
symmetric monoidal functors.

## Main definitions

* `FactorizationHomology.TensorExcisiveFunctor n q`: the ∞-category `H(Mfld_n, V)`, for the
  symmetric monoidal ∞-category `V` presented by `q : V ⟶ N(Fin_*)`.
* `FactorizationHomology.TensorExcisiveFunctor.toHom n q F`: the functor from `n`-manifolds to
  `V` underlying the vertex `F`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable (n : ℕ) {V : SSet.{u+1}} (q : V ⟶ NFin.{u+1})

/-- The ∞-category `H(Mfld_n, V)` of the **homology theories for topological `n`-manifolds**
with values in the symmetric monoidal ∞-category `V` presented by `q : V ⟶ N(Fin_*)`: the
symmetric monoidal functors from `n`-manifolds to `V` that satisfy ⊗-excision.  It is the
∞-category `FactorizationHomology.HomologyTheory n q`: the full simplicial subset of the
∞-category of symmetric monoidal functors from `Mfld_n` to `V` spanned by the functors `F`
with `FactorizationHomology.IsExcisive n q F`.  A vertex is such a functor, and the simplices
are all the simplices of the ∞-category of symmetric monoidal functors whose vertices are such
functors.

Here `Mfld_n` is the ∞-category of the topological `n`-manifolds that have a finite good
cover, closed or not; its morphisms are the embeddings, which form a space with the
compact-open topology, and its symmetric monoidal structure is disjoint union.  A functor `F`
satisfies ⊗-excision when, for every collar-gluing `M' ∪_{M₀ × ℝ} M'' ≅ M`, the gluing
morphism `F(M') ⊗_{F(M₀ × ℝ)} F(M'') → F(M)` is an equivalence.  A collar-gluing is a
continuous map `f : M → [-1, 1]` that is a bundle over `(-1, 1)`; its pieces are
`M' = f ⁻¹' [-1, 1)` and `M'' = f ⁻¹' (-1, 1]`, and `M₀ = f ⁻¹' {0}`.  The relative tensor
product is the colimit of the values of `F` on the preimages under `f` of the `1`-disks of
`[-1, 1]`, and the gluing morphism is the map from this colimit to `F(M)` induced by the
inclusions of the preimages; so the gluing morphism is an equivalence exactly when `F(M)`,
with the maps induced by these inclusions, is that colimit.

See more: ayala-francis-factorization-homology p.3
Convention: H(Mfld_n, V), the collection of homology theories, as an ∞-category: the full subcategory of the symmetric monoidal functors spanned by those satisfying ⊗-excision: for a collar-gluing f of M over the interval from -1 to 1, F(M) is the colimit of the F(f⁻¹ U) over the 1-disks U of that interval. -/
noncomputable def TensorExcisiveFunctor [IsSymmetricMonoidal q] : SSet.QCat.{u+1} :=
  HomologyTheory n q

/-- The functor underlying a vertex of the ∞-category of the functors that satisfy
⊗-excision: the map from `MfldOp n` to `V` that the vertex `F` is.  A vertex of this
∞-category is a vertex of a simplicial subset of the simplicial set of maps from `MfldOp n` to
`V`, and a vertex of that simplicial set is a map of simplicial sets. -/
noncomputable def TensorExcisiveFunctor.toHom [IsSymmetricMonoidal q]
    (F : (TensorExcisiveFunctor n q).obj _⦋0⦌) : MfldOp.{u} n ⟶ V :=
  (homVertexEquiv _ V).symm F.1.1

end FactorizationHomology
