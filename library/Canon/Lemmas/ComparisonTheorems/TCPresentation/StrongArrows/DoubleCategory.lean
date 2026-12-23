/-
The double category of algebras in the categories of strong arrows.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Chains
import Canon.Lemmas.HigherCat.AlgDeltaUnique

/-!
# Algebras in the categories of strong arrows

Let `π` be the rows of a symmetric monoidal `(∞, 1 + m)`-category `C`.  For an ordinal `[j]` and a
multi-index `l` of length `m` the strong arrows of shape `([j], l)` form a symmetric monoidal
infinity-category, the functors from a walking string of cells to `C`.  The composite algebras in
these categories, with their equivalences, form an `(n + 1 + m)`-uple simplicial space: the double
category whose underlying category is the even higher Morita category of algebras and strong
morphisms in `C`.

## Main definitions

* `ComparisonTheorems.TCPresentation.StrongArrows.strongAlg`: the composite algebras in a power of the
  strong arrows.
* `ComparisonTheorems.TCPresentation.StrongArrows.IsStrongAlgebras`: the `Γ`-object of algebras in the
  categories of strong arrows.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open SSet
open InfinityCat HigherCat

namespace ComparisonTheorems.TCPresentation.StrongArrows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The infinity-category of composite algebras of shape `I` in the `k`-th power of the symmetric
monoidal infinity-category of strong arrows of shape `(K, l)` in the rows `π`.  The vertex `v₀` of
`K` is where the strong arrows are compared with the pointed finite sets, over which they are
constant. -/
noncomputable abbrev strongAlg (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) {K : SSet.{u}} (v₀ : K _⦋0⦌) :=
  compositeAlg (deltaPower.proj (strongMaps.proj (𝒱.map (toZero l).op) (π.app (op l)) v₀) n k) I

/-- A map `δ` from a functor `D` on Segal's category `Γ` to the `Γ`-object of all maps into the
powers of the rows `𝒱` *embeds `D` as the algebras in the categories of strong arrows* of the rows
`π` if it is injective at every level and its image at `⟨k⟩` and at a multi-index `(I, [j], l)` is
the space of composite algebras of shape `I` in the `k`-th power of the strong arrows of shape
`([j], l)`, with their equivalences.  So `D⟨1⟩` is the double category `(I; j, l) ↦ Alg(Cⱼₗ)_I` of
algebras in the categories `Cⱼₗ` of strong arrows of the category `C` with the rows `π`. -/
def IsStrongAlgebras (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (δ : D ⟶ rowsAmbient 𝒱 n) : Prop :=
  ∀ (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory),
    let X := strongAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) (stdSimplex.objEquiv.{u}.symm
        (SimplexCategory.const ⦋0⦌ ((takeFunctor (n + 1) m).obj K (Fin.last n)) 0))
    Mono ((δ.app k).app (op K)) ∧ Subcomplex.range ((δ.app k).app (op K)) =
      Subcomplex.range ((InfinityCat.core (X : SSet.{u})).ι ≫ toChains X)

/-- The `Γ`-object of algebras in the categories of strong arrows is unique up to isomorphism. -/
theorem IsStrongAlgebras.exists_iso {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {δ : D ⟶ rowsAmbient 𝒱 n}
    {δ' : D' ⟶ rowsAmbient 𝒱 n} (h : IsStrongAlgebras π δ) (h' : IsStrongAlgebras π δ') :
    ∃ e : D ≅ D', e.hom ≫ δ' = δ :=
  exists_natIso_of_range_eq δ δ' (fun k K => (h k K.unop).1) (fun k K => (h' k K.unop).1)
    fun k K => (h k K.unop).2.trans (h' k K.unop).2.symm

end ComparisonTheorems.TCPresentation.StrongArrows
