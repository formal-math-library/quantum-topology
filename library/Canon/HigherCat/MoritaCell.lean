/-
The cells of a higher Morita category given by composite algebras.
-/
import Canon.HigherCat.AlgUple
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.UnderlyingSegal
import Canon.InfinityCat.RelativeTensor

/-!
# The cells of the higher Morita category

Let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be an infinity-category with `n` compatible tensor products and good
relative tensor products.  The objects of its higher Morita category are algebras, the
morphisms between two algebras are bimodules, and so on: the cells of each shape come from the
composite algebras of that shape and, in the last direction, from the chains of maps between
them.  To say which cell of a space `X` a chain gives one needs to know how `X` is a higher
Morita category.  We record this as the data of a presentation of `X`.  A chain of `j` maps of
shape `I` is a map of two variables from the nerve of the opposite of `Δⁿ_{/I}` and the
`j`-simplex to `C`.  A single algebra `𝒜` gives the constant chain `fst _ _ ≫ 𝒜`.

## Main definitions

* `HigherCat.algCell K c`: the point of the uple space of all maps given by the chain `c`.
* `HigherCat.MoritaPresentation p X`: an uple space of composite algebras of `p` with a map
  that exhibits `X` as the completion of its underlying fold Segal space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace HigherCat

open InfinityCat

variable {n : ℕ} {C : SSet.{u}}

/-- The point of the level `K = (I, [j])` of the uple space of all maps given by a map `c`
from the product of the nerve of the opposite of `Δⁿ_{/I}` with the `j`-simplex to `C`: the
chain of `j` maps whose `r`th term is the restriction of `c` to the vertex `r`. -/
noncomputable def algCell (K : Fin (n + 1) → SimplexCategory)
    (c : NDelta.over.{u} ((initFunctor n).obj K) ⊗ stdSimplex.{u}.obj (K (Fin.last n)) ⟶ C) :
    (((algAmbient n).obj C).obj (op K)) _⦋0⦌ :=
  homVertexEquiv _ _ (MonoidalClosed.curry c)

/-- A *presentation* of an `(n + 1)`-uple simplicial space `X` as the higher Morita category
`Alg_(n)(S)` of the infinity-category `S` with `n` compatible tensor products given by
`p : C ⟶ N((Δⁿ)ᵒᵖ)`, where `p` has good relative tensor products: the data whose existence
defines `HigherCat.IsHigherMoritaCategory p X`.  Its uple space `uple` is the uple space of
composite algebras of `p`, as a part of the uple space of all maps to `C`: it is determined by
`p` up to a unique isomorphism over the latter, having at the level `(I, [m])` exactly the
chains of `m` maps of composite algebras of shape `I`, and the restrictions as structure maps.
The map `toCategory` exhibits `X` as a completion of the fold Segal space underlying it.  A
space has a presentation exactly when it is a higher Morita category of `p`; the presentation
is the data of the identification, through which algebras and bimodules name the cells of `X`.
That a presentation exists for every `p` as above is a theorem of Haugseng, not assumed here.

Convention: the recursion is unwound by Haugseng: completion of the fold space under the uple space of composite algebras with its maps to C, so fixed by p; (∞, n+1)-categories are complete (n+1)-fold Segal spaces; good S: only good relative tensor products are asked, for all n; a structure, to name cells.

See more: lurie-classification-tft-cobordism-hypothesis p.88
See more: lurie-classification-tft-cobordism-hypothesis p.89; lurie-classification-tft-cobordism-hypothesis p.88 -/
structure MoritaPresentation (p : C ⟶ NDelta.{u} n) (X : NUpleSimplicialSpace.{u} (n + 1)) where
  /-- The uple space of composite algebras. -/
  uple : NUpleSimplicialSpace.{u} (n + 1)
  /-- The inclusion of the uple space of composite algebras in that of all maps to `C`. -/
  toMaps : uple ⟶ (algAmbient n).obj C
  /-- The map to `X` from the fold Segal space underlying the composite algebras. -/
  toCategory : (underlyingSegal (n + 1)).obj uple ⟶ X
  /-- The base `p` is an infinity-category with `n` compatible tensor products. -/
  isDeltaMonoidal : IsDeltaMonoidal n p
  /-- Each of the tensor products has good relative tensor products. -/
  hasGoodRelativeTensorProducts : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r
  /-- The image of `toMaps` consists, in each shape, of the composite algebras. -/
  isAlgEmbedding : IsAlgEmbedding p toMaps
  /-- The space `X` is the completion of the underlying fold Segal space. -/
  isCompletion : IsCompletion toCategory

end HigherCat
