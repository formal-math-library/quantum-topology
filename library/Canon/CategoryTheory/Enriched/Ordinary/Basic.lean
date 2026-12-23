import Mathlib.CategoryTheory.Adjunction.Parametrized
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

namespace CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- A *two-variable adjunction* `(F, G, H) : C₁ × C₂ → C₃` between bifunctors
`F : C₁ ⥤ C₂ ⥤ C₃`, `G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂` and `H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁` is a choice of bijections
`C₃(F(m,n),p) ≅ C₂(n,G(m,p)) ≅ C₁(m,H(n,p))` natural in `m`, `n` and `p`. It is recorded as two
adjunctions with a parameter: `adj₁ : F ⊣₂ G` gives the first bijection, natural in all three
variables, and `adj₂ : F.flip ⊣₂ H` the second; the third is their composite. The categories
are ordinary (unenriched) and may live in any universes.

Original citation: Riehl, Categorical Homotopy Theory, §10.1.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.1; Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition
5.5.1; Riehl, Monoidal algebraic model structures, arXiv:1109.2883.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.2.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.1; Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), Definition
5.5.1; Riehl, Monoidal algebraic model structures, arXiv:1109.2883.
Catalogue: ht-def-two-variable-adjunction. -/
structure TwoVariableAdjunction {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
    [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]
    (F : C₁ ⥤ C₂ ⥤ C₃) (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) (H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁) where
  /-- The bijections `C₃(F(m,n),p) ≅ C₂(n,G(m,p))`, natural in `m`, `n`, `p`. -/
  adj₁ : F ⊣₂ G
  /-- The bijections `C₃(F(m,n),p) ≅ C₁(m,H(n,p))`, natural in `m`, `n`, `p`. -/
  adj₂ : F.flip ⊣₂ H

namespace MonoidalCategory

/-- A *closed `V`-module* structure on a category `M` acted on by a monoidal category `V`
(the action `v ⊙ₗ m` with its natural associativity isomorphism `(v ⊗ w) ⊙ₗ m ≅ v ⊙ₗ (w ⊙ₗ m)`
and unit isomorphism `𝟙_ V ⊙ₗ m ≅ m`, coherent with the associator and unitors of `V`, is the
instance `MonoidalLeftAction V M`) consists of a cotensor bifunctor `{-, -} : Vᵒᵖ ⥤ M ⥤ M` and a
`V`-valued hom bifunctor `hom : Mᵒᵖ ⥤ M ⥤ V` such that `(⊙ₗ, {}, hom) : V × M → M` is a
two-variable adjunction, i.e. `M(v ⊙ₗ m, p) ≅ M(m, {v, p}) ≅ V(v, hom(m, p))` naturally.

Original citation: Riehl, Categorical Homotopy Theory, §10.1.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 14.3.
Catalogue: ht-def-closed-v-module. -/
structure ClosedModule (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
    (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction V M] where
  /-- The cotensor `{v, m}`, contravariant in `v`. -/
  cotensor : Vᵒᵖ ⥤ M ⥤ M
  /-- The `V`-object of morphisms `hom(m, p)`, contravariant in `m`. -/
  enrichedHom : Mᵒᵖ ⥤ M ⥤ V
  /-- The action, the cotensor and the hom form a two-variable adjunction `V × M → M`. -/
  twoVariableAdjunction :
    TwoVariableAdjunction (MonoidalLeftAction.curriedAction V M) cotensor enrichedHom

end MonoidalCategory

end CategoryTheory
