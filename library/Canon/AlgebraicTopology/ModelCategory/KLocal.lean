import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Objects of a model category that are local for a class of maps

For a class `K` of maps of a model category `M`, the `K`-local objects: the fibrant objects `Z`
for which every map of `K` induces a bijection on homotopy classes of maps into `Z`.
-/

universe w w' v u

open CategoryTheory

namespace HomotopicalAlgebra

/-- An object `Z` of a model category `M` is *`K`-local*, for a class `K` of maps of `M`, when
`Z` is fibrant and, for every map `f : X ⟶ Y` in `K`, precomposition with `f` is a bijection
`f^* : [Y, Z] → [X, Z]`. Here `[A, B]` is the set of maps from `A` to `B` in the homotopy
category of `M`, and `f^*` sends `g` to the composite of the image of `f` with `g`.

Convention: the homotopy category is given as a functor `γ : M ⥤ Ho` that is a localization of `M` at its weak equivalences, and `[A, B]` is the set of maps `γ A ⟶ γ B`; any two such functors give the same `K`-local objects.

See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 3.1 (A = HoM);
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.437.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 3.1 (A = HoM);
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067 -/
def IsKLocal {M : Type u} [Category.{v} M] [ModelCategory M] (K : MorphismProperty M)
    {Ho : Type w} [Category.{w'} Ho] (γ : M ⥤ Ho) [γ.IsLocalization (weakEquivalences M)]
    (Z : M) : Prop :=
  IsFibrant Z ∧ ∀ ⦃X Y : M⦄ (f : X ⟶ Y), K f →
    Function.Bijective fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map f ≫ g

end HomotopicalAlgebra
