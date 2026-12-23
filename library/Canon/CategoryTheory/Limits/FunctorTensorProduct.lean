import Mathlib.CategoryTheory.Limits.Shapes.End

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

open CategoryTheory Opposite

namespace CategoryTheory.Limits

variable {A : Type u₁} [Category.{v₁} A] {V : Type u₂} [Category.{v₂} V]
  {M : Type u₃} [Category.{v₃} M] {N : Type u₄} [Category.{v₄} N]

/-- The bifunctor `(a', a) ↦ F a' ⊗ G a : Aᵒᵖ × A → N` whose coend is the functor tensor product,
for a bifunctor `⊗ = T : V × M → N`, a contravariant `F : Aᵒᵖ → V` and a covariant `G : A → M`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.2.9, paragraph before Proposition
A.2.9.26; Riehl, Inductive presentations of generalized Reedy categories, Notation 4.8; Loregian,
Coend calculus, arXiv:1501.02503.
Original citation: Riehl, Categorical Homotopy Theory, §4.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.2.9, prose before Proposition A.2.9.26;
Riehl, Inductive presentations of generalized Reedy categories, Notation 4.8; Loregian, Coend
calculus, arXiv:1501.02503.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
@[simps!]
def functorTensorProductDiagram (T : V ⥤ M ⥤ N) (F : Aᵒᵖ ⥤ V) (G : A ⥤ M) : Aᵒᵖ ⥤ A ⥤ N :=
  F ⋙ T ⋙ (Functor.whiskeringLeft A M N).obj G

/-- The functor tensor product `F ⊗_A G = ∫^{a ∈ A} F a ⊗ G a` of `F : Aᵒᵖ → V` and `G : A → M`
with respect to a bifunctor `⊗ = T : V × M → N`: the coend of `(a', a) ↦ F a' ⊗ G a`, i.e. the
coequalizer of `∐_{f : a → b} F b ⊗ G a ⇉ ∐_a F a ⊗ G a` given by the actions of `A` on `F`
and on `G`. It exists when that coend does. Riehl–Verity's display prints the `A(a, b)`-summand
as `F a ⊗ G b`; it is read as `F b ⊗ G a`, as in Riehl (4.1.1).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.2.9, paragraph before Proposition
A.2.9.26; Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
§19.
Original citation: Riehl, Categorical Homotopy Theory, §4.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.2.9, prose before Proposition A.2.9.26;
Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §19.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
noncomputable def functorTensorProduct (T : V ⥤ M ⥤ N) (F : Aᵒᵖ ⥤ V) (G : A ⥤ M)
    [HasCoend (functorTensorProductDiagram T F G)] : N :=
  coend (functorTensorProductDiagram T F G)

/-- The bifunctor `(d', d) ↦ {G d', F d} : Aᵒᵖ × A → N` whose end is the functor cotensor
product, for a bifunctor `{−,−} = P : Vᵒᵖ × M → N` and covariant `G : A → V`, `F : A → M`.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 1.7.
Catalogue: ht-def-functor-cotensor-product-end. -/
@[simps!]
def functorCotensorProductDiagram (P : Vᵒᵖ ⥤ M ⥤ N) (G : A ⥤ V) (F : A ⥤ M) :
    Aᵒᵖ ⥤ A ⥤ N :=
  G.op ⋙ P ⋙ (Functor.whiskeringLeft A M N).obj F

/-- The functor cotensor product (functor hom) `{G, F}^A = ∫_{d ∈ A} {G d, F d}` of `G : A → V`
and `F : A → M` with respect to a bifunctor `{−,−} = P : Vᵒᵖ × M → N`: the end of
`(d', d) ↦ {G d', F d}`, i.e. the equalizer of `∏_d {G d, F d} ⇉ ∏_{f : d → d'} {G d, F d'}`.
It exists when that end does. It is an end, not a coend.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Riehl, Verity, The theory and practice of Reedy categories, arXiv:1304.6871, Definition 1.7.
Catalogue: ht-def-functor-cotensor-product-end. -/
noncomputable def functorCotensorProduct (P : Vᵒᵖ ⥤ M ⥤ N) (G : A ⥤ V) (F : A ⥤ M)
    [HasEnd (functorCotensorProductDiagram P G F)] : N :=
  end_ (functorCotensorProductDiagram P G F)

end CategoryTheory.Limits
