import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.Yoneda
import Mathlib.SetTheory.Cardinal.Regular

namespace CategoryTheory

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

namespace MorphismProperty

/-- Let `W` be a class of maps of `C` and `κ` a regular cardinal. An object `X` is `κ`-small
relative to `W` if for every regular cardinal `μ` with `κ ≤ μ` and every `μ`-sequence
`F : μ ⥤ C` (a functor continuous at limit ordinals) all of whose maps lie in `W`, the natural
map `colim_μ Hom(X, F) → Hom(X, colim_μ F)` is a bijection, i.e. `Hom(X, -)` preserves the
colimit of `F`. The standing hypotheses (`C` cocomplete, `W` closed under transfinite
composition) are not arguments of the definition; they are imposed where the notion is used.
The ordinal `0` is not a limit: `Order.IsSuccLimit` excludes the least element `⊥`, so
`F.IsWellOrderContinuous` imposes nothing at `⊥`: it lets `F(⊥)` be any object. The source
(p. 416) does not say whether `0` is a limit ordinal; if it were, the source `V(∅)` of every
transfinite composition would be an initial object (informal argument: the colimit of the empty
diagram is initial). Lemma 1.2 (p. 416), on factorizations through `I`-cell maps, supports the
reading adopted here: the source of `i` is the source of `f`, which may be any object of `C`;
were `0` a limit ordinal, an `i` that is a transfinite composition would force the source of
`f` to be initial.
At `W = ⊤` with `C` cocomplete, dropping the continuity of `F` does not change the notion
(informal argument: for any functor `F : μ ⥤ C`, the functor `α ↦ colim_{γ<α} F(γ)` is a
`μ`-sequence with value `F(α)` at `α + 1`, and the successors are cofinal in `μ`). Nothing of
the kind is claimed for other `W`.
DIFFERS FROM THE PRINT: this definition departs from the one printed on p. 416.
Catalogue: ht-def-small-object-relative-smallness. -/
def IsCardinalSmallRelativeTo (W : MorphismProperty C) (X : C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop :=
  ∀ (μ : Cardinal.{w}) [Fact μ.IsRegular], κ ≤ μ → ∀ (F : μ.ord.ToType ⥤ C)
    [F.IsWellOrderContinuous], (∀ ⦃i j : μ.ord.ToType⦄ (g : i ⟶ j), W (F.map g)) →
      PreservesColimit F (coyoneda.obj (Opposite.op X))

/-- An object `X` is small relative to a class of maps `W` if it is `κ`-small relative to `W`
for some regular cardinal `κ` (in the universe `w`). The standing hypotheses (`C` cocomplete,
`W` closed under transfinite composition) are not arguments of the definition; they are
imposed where the notion is used.
DIFFERS FROM THE PRINT: this definition departs from the one printed on p. 416.
Catalogue: ht-def-small-object-relative-smallness. -/
@[pp_with_univ]
def IsSmallRelativeTo (W : MorphismProperty C) (X : C) : Prop :=
  ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsCardinalSmallRelativeTo W X κ

end MorphismProperty

end CategoryTheory
