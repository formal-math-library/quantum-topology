import Canon.CategoryTheory.Localization.Enriched.DiagramCategory
import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar

universe w v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable (D : Type w) [SmallCategory D] {M : Type u} [Category.{v} M] [HomotopicalCategory M]
  [HasCoproducts.{w} M] [∀ H : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ M, HasCoend H]

/-- The *bar `V`-homotopical structure* on the diagram category `D ⥤ M`, for the deformations
`(Q, q)`, `(R, r)` of `M`: the bar resolution `F ↦ B(D, D, F)`, the two-sided bar construction
`d ↦ B(D(−, d), D, F)` realized with the tensor `T : sSet ⥤ M ⥤ M` (`barIso`), with an
augmentation `ε : B(D, D, F) → F` that is a weak equivalence at every `QF`. Its left deformation is
`B(D, D, Q−) → Q− → 1` and its right deformation is `R ∘ −` (those of `toBarHomotopicalStructure`).
Regime: `D` is an ordinary small category and `V = sSet`, acting on `M` by a bifunctor `T` with
no unit, associativity or copower axioms (a binder: the user must pass the tensor of `M`; for
`T(K, Y) = π₀K × Y`, `B(D, D, −) ≅ 𝟭`); `M` has the coproducts and coends that `B(D, D, −)`
needs.
Not claimed: that `ε` is the canonical augmentation (a field, with only the law at `QF`); that
`D ⥤ M` with these deformations is a `V`-homotopical category (Lemma 10.3.2).

Original citation: Riehl, Categorical Homotopy Theory, §10.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Theorem 20.8; Lemma 13.5; Blumberg, Mandell, Localization for THH(ku), arXiv:1111.4003, Definition
1.4.3.
Catalogue: ht-def-bar-and-cobar-v-homotopical-structures-on-a-diagram-category. -/
structure TwoSidedBarHomotopicalStructure (T : SSet.{w} ⥤ M ⥤ M) (Q : LeftDeformation M)
    (R : RightDeformation M) extends BarHomotopicalStructure D Q R where
  /-- The resolution is the two-sided bar construction `B(D, D, −)`. -/
  barIso : bar ≅ SimplicialObject.barResolution T

end HomotopicalAlgebra
