import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.Bicategory
import Canon.Models.AlgebraicTopology.TQFT.FiniteGauge.CorBG

noncomputable section

namespace BicategorySanity

open CategoryTheory CategoryTheory.FinGroupoid CorBGModel

open scoped CategoryTheory.FinGroupoid CategoryTheory.Bicategory

/-- In `Cor_2`, the left and right unitors of the identity 1-morphism of `BG` agree (Mathlib's
`Bicategory.unitors_equal`, a consequence of the pentagon and triangle): their graphs
`Y ×^h_Y Y → Y`, `(y, y', a) ↦ y'` and `(y, y', a) ↦ y`, are equivalent over both legs. Their
second legs are different functors (not proved here), so the statement holds only up to the
identification of apexes (not proved here).
See more: Teleman, Five lectures on topological field theory, §3.4 and §3.7, pdf pp. 14, 16.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem unitors_equal_BG :
    (Hom2.leftUnitor I).toHom2.EquivOver (Hom2.rightUnitor I).toHom2 :=
  Hom2Class.mk_eq_mk_iff.1 (Bicategory.unitors_equal (B := FinGroupoid.{0}) (a := BGf))

/-- In `Cor_2` the pentagon holds at `Sq, I, Sq, Sq` in Mathlib's notation (the instance's field).
See more: Teleman, Five lectures on topological field theory, §3.4, pdf p. 14.
Catalogue: qt-def-the-correspondence-2-category-cor-2-of-finite-groupoids. -/
theorem pentagon_BG :
    (α_ (SqF : BGf ⟶ BGf) (𝟙 BGf) SqF).hom ▷ SqF ≫
        (α_ (SqF : BGf ⟶ BGf) (𝟙 BGf ≫ SqF) SqF).hom ≫
          (SqF : BGf ⟶ BGf) ◁ (α_ (𝟙 BGf) (SqF : BGf ⟶ BGf) SqF).hom =
      (α_ (SqF ≫ 𝟙 BGf : BGf ⟶ BGf) SqF SqF).hom ≫
        (α_ (SqF : BGf ⟶ BGf) (𝟙 BGf) (SqF ≫ SqF)).hom :=
  Bicategory.pentagon _ _ _ _

end BicategorySanity
