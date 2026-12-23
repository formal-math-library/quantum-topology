import Canon.Lemmas.CobordismLow.Companions.SheetCells

/-!
# The comparison of bordisms of arcs over one bijection

A bijection of framed points is promoted to a bordism by the product with an interval, reglued at
one end by the bijection. The bordisms of this form over one bijection are isomorphic by one
2-cell, the class of the isomorphism of the two products. This gives the cells by which the
promotion respects identities, composition and disjoint union.

## Main definitions

* `CobordismLow.FramedBordism.IsArcsOver φ A`: `A` is a bordism of arcs over `φ`.
* `CobordismLow.FramedTwoCell.arcsComparison`: the 2-cell between two bordisms of arcs over one
  bijection.

## Main results

* `CobordismLow.FramedTwoCell.arcsComparison_eq_sheetCell`: the comparison is computed by any
  relabellings of sheets onto the two bordisms.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open FramedPoints
open FramedBordism (Relabelling cylinder)

variable {X Y Z : FramedPoints} {φ : X.Bijection Y} {ψ : Y.Bijection Z} {A B : X ⟶ Y} {L : ℝ}
  {hL : 0 ≤ L}

namespace FramedBordism

/-- A bordism is made of arcs over a bijection of framed points: the product of the source with
an interval of some length is relabelled onto it, by the identity at the start and by the
bijection at the end. -/
def IsArcsOver (φ : X.Bijection Y) (A : X ⟶ Y) : Prop :=
  ∃ (L : ℝ) (hL : 0 ≤ L), Nonempty (Relabelling (.refl X) φ (cylinder X L hL) A)

/-- A bordism onto which a sheet is relabelled is made of arcs. -/
theorem IsArcsOver.of_relabelling (a : Relabelling (.refl X) φ (cylinder X L hL) A) :
    IsArcsOver φ A :=
  ⟨L, hL, ⟨a⟩⟩

/-- The arcs over a bijection are made of arcs over it. -/
theorem isArcsOver_arcs (φ : X.Bijection Y) :
    IsArcsOver φ (FramedBordism.arcs φ : X ⟶ Y) :=
  .of_relabelling (Relabelling.arcs φ)

/-- An identity is made of arcs over the identity. -/
theorem isArcsOver_id (X : FramedPoints) :
    IsArcsOver (Bijection.refl X) (𝟙 X : X ⟶ X) :=
  .of_relabelling (hL := le_rfl) (Relabelling.refl (cylinder X 0 le_rfl))

/-- A composite of bordisms of arcs is made of arcs over the composite bijection. -/
theorem IsArcsOver.comp {C : Y ⟶ Z} (hA : IsArcsOver φ A) (hC : IsArcsOver ψ C) :
    IsArcsOver (φ.trans ψ) (A ≫ C) :=
  match hA, hC with
  | ⟨_, _, ⟨a⟩⟩, ⟨_, _, ⟨c⟩⟩ => .of_relabelling (A := A ≫ C) (a.compSheet c)

end FramedBordism

namespace FramedTwoCell

open FramedBordism (IsArcsOver)

/-- The canonical 2-cell between two bordisms of arcs over one bijection: the class of the
isomorphism between them that is the identity on the product they come from. It does not depend
on the chosen relabellings, by `arcsComparison_eq_sheetCell`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: a bordism of arcs is any one onto which a product is relabelled keeping height, time and framing; its isomorphism with another is made a 2-bordism by carrying the cylinder of the product along the two relabellings, which are chosen and do not affect the class. -/
def arcsComparison (hA : IsArcsOver φ A) (hB : IsArcsOver φ B) : A ≅ B :=
  sheetCell hA.choose_spec.choose_spec.some hB.choose_spec.choose_spec.some

/-- The comparison is computed by any relabellings of sheets onto the two bordisms. -/
theorem arcsComparison_eq_sheetCell {φ' : X.Bijection Y} {L' : ℝ} {hL' : 0 ≤ L'}
    (hA : IsArcsOver φ A) (hB : IsArcsOver φ B)
    (a : Relabelling (.refl X) φ' (cylinder X L hL) A)
    (b : Relabelling (.refl X) φ' (cylinder X L' hL') B) :
    arcsComparison hA hB = sheetCell a b :=
  sheetCell_congr _ _ a b

end FramedTwoCell

end CobordismLow
