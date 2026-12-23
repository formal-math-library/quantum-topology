/-
Bicolimit cocones in a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Constant

/-!
# Bicolimit cocones in a bicategory

A cocone under a diagram in a bicategory is a bicolimit cocone if composition with it is an
equivalence from the category of 1-cells out of its vertex to the category of cocones.

* `ComparisonTheorems.TCPresentation.Diagrams.post`: composition with a cocone.
* `ComparisonTheorems.TCPresentation.Diagrams.IsBicolimit`: bicolimit cocones.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation.Diagrams

variable {B : Type v} [Bicategory.{w, w'} B] {K : SSet.{u}} {X : Diagrams K B} {Y : B}

/-- The composites of a cocone with the 1-cells out of its vertex. -/
@[simps]
def post (c : X ⟶ const K Y) (Z : B) : (Y ⟶ Z) ⥤ (X ⟶ const K Z) where
  obj g := c ≫ constMap K g
  map θ := c ◁ constHom K θ
  map_id g := modification_ext fun x => whiskerLeft_id (c.app x) g
  map_comp θ θ' := modification_ext fun x => whiskerLeft_comp (c.app x) θ θ'

/-- A cocone is a *bicolimit cocone* if composition with it is an equivalence from the category of
1-cells out of its vertex to the category of cocones. -/
def IsBicolimit (c : X ⟶ const K Y) : Prop :=
  ∀ Z : B, (post c Z).IsEquivalence

end ComparisonTheorems.TCPresentation.Diagrams
