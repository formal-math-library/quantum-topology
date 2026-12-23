/-
Two adjacent points changing their order in a word.
-/
import Canon.Lemmas.CategoryTheory.BraidSlideChain

/-!
# Adjacent points that change their order

When one of two adjacent points moves to the other side of the other one in the same gap, the
product of the two is unchanged if it is the first point that moves, and turns by the monodromy
if it is the second.

## Main results

* `BraidSlide.blockIso_moveFirst`, `BraidSlide.blockIso_moveSecond`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.BraidSlide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The frame at an adjacent configuration, backwards, behind the product. -/
@[reassoc]
theorem blockIso_comp_frameOuter_inv (o : Bool) (S T : C) (l : List C) (c : Bool) (i : ℕ) :
    (blockIso o S T l c i).hom ≫ (frameOuter o o S T (adjSlot c i) l).inv =
      (place o (S ⊗ T) l i).inv ≫ (α_ S T (word l)).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, frameOuter_adjSlot, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc]

/-- The first point changing its side leaves the product as it is. -/
@[reassoc]
theorem blockIso_moveFirst (o : Bool) (S T : C) (l : List C) (c c' : Bool) (i : ℕ) :
    (blockIso o S T l c i).hom ≫ (moveFirst o o S T l (adjSlot c i) (adjSlot c' i)).hom =
      (blockIso o S T l c' i).hom := by
  simp only [moveFirst, Iso.trans_hom, Iso.symm_hom, blockIso_comp_frameOuter_inv_assoc,
    frameOuter_adjSlot, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]

/-- The second point changing its side turns the product by the monodromy. -/
@[reassoc]
theorem blockIso_moveSecond (o : Bool) (S T : C) (l : List C) (c c' : Bool) (i : ℕ) :
    (blockIso o S T l c i).hom ≫ (moveSecond o o S T l (adjSlot c i) (adjSlot c' i)).hom =
      insMap (linkTwist o S T c c').hom l i ≫ (blockIso o S T l c' i).hom := by
  have h := link_eq_block o S T l c i i (adjSlot c' i)
  have hm : (movePoint o (S ⊗ T) l i i).hom = 𝟙 _ := by simp [movePoint]
  rw [hm, Category.id_comp, secondBefore_adjSlot] at h
  rw [← cancel_mono (moveFirst o o S T l (adjSlot c' i) (adjSlot c i)).hom, Category.assoc,
    Category.assoc, blockIso_moveFirst]
  exact h

/-- The product behind two adjacent points, the other point named first. -/
theorem blockIso_true_eq (o : Bool) (S T : C) (l : List C) (i : ℕ) :
    (blockSplit T S i l).hom ≫ (swapAdj S T i l).hom =
      insMap (crossing o S T).inv l i ≫ (blockIso o S T l true i).hom := by
  simp only [blockIso, insMapIso, Iso.trans_hom, insMap_comp_assoc, Iso.inv_hom_id, insMap_id,
    Category.id_comp]

end CategoryTheory.BraidSlide
