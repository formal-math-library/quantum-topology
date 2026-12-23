import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionCells
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ShapeArrows

/-!
# The arrows of the walking adjunction

The two adjoints, the letter of the monad and the words of up to three letters as arrows of the
walking adjunction, their witnesses of composition, and the unit, the counit and their whiskered
forms as arrows between arrows, with the two triangle identities.

## Main definitions

* `HigherFusion.AdjunctionCells.left`, `right`, `letter`, `counitWord`, `leftWord`, `rightWord`.
* `HigherFusion.AdjunctionCells.unit`, `counit`, `action`.

## Main results

* `HigherFusion.AdjunctionCells.leftUnit_comp_action`, `rightUnit_comp_rightCounit`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.AdjunctionCells

/-- The levels of the walking adjunction have only constant paths. -/
theorem hasConstantPaths (L : (Fin 3 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths (adjunctionShape.obj L) :=
  hasConstantPaths_discrete _

/-- The left end of the left adjoint. -/
def one : adjunctionShape.Obj :=
  (FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) (𝟙 _)
    letters)

/-- The right end of the left adjoint. -/
def two : adjunctionShape.Obj :=
  (FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) (𝟙 _)
    letters)

/-- A segment of the string of letters. -/
abbrev segCell (i j : Fin 5) (h : i ≤ j) :
    ((adjunctionShape.curry _⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  (FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.mkOfLe i j h) (𝟙 _) letters)

/-- A triangle of the string of letters. -/
abbrev triCell (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) :
    ((adjunctionShape.curry _⦋2⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  (FreeAdjunctionCell.restrict (a := ⦋4⦌) (b := ⦋0⦌) (SimplexCategory.mkOfLeComp i j k h h') (𝟙 _)
    letters)

/-- A row of a cell of two segments and one step. -/
abbrev rowCell (w : FreeAdjunctionCell 2 1) (r : Fin 2) :
    ((adjunctionShape.curry _⦋2⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  (FreeAdjunctionCell.restrict (a := ⦋2⦌) (b := ⦋1⦌) (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) w)

/-- A segment of a cell of two segments and one step. -/
abbrev stepCell (w : FreeAdjunctionCell 2 1) (i j : Fin 3) (h : i ≤ j) :
    (((adjunctionShape.curry _⦋1⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌ :=
  (FreeAdjunctionCell.restrict (a := ⦋2⦌) (b := ⦋1⦌) (SimplexCategory.mkOfLe i j h) (𝟙 _) w)

/-- The arrow at a cell. -/
def arrow {x y : adjunctionShape.Obj}
    (c : ((adjunctionShape.curry _⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _) :
    (adjunctionShape.homSpace x y).Obj :=
  (exists_homCell_eq c h₀ h₁).choose

theorem homCell_arrow {x y : adjunctionShape.Obj}
    (c : ((adjunctionShape.curry _⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _) :
    homCell (K := op (zeroIndex 2)) (arrow c h₀ h₁) = c :=
  (exists_homCell_eq c h₀ h₁).choose_spec

/-- The left adjoint. -/
def left : (adjunctionShape.homSpace one two).Obj :=
  arrow (segCell 0 1 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_left : homCell (K := op (zeroIndex 2)) left = segCell 0 1 (by decide) :=
  homCell_arrow _ _ _

/-- The right adjoint. -/
def right : (adjunctionShape.homSpace two one).Obj :=
  arrow (segCell 1 2 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_right : homCell (K := op (zeroIndex 2)) right = segCell 1 2 (by decide) :=
  homCell_arrow _ _ _

/-- The letter of the monad: the left adjoint followed by the right one. -/
def letter : (adjunctionShape.homSpace one one).Obj :=
  arrow (segCell 0 2 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_letter : homCell (K := op (zeroIndex 2)) letter = segCell 0 2 (by decide) :=
  homCell_arrow _ _ _

/-- The source of the counit: the right adjoint followed by the left one. -/
def counitWord : (adjunctionShape.homSpace two two).Obj :=
  arrow (segCell 1 3 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_counitWord :
    homCell (K := op (zeroIndex 2)) counitWord = segCell 1 3 (by decide) :=
  homCell_arrow _ _ _

/-- The word left, right, left. -/
def leftWord : (adjunctionShape.homSpace one two).Obj :=
  arrow (segCell 0 3 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_leftWord : homCell (K := op (zeroIndex 2)) leftWord = segCell 0 3 (by decide) :=
  homCell_arrow _ _ _

/-- The word right, left, right. -/
def rightWord : (adjunctionShape.homSpace two one).Obj :=
  arrow (segCell 1 4 (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide)
    (by decide)) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem homCell_rightWord :
    homCell (K := op (zeroIndex 2)) rightWord = segCell 1 4 (by decide) :=
  homCell_arrow _ _ _

/-- A witness over a cell, with named sides. -/
theorem exists_witness {x y z : adjunctionShape.Obj}
    (c : ((adjunctionShape.curry _⦋2⦌).obj (op (zeroIndex 2))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _)
    (h₂ : shapeVertexAt adjunctionShape 2 c = objAt adjunctionShape z _)
    {A : (adjunctionShape.homSpace x y).Obj} {B : (adjunctionShape.homSpace y z).Obj}
    {D : (adjunctionShape.homSpace x z).Obj}
    (hA : ((adjunctionShape.curry.δ (2 : Fin 3)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      homCell (K := op (zeroIndex 2)) A)
    (hB : ((adjunctionShape.curry.δ (0 : Fin 3)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      homCell (K := op (zeroIndex 2)) B)
    (hD : ((adjunctionShape.curry.δ (1 : Fin 3)).app (op (zeroIndex 2))).app (op ⦋0⦌) c =
      homCell (K := op (zeroIndex 2)) D) :
    ∃ t : (adjunctionShape.compSpace x y z).Obj, witnessCell (K := op (zeroIndex 2)) t = c ∧
      objMap (adjunctionShape.compFirst x y z) t = A ∧
      objMap (adjunctionShape.compSecond x y z) t = B ∧
      objMap (adjunctionShape.compComposite x y z) t = D := by
  obtain ⟨t, ht⟩ := exists_witnessCell_eq (x := x) (y := y) (z := z) c h₀ h₁ h₂
  exact ⟨t, ht, homCell_injective hasConstantPaths ((homCell_compFirst t).trans
    ((congrArg _ ht).trans hA)), homCell_injective hasConstantPaths ((homCell_compSecond t).trans
    ((congrArg _ ht).trans hB)), homCell_injective hasConstantPaths
    ((homCell_compComposite t).trans ((congrArg _ ht).trans hD))⟩

/-- The witness of the letter. -/
theorem exists_witness_letter :
    ∃ t : (adjunctionShape.compSpace one two one).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 0 1 2 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst one two one) t = left ∧
      objMap (adjunctionShape.compSecond one two one) t = right ∧
      objMap (adjunctionShape.compComposite one two one) t = letter := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_right])
  all_goals (try rw [homCell_letter])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the identity of `1` and the left adjoint. -/
theorem exists_witness_oneLeft :
    ∃ t : (adjunctionShape.compSpace one one two).Obj,
      witnessCell (K := op (zeroIndex 2)) t = rowCell unitLeft 0 ∧
      objMap (adjunctionShape.compFirst one one two) t = adjunctionShape.idHom one ∧
      objMap (adjunctionShape.compSecond one one two) t = left ∧
      objMap (adjunctionShape.compComposite one one two) t = left := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_idHom])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the source of the counit. -/
theorem exists_witness_counitWord :
    ∃ t : (adjunctionShape.compSpace two one two).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 1 2 3 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst two one two) t = right ∧
      objMap (adjunctionShape.compSecond two one two) t = left ∧
      objMap (adjunctionShape.compComposite two one two) t = counitWord := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_right])
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_counitWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the letter and the left adjoint. -/
theorem exists_witness_letterLeft :
    ∃ t : (adjunctionShape.compSpace one one two).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 0 2 3 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst one one two) t = letter ∧
      objMap (adjunctionShape.compSecond one one two) t = left ∧
      objMap (adjunctionShape.compComposite one one two) t = leftWord := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_letter])
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_leftWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the left adjoint and the source of the counit. -/
theorem exists_witness_leftCounitWord :
    ∃ t : (adjunctionShape.compSpace one two two).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 0 1 3 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst one two two) t = left ∧
      objMap (adjunctionShape.compSecond one two two) t = counitWord ∧
      objMap (adjunctionShape.compComposite one two two) t = leftWord := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_counitWord])
  all_goals (try rw [homCell_leftWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the right adjoint and the letter. -/
theorem exists_witness_rightLetter :
    ∃ t : (adjunctionShape.compSpace two one one).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 1 2 4 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst two one one) t = right ∧
      objMap (adjunctionShape.compSecond two one one) t = letter ∧
      objMap (adjunctionShape.compComposite two one one) t = rightWord := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_right])
  all_goals (try rw [homCell_letter])
  all_goals (try rw [homCell_rightWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the source of the counit and the right adjoint. -/
theorem exists_witness_counitWordRight :
    ∃ t : (adjunctionShape.compSpace two two one).Obj,
      witnessCell (K := op (zeroIndex 2)) t = triCell 1 3 4 (by decide) (by decide) ∧
      objMap (adjunctionShape.compFirst two two one) t = counitWord ∧
      objMap (adjunctionShape.compSecond two two one) t = right ∧
      objMap (adjunctionShape.compComposite two two one) t = rightWord := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_counitWord])
  all_goals (try rw [homCell_right])
  all_goals (try rw [homCell_rightWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the left adjoint and the identity of `2`. -/
theorem exists_witness_leftTwo :
    ∃ t : (adjunctionShape.compSpace one two two).Obj,
      witnessCell (K := op (zeroIndex 2)) t = rowCell counitLeft 1 ∧
      objMap (adjunctionShape.compFirst one two two) t = left ∧
      objMap (adjunctionShape.compSecond one two two) t = adjunctionShape.idHom two ∧
      objMap (adjunctionShape.compComposite one two two) t = left := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_idHom])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the right adjoint and the identity of `1`. -/
theorem exists_witness_rightOne :
    ∃ t : (adjunctionShape.compSpace two one one).Obj,
      witnessCell (K := op (zeroIndex 2)) t = rowCell unitRight 0 ∧
      objMap (adjunctionShape.compFirst two one one) t = right ∧
      objMap (adjunctionShape.compSecond two one one) t = adjunctionShape.idHom one ∧
      objMap (adjunctionShape.compComposite two one one) t = right := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_right])
  all_goals (try rw [homCell_idHom])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The witness of the identity of `2` and the right adjoint. -/
theorem exists_witness_twoRight :
    ∃ t : (adjunctionShape.compSpace two two one).Obj,
      witnessCell (K := op (zeroIndex 2)) t = rowCell counitRight 1 ∧
      objMap (adjunctionShape.compFirst two two one) t = adjunctionShape.idHom two ∧
      objMap (adjunctionShape.compSecond two two one) t = right ∧
      objMap (adjunctionShape.compComposite two two one) t = right := by
  refine exists_witness _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try rw [homCell_idHom])
  all_goals (try rw [homCell_right])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- An arrow between arrows at a cell. -/
def twoArrow {x y : adjunctionShape.Obj} {A B : (adjunctionShape.homSpace x y).Obj}
    (c : (((adjunctionShape.curry _⦋1⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _)
    (hA : shapeVertexAt (adjunctionShape.curry _⦋1⦌) 0 c =
      objAt (adjunctionShape.curry _⦋1⦌) (homCell A) _)
    (hB : shapeVertexAt (adjunctionShape.curry _⦋1⦌) 1 c =
      objAt (adjunctionShape.curry _⦋1⦌) (homCell B) _) :
    ((adjunctionShape.homSpace x y).homSpace A B).Obj :=
  (exists_twoCell_eq (S := adjunctionShape) (x := x) (y := y) (A := A) (B := B)
    hasConstantPaths c h₀ h₁ hA hB).choose

theorem twoCell_twoArrow {x y : adjunctionShape.Obj} {A B : (adjunctionShape.homSpace x y).Obj}
    (c : (((adjunctionShape.curry _⦋1⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _)
    (hA : shapeVertexAt (adjunctionShape.curry _⦋1⦌) 0 c =
      objAt (adjunctionShape.curry _⦋1⦌) (homCell A) _)
    (hB : shapeVertexAt (adjunctionShape.curry _⦋1⦌) 1 c =
      objAt (adjunctionShape.curry _⦋1⦌) (homCell B) _) :
    twoCell (twoArrow c h₀ h₁ hA hB) = c :=
  (exists_twoCell_eq (S := adjunctionShape) (x := x) (y := y) (A := A) (B := B)
    hasConstantPaths c h₀ h₁ hA hB).choose_spec

/-- The unit. -/
def unit : ((adjunctionShape.homSpace one one).homSpace (adjunctionShape.idHom one) letter).Obj :=
  twoArrow (stepCell unitLeft 0 1 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_idHom]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_letter]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_unit : twoCell unit = stepCell unitLeft 0 1 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- The counit. -/
def counit :
    ((adjunctionShape.homSpace two two).homSpace counitWord (adjunctionShape.idHom two)).Obj :=
  twoArrow (stepCell counitLeft 1 2 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_counitWord]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_idHom]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_counit : twoCell counit = stepCell counitLeft 1 2 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- The unit, followed by the left adjoint. -/
def leftUnit : ((adjunctionShape.homSpace one two).homSpace left leftWord).Obj :=
  twoArrow (stepCell unitLeft 0 2 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_left]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_leftWord]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_leftUnit : twoCell leftUnit = stepCell unitLeft 0 2 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- The left adjoint, followed by the counit: the action of the monad. -/
def action : ((adjunctionShape.homSpace one two).homSpace leftWord left).Obj :=
  twoArrow (stepCell counitLeft 0 2 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_leftWord]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_left]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_action : twoCell action = stepCell counitLeft 0 2 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- The right adjoint, followed by the unit. -/
def rightUnit : ((adjunctionShape.homSpace two one).homSpace right rightWord).Obj :=
  twoArrow (stepCell unitRight 0 2 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_right]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_rightWord]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_rightUnit : twoCell rightUnit = stepCell unitRight 0 2 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- The counit, followed by the right adjoint. -/
def rightCounit : ((adjunctionShape.homSpace two one).homSpace rightWord right).Obj :=
  twoArrow (stepCell counitRight 0 2 (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_rightWord]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
    (by
      rw [homCell_right]
      exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))

theorem twoCell_rightCounit : twoCell rightCounit = stepCell counitRight 0 2 (by decide) :=
  twoCell_twoArrow _ _ _ _ _

/-- An arrow between two witnesses over a cell, with named sides. -/
theorem exists_witnessArrow {x y z : adjunctionShape.Obj}
    (c : (((adjunctionShape.curry _⦋2⦌).curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h₀ : shapeVertexAt adjunctionShape 0 c = objAt adjunctionShape x _)
    (h₁ : shapeVertexAt adjunctionShape 1 c = objAt adjunctionShape y _)
    (h₂ : shapeVertexAt adjunctionShape 2 c = objAt adjunctionShape z _)
    {t t' : (adjunctionShape.compSpace x y z).Obj}
    (ht : shapeVertexAt (adjunctionShape.curry _⦋2⦌) 0 c =
      objAt (adjunctionShape.curry _⦋2⦌) (witnessCell t) _)
    (ht' : shapeVertexAt (adjunctionShape.curry _⦋2⦌) 1 c =
      objAt (adjunctionShape.curry _⦋2⦌) (witnessCell t') _)
    {A A' : (adjunctionShape.homSpace x y).Obj} {B B' : (adjunctionShape.homSpace y z).Obj}
    {D D' : (adjunctionShape.homSpace x z).Obj}
    (ha : objMap (adjunctionShape.compFirst x y z) t = A)
    (ha' : objMap (adjunctionShape.compFirst x y z) t' = A')
    (hb : objMap (adjunctionShape.compSecond x y z) t = B)
    (hb' : objMap (adjunctionShape.compSecond x y z) t' = B')
    (hd : objMap (adjunctionShape.compComposite x y z) t = D)
    (hd' : objMap (adjunctionShape.compComposite x y z) t' = D')
    {a : ((adjunctionShape.homSpace x y).homSpace A A').Obj}
    {b : ((adjunctionShape.homSpace y z).homSpace B B').Obj}
    {d : ((adjunctionShape.homSpace x z).homSpace D D').Obj}
    (hA : (((curryMap (adjunctionShape.curry.δ (2 : Fin 3))).app (op ⦋1⦌)).app
      (op (zeroIndex 1))).app (op ⦋0⦌) c = twoCell a)
    (hB : (((curryMap (adjunctionShape.curry.δ (0 : Fin 3))).app (op ⦋1⦌)).app
      (op (zeroIndex 1))).app (op ⦋0⦌) c = twoCell b)
    (hD : (((curryMap (adjunctionShape.curry.δ (1 : Fin 3))).app (op ⦋1⦌)).app
      (op (zeroIndex 1))).app (op ⦋0⦌) c = twoCell d) :
    ∃ u : ((adjunctionShape.compSpace x y z).homSpace t t').Obj,
      objMap (homSpaceMapOfEq (adjunctionShape.compFirst x y z) ha ha') u = a ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compSecond x y z) hb hb') u = b ∧
      objMap (homSpaceMapOfEq (adjunctionShape.compComposite x y z) hd hd') u = d := by
  obtain ⟨u, hu⟩ := exists_witnessArrow_eq (S := adjunctionShape) (x := x) (y := y) (z := z)
    hasConstantPaths c h₀ h₁ h₂ ht ht'
  exact ⟨u, twoCell_injective hasConstantPaths ((twoCell_compFirst ha ha' u).trans
      ((congrArg _ hu).trans hA)),
    twoCell_injective hasConstantPaths ((twoCell_compSecond hb hb' u).trans
      ((congrArg _ hu).trans hB)),
    twoCell_injective hasConstantPaths ((twoCell_compComposite hd hd' u).trans
      ((congrArg _ hu).trans hD))⟩

/-- **The triangle identity at the left adjoint.** -/
theorem leftUnit_comp_action : hoCat.homMk leftUnit ≫ hoCat.homMk action = 𝟙 _ := by
  refine Eq.trans ?_ (hoCat.homMk_idHom left)
  refine homMk_comp_of_cell hasConstantPaths (triangleLeft :
    (((adjunctionShape.curry _⦋1⦌).curry _⦋2⦌).obj (op (zeroIndex 1))) _⦋0⦌) ?_ ?_ ?_ ?_ ?_ _ _ _
    ?_ ?_ ?_
  all_goals (try rw [twoCell_leftUnit])
  all_goals (try rw [twoCell_action])
  all_goals (try rw [twoCell_idHom])
  all_goals (try rw [homCell_left])
  all_goals (try rw [homCell_leftWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- **The triangle identity at the right adjoint.** -/
theorem rightUnit_comp_rightCounit : hoCat.homMk rightUnit ≫ hoCat.homMk rightCounit = 𝟙 _ := by
  refine Eq.trans ?_ (hoCat.homMk_idHom right)
  refine homMk_comp_of_cell hasConstantPaths (triangleRight :
    (((adjunctionShape.curry _⦋1⦌).curry _⦋2⦌).obj (op (zeroIndex 1))) _⦋0⦌) ?_ ?_ ?_ ?_ ?_ _ _ _
    ?_ ?_ ?_
  all_goals (try rw [twoCell_rightUnit])
  all_goals (try rw [twoCell_rightCounit])
  all_goals (try rw [twoCell_idHom])
  all_goals (try rw [homCell_right])
  all_goals (try rw [homCell_rightWord])
  all_goals exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

end HigherFusion.AdjunctionCells
