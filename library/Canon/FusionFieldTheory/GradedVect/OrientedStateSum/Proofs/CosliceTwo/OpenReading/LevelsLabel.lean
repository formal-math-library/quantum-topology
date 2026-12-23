/-
The readings of the levels are natural in the label.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictBases
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins

/-!
# The levels along the labels

The totals and the rectangles of the replacements move with the label, and with them the readings
of the levels and of their strict bases.  So values of the rows and points of an object which are
natural from the label zero give the naturality of the readings used at the units.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.totalEvalLabel`, `levelEvalLabel`: the changes of label.
* `FusionFieldTheory.CosliceTwo.levelsReading_label`, `baseStrict_label`: **the readings.**
* `FusionFieldTheory.CosliceTwo.familyLabel_baseTail`, `familyLabel_objectReading`: the objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open CobordismLow.Local (Index)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels lineIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))

/-- A change of label on the totals. -/
abbrev totalEvalLabel (n : SimplexCategory) : totalEval m n ⟶ totalEval m' n :=
  Functor.whiskerLeft diagramFunctor
    ((evaluation _ _).map (X := lineIndex m n) (Y := lineIndex m' n) (f, 𝟙 _))

/-- A change of label on the rectangles of the replacements. -/
abbrev levelEvalLabel (a b : SimplexCategory) : levelEval m a b ⟶ levelEval m' a b :=
  Functor.whiskerLeft modelFunctor ((evaluation _ _).map (X := Index.mk m (pairIndex a b))
    (Y := Index.mk m' (pairIndex a b)) (f, 𝟙 _))

/-- Restrictions commute with a change of label. -/
theorem totalEvalLabel_restrictNat {n a b : SimplexCategory} (g : a ⟶ n) (h : b ⟶ n)
    (hgh : Codiagonal.IsBelow g h) :
    totalEvalLabel f n ≫ restrictNat m' g h hgh = restrictNat m g h hgh ≫ levelEvalLabel f a b :=
  NatTrans.ext (funext fun C ↦ restrict_label C f g h hgh)

variable (Z : Canon.GammaSpace.{0} 3)

/-- A change of label on the pinned totals. -/
theorem basePinned_label_iso (n : SimplexCategory) :
    ((basePinned Z).map f).app (op n) ≫ (basePinnedIso Z m' n).hom =
      (basePinnedIso Z m n).hom ≫ pinnedMap Z (totalEvalLabel f n) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let v := (Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ) q).map
    ((Prod.sectL SegalGamma (op n)).map f)
  have e : (((basePinned Z).map f).app (op n)).app q =
      (hoPullbackFunctor ((byLength ⋙ asCells).map (gridProj Z))
        ((byLength ⋙ asCells).map (strictBase Z))).map v := by
    simp [basePinned, Prod.sectL, v]
  have k : ∀ G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1),
      ((byLength ⋙ asCells).obj G).map v =
        ((G.obj q).map f).app (op (Codiagonal.lineFunctor.obj n)) := fun G ↦ by
    simp [byLength, asCells, Prod.sectL, v]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine e.trans ?_
  exact hoPullback.map_congr (((byLength ⋙ asCells).map (gridProj Z)).naturality v).symm
    (((byLength ⋙ asCells).map (strictBase Z)).naturality v).symm
    (k (gridUnder Z)) (k (colLevels.op ⋙ gridBase Z)) (k (gridBase Z))

/-- **The readings of the levels are natural in the label.** -/
theorem levelsReading_label (n : SimplexCategory) :
    ((levels Z).obj (op n)).map f ≫ levelsReading Z m' n =
      levelsReading Z m n ≫ resolvedValueMap Z (totalEvalLabel f n) := by
  have h : ((levels Z).obj (op n)).map f ≫ levelsBasePinned Z m' n =
      levelsBasePinned Z m n ≫ ((basePinned Z).map f).app (op n) :=
    NatTrans.congr_app ((restrictObjectsι 2).naturality ((basePinned Z).map f)) (op n)
  simp only [levelsReading, Category.assoc]
  rw [← Category.assoc (((levels Z).obj (op n)).map f), h, Category.assoc,
    ← Category.assoc (((basePinned Z).map f).app (op n)), basePinned_label_iso,
    Category.assoc, pinnedToResolved_naturality]

/-- The totals over the strict grids of a family of targets, over all grids, are natural in the
label. -/
theorem strictTotal_label
    (P : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))
    (n : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((byLength.obj (colLevels.op ⋙ P ⋙ Codiagonal.baseFunctor)).flip.obj (op n)).map f).app q ≫
        (Functor.whiskerRight (NatTrans.op Codiagonal.colCollapse)
          (P ⋙ rowsConstant ⋙ totalEval m' n)).app q =
      (Functor.whiskerRight (NatTrans.op Codiagonal.colCollapse)
          (P ⋙ rowsConstant ⋙ totalEval m n)).app q ≫
        (totalEvalLabel f n).app (rowsConstant.obj (P.obj q)) :=
  ((totalEvalLabel f n).naturality ((P ⋙ rowsConstant).map
    ((NatTrans.op Codiagonal.colCollapse).app q))).symm

/-- **The strict bases are natural in the label.** -/
theorem baseStrict_label (n : SimplexCategory) :
    ((baseLevels Z).obj (op n)).map f ≫ baseStrict Z m' n =
      baseStrict Z m n ≫ gridValueMap Z rowsConstant (totalEvalLabel f n) :=
  NatTrans.ext (funext fun q ↦ strictTotal_label f (gridPower Z) n q)

/-- The readings of the objects are natural in the label. -/
theorem familyLabel_objectReading :
    ((levels Z).obj (op ⦋0⦌)).map f ≫ objectReading Z m' =
      objectReading Z m ≫ resolvedValueMap Z (levelEvalLabel f ⦋0⦌ ⦋0⦌) := by
  rw [objectReading, objectReading, ← Category.assoc, levelsReading_label, Category.assoc,
    Category.assoc, resolvedValueMap_comp, resolvedValueMap_comp, totalEvalLabel_restrictNat]

variable {Z} {ρ₀ : rowsValue Z 0 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 0 ⦋0⦌}
  {ρ : rowsValue Z 1 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 1 ⦋0⦌}
  (hρl : gridValueMap Z rowsConstant (levelEvalLabel (SegalGamma.unitHom (1 : ℕ)) ⦋0⦌ ⦋0⦌) ≫ ρ =
    ρ₀ ≫ stepsUnit Z 1 ⦋0⦌)

include hρl in
/-- **The rows of the objects of the strict bases are natural from the label zero.** -/
theorem familyLabel_baseTail :
    familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail ρ = baseTail ρ₀ ≫ stepsUnit Z 1 ⦋0⦌ := by
  have h : gridValueMap Z rowsConstant (totalEvalLabel (SegalGamma.unitHom (1 : ℕ)) ⦋0⦌) ≫
      gridValueMap Z rowsConstant (pointEval 1) =
    gridValueMap Z rowsConstant (pointEval 0) ≫
      gridValueMap Z rowsConstant (levelEvalLabel (SegalGamma.unitHom (1 : ℕ)) ⦋0⦌ ⦋0⦌) :=
    congrArg (gridValueMap Z rowsConstant)
      (totalEvalLabel_restrictNat (SegalGamma.unitHom (1 : ℕ)) _ _ _)
  rw [baseTail, baseTail, reassoc_of% baseStrict_label (Z := Z) (SegalGamma.unitHom (1 : ℕ)) ⦋0⦌,
    reassoc_of% h, hρl, Category.assoc, Category.assoc]

/-- **The points of the objects are natural from the label zero.** -/
theorem familyLabel_objectPoint
    {φ₀ : resolvedValue Z (levelEval 0 ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z 0}
    {φ : resolvedValue Z (levelEval 1 ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z 1}
    (hφl : resolvedValueMap Z (levelEvalLabel (SegalGamma.unitHom (1 : ℕ)) ⦋0⦌ ⦋0⦌) ≫ φ =
      φ₀ ≫ unitResolvedLabel Z 1) :
    familyLabel (levels Z) ⦋0⦌ ≫ objectReading Z 1 ≫ φ =
      (objectReading Z 0 ≫ φ₀) ≫ unitResolvedLabel Z 1 := by
  rw [← Category.assoc, familyLabel_objectReading (Z := Z) (SegalGamma.unitHom (1 : ℕ)),
    Category.assoc, hφl, Category.assoc]

end FusionFieldTheory.CosliceTwo
