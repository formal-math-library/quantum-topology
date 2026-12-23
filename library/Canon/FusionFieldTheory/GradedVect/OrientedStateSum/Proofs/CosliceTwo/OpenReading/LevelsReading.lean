/-
The levels read in the resolved totals over the grids.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsCartesian
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EdgeTotals

/-!
# The levels in the resolved totals

The simplices of one length of the levels lie in the totals of the décalages resolved over the
rows, naturally in the length, and the ends of an edge are the start of its horizontal edge and
the end of its vertical edge.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.basePinned_map_iso`: the pinned totals move with the length.
* `FusionFieldTheory.CosliceTwo.levelsReading`, `objectReading`: **the readings.**
* `FusionFieldTheory.CosliceTwo.levelsReading_start`, `_finish`, `_ends`: the ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The base pinned levels move with the length as the pinned totals. -/
theorem basePinned_map_iso {n n' : SimplexCategory} (f : n ⟶ n') :
    ((basePinned Z).obj (m : SegalGamma)).map f.op ≫ (basePinnedIso Z m n).hom =
      (basePinnedIso Z m n').hom ≫ pinnedMap Z (totalEvalMap m f) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let v := (Prod.sectL (SegalGamma × SimplexCategoryᵒᵖ) q).map
    ((Prod.sectR (C := SegalGamma) m SimplexCategoryᵒᵖ).map f.op)
  have e : (((basePinned Z).obj (m : SegalGamma)).map f.op).app q =
      (hoPullbackFunctor ((byLength ⋙ asCells).map (gridProj Z))
        ((byLength ⋙ asCells).map (strictBase Z))).map v := by
    simp [basePinned, Prod.sectL, Prod.sectR, v]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine e.trans ?_
  exact hoPullback.map_congr (((byLength ⋙ asCells).map (gridProj Z)).naturality v).symm
    (((byLength ⋙ asCells).map (strictBase Z)).naturality v).symm
    (asCells_byLength_map_length m (gridUnder Z) f q)
    (asCells_byLength_map_length m (colLevels.op ⋙ gridBase Z) f q)
    (asCells_byLength_map_length m (gridBase Z) f q)

variable {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}

variable (E) in
/-- A pin to the strict grids is a resolution. -/
def pinnedToResolved : pinnedValue Z E ⟶ resolvedValue Z E :=
  hoPullbackFunctor.map (𝟙 _) (strictValue Z E) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl

/-- It is natural in the invariant. -/
theorem pinnedToResolved_naturality (τ : E ⟶ E') :
    pinnedMap Z τ ≫ pinnedToResolved Z E' = pinnedToResolved Z E ≫ resolvedValueMap Z τ := by
  rw [pinnedToResolved, pinnedToResolved, resolvedValueMap, resolvedMap,
    hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  refine hoPullbackFunctor.map_congr _ _ ?_ (strictValue_naturality Z τ).symm ?_ <;>
    rw [Category.id_comp, Category.comp_id]

/-- The levels in the base pinned levels. -/
def levelsBasePinned (n : SimplexCategory) :
    levelsAt Z m n ⟶ ((basePinned Z).obj (m : SegalGamma)).obj (op n) :=
  ((restrictObjectsι 2).app ((basePinned Z).obj (m : SegalGamma))).app (op n)

/-- They move with the length. -/
theorem levelsBasePinned_map {n n' : SimplexCategory} (f : n ⟶ n') :
    ((levels Z).map f.op).app (m : SegalGamma) ≫ levelsBasePinned Z m n =
      levelsBasePinned Z m n' ≫ ((basePinned Z).obj (m : SegalGamma)).map f.op :=
  ((restrictObjectsι 2).app ((basePinned Z).obj (m : SegalGamma))).naturality f.op

/-- **The levels of one length in the resolved totals.** -/
def levelsReading (n : SimplexCategory) : levelsAt Z m n ⟶ resolvedValue Z (totalEval m n) :=
  levelsBasePinned Z m n ≫ (basePinnedIso Z m n).hom ≫ pinnedToResolved Z (totalEval m n)

/-- They move with the length. -/
theorem levelsReading_map {n n' : SimplexCategory} (f : n ⟶ n') :
    ((levels Z).map f.op).app (m : SegalGamma) ≫ levelsReading Z m n =
      levelsReading Z m n' ≫ resolvedValueMap Z (totalEvalMap m f) := by
  simp only [levelsReading, Category.assoc]
  rw [← Category.assoc (((levels Z).map f.op).app _), levelsBasePinned_map, Category.assoc,
    ← Category.assoc (((basePinned Z).obj (m : SegalGamma)).map f.op), basePinned_map_iso,
    Category.assoc, pinnedToResolved_naturality]

/-- A point of the totals is one of the levels. -/
abbrev pointEval : totalEval m ⦋0⦌ ⟶ levelEval m ⦋0⦌ ⦋0⦌ :=
  restrictNat m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)

/-- An edge starts where its horizontal edge does. -/
theorem horEval_start :
    horEval m ≫ horEndEval m 0 =
      totalEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ pointEval m :=
  NatTrans.ext (funext fun C ↦
    (Codiagonal.restrict_levMap (C := C) (r := m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (Codiagonal.isBelow_const_zero _ _) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).trans
    (Eq.trans (Codiagonal.restrict_congr (Category.comp_id _ |>.trans (Category.id_comp _).symm)
      rfl _) (Codiagonal.map_restrict (C := C) (r := m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)
        (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).symm))

/-- An edge ends where its vertical edge does. -/
theorem verEval_finish :
    verEval m ≫ verEndEval m 1 =
      totalEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ pointEval m :=
  NatTrans.ext (funext fun C ↦
    (Codiagonal.restrict_levMap (C := C) (r := m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
      (Codiagonal.isBelow_const_last _ _) (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
    (Eq.trans (Codiagonal.restrict_congr rfl
      (Category.comp_id _ |>.trans (Category.id_comp _).symm) _)
        (Codiagonal.map_restrict (C := C) (r := m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)
          (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).symm))

/-- **The objects of the levels in the resolved points.** -/
def objectReading : levelsAt Z m ⦋0⦌ ⟶ resolvedValue Z (levelEval m ⦋0⦌ ⦋0⦌) :=
  levelsReading Z m ⦋0⦌ ≫ resolvedValueMap Z (pointEval m)

/-- An end of an edge of the levels. -/
abbrev levelsEnd (e : Fin 2) : levelsAt Z m ⦋1⦌ ⟶ levelsAt Z m ⦋0⦌ :=
  ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app (m : SegalGamma)

/-- The start of an edge. -/
theorem levelsReading_start :
    levelsEnd Z m 0 ≫ objectReading Z m =
      levelsReading Z m ⦋1⦌ ≫ resolvedValueMap Z (horEval m ≫ horEndEval m 0) := by
  rw [objectReading, ← Category.assoc, levelsReading_map, Category.assoc, resolvedValueMap_comp,
    horEval_start]

/-- The end of an edge. -/
theorem levelsReading_finish :
    levelsEnd Z m 1 ≫ objectReading Z m =
      levelsReading Z m ⦋1⦌ ≫ resolvedValueMap Z (verEval m ≫ verEndEval m 1) := by
  rw [objectReading, ← Category.assoc, levelsReading_map, Category.assoc, resolvedValueMap_comp,
    verEval_finish]

variable {Z} {m}

/-- The rows of an object read as a vertex. -/
abbrev objectTail (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌) :
    levelsAt Z m ⦋0⦌ ⟶ stepCells Z m ⦋0⦌ :=
  objectReading Z m ≫ resolvedImage _ ≫ ρ

/-- The rows of the start of an edge. -/
theorem levelsReading_startRows (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌) :
    levelsReading Z m ⦋1⦌ ≫ resolvedImage _ ≫ totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ =
      levelsEnd Z m 0 ≫ objectTail ρ := by
  rw [objectTail, ← Category.assoc (levelsEnd Z m 0), levelsReading_start, Category.assoc,
    resolvedValueMap_image_comp]
  rfl

/-- The rows of the end of an edge. -/
theorem levelsReading_finishRows (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌) :
    levelsReading Z m ⦋1⦌ ≫ resolvedImage _ ≫ totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ =
      levelsEnd Z m 1 ≫ objectTail ρ := by
  rw [objectTail, ← Category.assoc (levelsEnd Z m 1), levelsReading_finish, Category.assoc,
    resolvedValueMap_image_comp]
  rfl

/-- **The rows of the two ends of an edge.** -/
theorem levelsReading_ends (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌) :
    levelsReading Z m ⦋1⦌ ≫ resolvedImage _ ≫ totalEnds ρ =
      lift (levelsEnd Z m 0 ≫ objectTail ρ) (levelsEnd Z m 1 ≫ objectTail ρ) := by
  rw [totalEnds, CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
    levelsReading_startRows, levelsReading_finishRows]

end FusionFieldTheory.CosliceTwo
