/-
Lines of the first two directions as closed rows of the base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeSquareBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilyRestrict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideComparison

/-!
# Lines of the first two directions as rows

A closed line of the first two directions of a target, moved to the base by its unit and
restricted to a rectangle, is the closed row at the height of the rectangle, carried to the base
by the units of the rows.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.rowLines`: the rows of a family of lines.
* `FusionFieldTheory.CosliceTwo.relHomMap_doubleUnit_edgesRestrict`,
  `FusionFieldTheory.CosliceTwo.lineMaps_doubleUnit`: **moved lines are rows.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow restrict lineFunctor lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- The rows of the first two directions at a rectangle, from cells over a line. -/
def rowPart (m : ℕ) (n : SimplexCategory) {K : Fin 1 → SimplexCategory} {b : SimplexCategory}
    (g : b ⟶ K 0) (a : SimplexCategory) :
    (((firstTwo.obj Z).obj (m : SegalGamma)).curry.obj (op n)).obj (op K) ⟶
      (baseRows Z m n).obj (op (pairIndex a b)) :=
  ((firstTwo.obj Z).obj (m : SegalGamma)).map (X := op (familyLevel n K))
    (Quiver.Hom.op (show (rowEntries.obj (lastEntry.op.obj (op (pairIndex a b)),
        ((m : SegalGamma), op (lineFunctor.obj n)))).2.unop ⟶ familyLevel n K from
      fun i ↦ match i with
        | 0 => 𝟙 n
        | 1 => g))

/-- A map into the levels of extensions by rows, restricted to a rectangle. -/
theorem levels_restrict {S : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)}
    (η : S ⟶ familyObj (T ⋙ rowsFunctor)) (m : ℕ) (n : SimplexCategory)
    {K : Fin 1 → SimplexCategory} {a b : SimplexCategory} (f : a ⟶ K 0) (g : b ⟶ K 0)
    (h : IsBelow f g) {A : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (σ : A ⟶ (T.obj (op n)).obj (m : SegalGamma))
    (U : (S.obj (m : SegalGamma)).obj (op (familyLevel n K)) ⟶
      A.obj (op (lineFunctor.obj (K 0))))
    (hη : (η.app (m : SegalGamma)).app (op (familyLevel n K)) =
      U ≫ σ.app (op (lineFunctor.obj (K 0))) ≫
        ((Codiagonal.rowsUnit (T.obj (op n))).app (m : SegalGamma)).app
          (op (lineFunctor.obj (K 0)))) :
    ((curryMap (η.app (m : SegalGamma))).app (op n)).app (op K) ≫
        restrict ((T ⋙ rowsFunctor).obj (op n)) m f g h =
      (U ≫ A.map (lastEntry.map (Codiagonal.planeHom f g)).op) ≫
        σ.app (lastEntry.op.obj (op (pairIndex a b))) ≫
          (Codiagonal.toLevels (Codiagonal.constantRows (T.obj (op n))) m).app
            (op (pairIndex a b)) := by
  refine (congrArg (· ≫ restrict ((T ⋙ rowsFunctor).obj (op n)) m f g h) hη).trans ?_
  refine (congrArg (fun t ↦ (U ≫ σ.app (op (lineFunctor.obj (K 0))) ≫ t) ≫ _)
    (rowsUnit_app_line (T.obj (op n)) (m : SegalGamma) (K 0))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (U ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (σ.app _ ≫ ·)
      (Codiagonal.ofSquares_restrict (Codiagonal.constantRows (T.obj (op n))) m f g h)))).trans ?_)
  refine (congrArg (U ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (σ.naturality (lastEntry.map (Codiagonal.planeHom f g)).op).symm))).trans ?_
  exact (congrArg (U ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

/-- **Cells in the base, restricted to a rectangle, are their rows at the units.** -/
theorem doubleUnit_restrict (m : ℕ) (n : SimplexCategory) {K : Fin 1 → SimplexCategory}
    {a b : SimplexCategory} (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    ((curryMap ((doubleUnit (firstTwo.obj Z)).app (m : SegalGamma))).app (op n)).app (op K) ≫
        restrict ((baseFamily (firstTwo.obj Z)).obj (op n)) m f g h =
      rowPart Z m n g a ≫ (baseRowsUnit Z m n).app (op (pairIndex a b)) ≫
        (((modelFamilyUnit (baseFamily (firstTwo.obj Z))).app (op n)).app (m : SegalGamma)).app
          (op (pairIndex a b)) := by
  let C := firstTwo.obj Z
  refine (levels_restrict (doubleUnit C) m n f g h
    (((columnsStage C).app (op n)).app (m : SegalGamma))
    (((columnsIso C).hom.app (m : SegalGamma)).app (op (familyLevel n K)))
    (doubleUnit_app C m (op (familyLevel n K)))).trans ?_
  refine congrArg₂ (· ≫ ·) ?_ rfl
  refine (congrArg (· ≫ _) (columnsIso_app C (m : SegalGamma) (op (familyLevel n K)))).trans ?_
  let G := Functor.uncurry.obj C
  change _ ≫ (G.map _ ≫ G.map _ ≫ G.map _) = _
  rw [← G.map_comp, ← G.map_comp]
  refine (congrArg (_ ≫ ·) (congrArg (fun t ↦ t ≫ (C.obj (m : SegalGamma)).map _)
    ((congrArg (fun t ↦ (C.map t).app _) ?_).trans
      (congrArg (fun (t : C.obj (m : SegalGamma) ⟶ C.obj (m : SegalGamma)) ↦ t.app _)
        (C.map_id (m : SegalGamma)))))).trans ?_
  · exact (Category.id_comp _).trans (Category.comp_id _)
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    (((C.obj (m : SegalGamma)).map_comp _ _).symm.trans (congrArg (C.obj _).map ?_))
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- A map of indices, after a map of cells. -/
theorem map_uncurry {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r r' : SegalGamma}
    {k k' k'' : (Fin 2 → SimplexCategory)ᵒᵖ} (x : k ⟶ k') (y : (r, k') ⟶ (r', k'')) :
    (C.obj r).map x ≫ (Functor.uncurry.obj C).map y = (C.map y.1).app k ≫
      (C.obj r').map (x ≫ y.2) := by
  change _ ≫ ((C.map y.1).app _ ≫ (C.obj r').map y.2) = _
  rw [← Category.assoc, (C.map y.1).naturality, Category.assoc, (C.obj r').map_comp]

/-- A map of indices fixing the label, after a map of cells. -/
theorem map_uncurry_of_fst {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : SegalGamma}
    {k k' k'' : (Fin 2 → SimplexCategory)ᵒᵖ} (x : k ⟶ k') (y : (r, k') ⟶ (r, k''))
    (hy : y.1 = 𝟙 r) :
    (C.obj r).map x ≫ (Functor.uncurry.obj C).map y = (C.obj r).map (x ≫ y.2) := by
  rw [map_uncurry, hy, C.map_id, NatTrans.id_app, Category.id_comp]

/-- The rows at a rectangle compare the closed lines with the closed rows. -/
theorem isLineComparison_rowPart {K : Fin 1 → SimplexCategory} {b : SimplexCategory}
    (g : b ⟶ K 0) (a : SimplexCategory) :
    IsLineComparison (K := op K) ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))
      (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
      (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (baseRowsLabel Z ⦋0⦌)
      (q := op (pairIndex a b)) (rowPart Z 1 ⦋1⦌ g a) (rowPart Z 1 ⦋0⦌ g a)
      (rowPart Z 0 ⦋0⦌ g a) := by
  let C := firstTwo.obj Z
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans ?_ (map_uncurry_of_fst (C := C) _ _ ?_).symm
    rotate_left
    · exact rfl
    refine ((C.obj ((1 : ℕ) : SegalGamma)).map_comp _ _).symm.trans
      (congrArg (C.obj ((1 : ℕ) : SegalGamma)).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · refine Eq.trans ?_ (map_uncurry_of_fst (C := C) _ _ ?_).symm
    rotate_left
    · exact rfl
    refine ((C.obj ((1 : ℕ) : SegalGamma)).map_comp _ _).symm.trans
      (congrArg (C.obj ((1 : ℕ) : SegalGamma)).map (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · refine Eq.trans ?_ (map_uncurry (C := C) _ _).symm
    refine congrArg (_ ≫ ·) (congrArg (C.obj ((1 : ℕ) : SegalGamma)).map
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- A closed line of the first two directions at a rectangle, as a closed row. -/
def rowRestrict {K : Fin 1 → SimplexCategory} {b : SimplexCategory} (g : b ⟶ K 0)
    (a : SimplexCategory) :
    (relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).obj (op K) ⟶
      (baseClosedRows Z).obj (op (pairIndex a b)) :=
  linesToPoints (isLineComparison_rowPart Z g a)

/-- A smaller rectangle of a row. -/
theorem rowPart_step (m : ℕ) (n : SimplexCategory) {K : Fin 1 → SimplexCategory}
    {a b a' b' : SimplexCategory} (g : b ⟶ K 0) (s : a' ⟶ a) (t : b' ⟶ b) :
    rowPart Z m n g a ≫ (baseRows Z m n).map (pairHom s t).op = rowPart Z m n (t ≫ g) a' := by
  let C := firstTwo.obj Z
  refine (map_uncurry_of_fst (C := C) _ _ ?_).trans (congrArg (C.obj (m : SegalGamma)).map
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  · exact rfl
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- A smaller rectangle of a closed row. -/
theorem rowRestrict_step {K : Fin 1 → SimplexCategory} {a b a' b' : SimplexCategory}
    (g : b ⟶ K 0) (s : a' ⟶ a) (t : b' ⟶ b) :
    rowRestrict Z g a ≫ (baseClosedRows Z).map (pairHom s t).op = rowRestrict Z (t ≫ g) a' :=
  linesToPoints_step (isLineComparison_rowPart Z g a) (pairHom s t).op
    (isLineComparison_rowPart Z (t ≫ g) a') (rowPart_step Z 1 ⦋1⦌ g s t)
    (rowPart_step Z 1 ⦋0⦌ g s t) (rowPart_step Z 0 ⦋0⦌ g s t)

/-- **A moved line, restricted to a rectangle, is its row at the units.** -/
theorem relHomMap_doubleUnit_edgesRestrict {K : Fin 1 → SimplexCategory} {a b : SimplexCategory}
    (f : a ⟶ K 0) (g : b ⟶ K 0) (h : IsBelow f g) :
    (relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app (op K) ≫
        edgesRestrict (baseFamily (firstTwo.obj Z)) f g h =
      rowRestrict Z g a ≫ (baseClosedUnit Z ≫
        familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z)))).app
          (op (pairIndex a b)) := by
  dsimp only [relHomMap, edgesRestrict, rowRestrict, linesToPoints, baseClosedUnit,
    familyEdgesMap, closedPointsMap, NatTrans.comp_app, hoPullbackFunctor.map]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.symm ?_)
  refine ((congrArg₂ (· ≫ ·) rfl (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _)).trans
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _)).trans ?_
  symm
  exact hoPullback.map_congr _ _ (doubleUnit_restrict Z 1 ⦋1⦌ f g h)
    ((tensorHom_comp_tensorHom _ _ _ _).trans (((congrArg₂ (· ⊗ₘ ·)
      (doubleUnit_restrict Z 0 ⦋0⦌ f g h) (doubleUnit_restrict Z 0 ⦋0⦌ f g h))).trans
      ((tensorHom_comp_tensorHom _ _ _ _).symm.trans
        (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _).symm))))
    ((tensorHom_comp_tensorHom _ _ _ _).trans (((congrArg₂ (· ⊗ₘ ·)
      (doubleUnit_restrict Z 1 ⦋0⦌ f g h) (doubleUnit_restrict Z 1 ⦋0⦌ f g h))).trans
      ((tensorHom_comp_tensorHom _ _ _ _).symm.trans
        (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _).symm))))

variable {W : SSet.{0}}
  (j : W ⟶ (relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).obj (op (lineLevel ⦋1⦌)))

/-- The rows of a family of closed lines. -/
def rowLines : RectangleMaps (baseClosedRows Z) W ⦋1⦌ where
  map {a _} _ g _ := j ≫ rowRestrict Z (K := lineLevel ⦋1⦌) g a
  map_map _ g _ s t := (Category.assoc _ _ _).trans (congrArg (j ≫ ·)
    (rowRestrict_step Z (K := lineLevel ⦋1⦌) g s t))

/-- **Lines moved to the base restrict to their rows at the units.** -/
theorem lineMaps_doubleUnit {a b : SimplexCategory} (f : a ⟶ ⦋1⦌) (g : b ⟶ ⦋1⦌)
    (h : IsBelow f g) :
    (lineMaps (j ≫ (relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋1⦌)))).map f g h =
      ((rowLines Z j).postcomp (baseClosedUnit Z ≫
        familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))))).map f g h :=
  (Category.assoc _ _ _).trans ((congrArg (j ≫ ·)
    (relHomMap_doubleUnit_edgesRestrict Z (K := lineLevel ⦋1⦌) f g h)).trans
      (Category.assoc _ _ _).symm)

end FusionFieldTheory.CosliceTwo
