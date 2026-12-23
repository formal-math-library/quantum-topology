/-
Values of natural surfaces in a hub as the rows of lines.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RectangleValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalJoins

/-!
# Values of surfaces as rows

A closed line of the first two directions, moved to the base by its unit and read in the hub, is
up to homotopy the row of that line.  So natural surfaces whose lines in the base are in the class
of given lines moved by the unit have, in every hub under that of the target, values in the class
of the rows of these lines.

## Main results

* `FusionFieldTheory.CosliceTwo.sameClass_baseUnitLines`: **moved lines are rows.**
* `FusionFieldTheory.CosliceTwo.sameClass_surfaceValues_hubRows`: **values of surfaces are rows.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow lineFunctor lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- The value of a cell of a row is the cell of that part of the line. -/
theorem rowPart_value (m : ℕ) (e : SimplexCategory) {n a b : SimplexCategory} (g : b ⟶ n) :
    rowPart Z m e (K := lineLevel n) g a ≫ (baseRowsValue Z m e).app (op (pairIndex a b)) ≫
        (hubIso Z m e).hom.app (op (pairIndex a b)) =
      rowCell ((HigherCat.Bridge.ofGammaSpace Z).obj (m : SegalGamma)) e (pairIndex a b) g := by
  refine (congrArg (_ ≫ ·) (Z.map_comp _ _).symm).trans ?_
  change Z.map _ ≫ Z.map _ = Z.map _
  refine (Z.map_comp _ _).symm.trans (congrArg Z.map (Prod.ext ?_
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- **The rows of a line in the hub are the cells of its parts.** -/
theorem rowRestrict_baseClosedHub {n a b : SimplexCategory} (g : b ⟶ n) :
    rowRestrict Z (K := lineLevel n) g a ≫ (baseClosedHub Z).app (op (pairIndex a b)) =
      hubRow ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ)))
        (pairIndex a b) g := by
  apply hoPullback_map_comp_three (rowPart_value Z 1 ⦋1⦌ g)
  · exact (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _)).trans
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·)
        (rowPart_value Z 0 ⦋0⦌ g) (rowPart_value Z 0 ⦋0⦌ g)))
  · exact (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _)).trans
      ((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·)
        (rowPart_value Z 1 ⦋0⦌ g) (rowPart_value Z 1 ⦋0⦌ g)))
  · exact (congrArg (· ≫ _) (ends_app _ _)).trans (lift_comp_tensorHom
      (isLineComparison_rowPart Z (K := lineLevel n) g a).start
      (isLineComparison_rowPart Z (K := lineLevel n) g a).finish)
  · exact tensorHom_comp_congr (isLineComparison_rowPart Z (K := lineLevel n) g a).unit
  · exact NatTrans.congr_app ((CartesianMonoidalCategory.lift_map _ _ _ _).trans
      baseRowsValue_ends.symm) _
  · have e : (baseRowsLabel Z ⦋0⦌ ⊗ₘ baseRowsLabel Z ⦋0⦌) ≫
        (baseRowsValue Z 1 ⦋0⦌ ⊗ₘ baseRowsValue Z 1 ⦋0⦌) =
        (baseRowsValue Z 0 ⦋0⦌ ⊗ₘ baseRowsValue Z 0 ⦋0⦌) ≫
        (stepsUnit Z 1 ⦋0⦌ ⊗ₘ stepsUnit Z 1 ⦋0⦌) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, baseRowsValue_label]
    exact NatTrans.congr_app e _
  exacts [NatTrans.congr_app (stepEnds_hubIso Z 1) _,
    NatTrans.congr_app (stepsUnit_hubIso_tensor Z 1) _]

/-- Shorter lines have shorter rows. -/
theorem map_rowPart (m : ℕ) (e : SimplexCategory) {n n' a b : SimplexCategory} (d : n' ⟶ n)
    (g : b ⟶ n') :
    ((((firstTwo.obj Z).obj (m : SegalGamma)).curry.obj (op e))).map (lineHom d).op ≫
        rowPart Z m e (K := lineLevel n') g a =
      rowPart Z m e (K := lineLevel n) (g ≫ d) a := by
  refine ((((firstTwo.obj Z).obj (m : SegalGamma)).map_comp _ _).symm).trans
    (congrArg ((firstTwo.obj Z).obj (m : SegalGamma)).map
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The rows of lines at the rectangles, in all lengths. -/
def lineRows (n : SimplexCategory) :
    RectangleMaps (baseClosedRows Z) ((lineDiagram (gammaUnit (firstTwo.obj Z))).obj (op n)) n where
  map {a _} _ g _ := rowRestrict Z (K := lineLevel n) g a
  map_map _ g _ s t := rowRestrict_step Z (K := lineLevel n) g s t

/-- The rows of lines are natural in the length. -/
theorem map_lineRows {n' n a b : SimplexCategory} (d : n' ⟶ n) (f : a ⟶ n') (g : b ⟶ n')
    (h : IsBelow f g) :
    (lineDiagram (gammaUnit (firstTwo.obj Z))).map d.op ≫ (lineRows Z n').map f g h =
      (lineRows Z n).map (f ≫ d) (g ≫ d) (h.postcomp d) :=
  map_linesToPoints (isLineComparison_rowPart Z (K := lineLevel n') g a) (lineHom d).op
    (isLineComparison_rowPart Z (K := lineLevel n) (g ≫ d) a) (map_rowPart Z 1 ⦋1⦌ d g)
    (map_rowPart Z 1 ⦋0⦌ d g) (map_rowPart Z 0 ⦋0⦌ d g)

/-- The rows of lines at rectangles in the hub are the cells of lines. -/
theorem lineRows_baseClosedHub :
    restrictPairs (lineRows Z) (map_lineRows Z) ≫ baseClosedHub Z =
      hubRowsPairs ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ))) := by
  refine NatTrans.ext (funext fun K ↦ (Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((baseClosedHub Z).naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (rowRestrict_baseClosedHub Z (a := K.unop 0) (b := K.unop 1)
    (lowerSide (K.unop 0) (K.unop 1)))).trans ?_
  exact (hubRow_map _ _).trans (congrArg (hubRow _ K.unop) (Category.id_comp _))

/-- Maps of lines with given values at the rectangles, read through a reading. -/
theorem lineValues_comp {T : SimplexCategoryᵒᵖ ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {A : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (res : ∀ n, RectangleMaps F (A.obj (op n)) n)
    (hres : ∀ {n' n a b : SimplexCategory} (d : n' ⟶ n) (f : a ⟶ n') (g : b ⟶ n')
      (h : IsBelow f g),
      A.map d.op ≫ (res n').map f g h = (res n).map (f ≫ d) (g ≫ d) (h.postcomp d))
    (E : F ⟶ familyEdges (modelFamily T)) (Λ : A ⟶ lineDiagram (familyObjUnit T))
    (hΛ : ∀ (n : SimplexCategory) {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
      (h : IsBelow f g),
      linesApp Λ n ≫ edgesRestrict T (K := lineLevel n) f g h =
        (res n).map f g h ≫ E.app (op (pairIndex a b)))
    (r : familyEdges (modelFamily T) ⟶ Y) :
    Λ ≫ lineValues r = toValues (restrictPairs res hres ≫ E ≫ r) := by
  refine (comp_toValues _ _).trans (congrArg toValues ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ r) ?_) (Category.assoc _ _ _))
  refine (restrictPairs_comp res hres _ map_lineMaps E Λ fun n {a b} f g h ↦ ?_).symm
  refine (hΛ n f g h).symm.trans ?_
  exact (congrArg (linesApp Λ n ≫ ·) (Category.id_comp _)).symm

/-- Maps of lines in one length. -/
theorem linesApp_lineDiagramMap {U X U' X' : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X}
    {u' : U' ⟶ X'}
    (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (n : SimplexCategory) :
    linesApp (lineDiagramMap a b h) n = (relHomMap a b h).app (op (lineLevel n)) :=
  rfl

/-- The lines of the unit of the base. -/
abbrev baseUnitLines : lineDiagram (gammaUnit (firstTwo.obj Z)) ⟶
    lineDiagram (familyObjUnit (baseFamily (firstTwo.obj Z))) :=
  lineDiagramMap (u := gammaUnit (firstTwo.obj Z))
    (u' := familyObjUnit (baseFamily (firstTwo.obj Z)))
    ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
    ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
    ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))

/-- The lines of the unit of the base restrict to rows. -/
theorem baseUnitLines_restrict (n : SimplexCategory) {a b : SimplexCategory} (f : a ⟶ n)
    (g : b ⟶ n) (h : IsBelow f g) :
    linesApp (baseUnitLines Z) n ≫
        edgesRestrict (baseFamily (firstTwo.obj Z)) (K := lineLevel n) f g h =
      (lineRows Z n).map f g h ≫ (baseClosedUnit Z ≫
        familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z)))).app
          (op (pairIndex a b)) :=
  (congrArg (· ≫ edgesRestrict (baseFamily (firstTwo.obj Z)) (K := lineLevel n) f g h)
    (linesApp_lineDiagramMap _ _ _ n)).trans
      (relHomMap_doubleUnit_edgesRestrict Z (K := lineLevel n) f g h)

/-- Lines in the base read through a reading are read as their rows in the hub, up to homotopy. -/
theorem sameClass_baseUnitLines {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : Canon.IsInjectivelyFibrant Y) (φ : hubCells Z 1 ⟶ Y)
    {r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1}
    (hr : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ r)
      (baseClosedHub Z)) :
    SameClass (baseUnitLines Z ≫ lineValues (r ≫ φ))
      (toValues (hubRowsPairs ((HigherCat.Bridge.ofGammaSpace Z).map
        (SegalGamma.unitHom (1 : ℕ))) ≫ φ)) := by
  refine Eq.trans ?_ (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
    (congrArg toValues ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ φ) (lineRows_baseClosedHub Z)))))
  rw [lineValues_comp (lineRows Z) (map_lineRows Z) _ _ (baseUnitLines_restrict Z) (r ≫ φ)]
  refine sameClass_toValues hY (Canon.mapSpace.π₀_mk_ofHom_comp_left
    (restrictPairs (lineRows Z) (map_lineRows Z)) ?_)
  simpa only [Category.assoc] using Canon.mapSpace.π₀_mk_ofHom_comp_right hr φ

variable {Z} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **Values of surfaces in a hub.**  Natural surfaces whose lines in the base are, up to
homotopy, given lines moved by the unit, have values in the class of the rows of these lines. -/
theorem sameClass_surfaceValues_hubRows {U' X' : NUpleSimplicialSpace.{0} 3} {u' : U' ⟶ X'}
    (a : (HigherCat.Bridge.ofGammaSpace Z).obj ((0 : ℕ) : SegalGamma) ⟶ U')
    (b : (HigherCat.Bridge.ofGammaSpace Z).obj ((1 : ℕ) : SegalGamma) ⟶ X')
    (hab : (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ)) ≫ b = a ≫ u')
    (hab' : truncatedMap ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ))) ≫
      truncatedMap b = truncatedMap a ≫ truncatedMap u')
    (hY : Canon.IsInjectivelyFibrant (hubPlace.op ⋙ relHom u'))
    {w : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ hubCells Z 1}
    {r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1}
    (hr : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ r)
      (baseClosedHub Z))
    (hw : SameClass w (endsBase z₀ ≫ r)) {A : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    {g : A ⟶ surfaces Z 1 (totalUnitPoint z₀)}
    {s : A ⟶ lineDiagram (gammaUnit (firstTwo.obj Z))}
    (hs : SameClass (g ≫ baseLines z₀) (s ≫ baseUnitLines Z)) :
    SameClass (g ≫ surfaceValues (w ≫ Functor.whiskerLeft hubPlace.op (relHomMap a b hab)))
      (s ≫ lineDiagramMap (truncatedMap a) (truncatedMap b) hab' ≫ hubRows u') := by
  let φ := Functor.whiskerLeft hubPlace.op (relHomMap a b hab)
  have h₁ : SameClass (surfaceValues (w ≫ φ)) (surfaceValues (endsBase z₀ ≫ r ≫ φ)) := by
    refine sameClass_toValues hY (Canon.mapSpace.π₀_mk_ofHom_comp_left _ ?_)
    simpa only [Category.assoc] using Canon.mapSpace.π₀_mk_ofHom_comp_right hw φ
  rw [surfaceValues_endsBase] at h₁
  have h₂ := Canon.mapSpace.π₀_mk_ofHom_comp_left g h₁
  have h₃ := Canon.mapSpace.π₀_mk_ofHom_comp_right hs (lineValues (r ≫ φ))
  rw [Category.assoc, Category.assoc] at h₃
  refine Eq.trans ?_ (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom (s ≫ t)))
    (hubRows_relHomMap hab hab').symm)
  exact h₂.trans (h₃.trans
    (Canon.mapSpace.π₀_mk_ofHom_comp_left s (sameClass_baseUnitLines Z hY φ hr)))

end FusionFieldTheory.CosliceTwo
