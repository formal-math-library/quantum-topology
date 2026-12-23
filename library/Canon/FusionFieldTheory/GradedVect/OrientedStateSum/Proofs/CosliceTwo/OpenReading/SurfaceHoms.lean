/-
The cells of surfaces as 2-morphisms between fixed 1-morphisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfacePaths

/-!
# The cells of surfaces at fixed objects

When the objects of two vertices, the last object and the two circles of a family are given, the
cell of the two vertices is a 2-morphism between the given 1-morphisms and the side.  Along a
path of families with constant vertices it moves by the cell of the path of the side.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.edge_circleArr_congr`: circles with one point.
* `FusionFieldTheory.CosliceTwo.SquareValues.sideHomAt`, `surfaceHomAt`: the side and the cell.
* `FusionFieldTheory.CosliceTwo.SquareValues.surfaceHomAt_path`: **invariance along paths.**
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  {hW : IsMarked (pinnedMark (stepSpace Y))} {a b o : MarkedBicat hW}

/-- The objects of a vertex with one point agree. -/
theorem circleObj_congr {M : ℕ} (D : RectangleData F ⦋N⦌) (D' : RectangleData F ⦋M⦌)
    {i : Fin (N + 1)} {j : Fin (M + 1)}
    (h : D.point (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
        (isBelow_self _) =
      D'.point (SimplexCategory.const ⦋0⦌ ⦋M⦌ j) (SimplexCategory.const ⦋0⦌ ⦋M⦌ j)
        (isBelow_self _)) :
    (V.circleObj D i : MarkedBicat hW) = V.circleObj D' j :=
  congrArg MarkedBicat.mk (congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋0⦌)) _) h)

/-- The last objects of all families agree. -/
theorem lastObj_congr {M : ℕ} (D : RectangleData F ⦋N⦌) (D' : RectangleData F ⦋M⦌) :
    (V.lastObj D : MarkedBicat hW) = V.lastObj D' :=
  congrArg (fun t ↦ (⟨markAt (pinnedMark (stepSpace Y)) t 0⟩ : MarkedBicat hW))
    (V.rowPoint_last D D' _ _ _ _ _ _)

/-- The circles of a vertex with one point agree. -/
theorem edge_circleArr_congr {M : ℕ} (D : RectangleData F ⦋N⦌) (D' : RectangleData F ⦋M⦌)
    {i : Fin (N + 1)} {j : Fin (M + 1)}
    (h : D.point (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
        (isBelow_self _) =
      D'.point (SimplexCategory.const ⦋0⦌ ⦋M⦌ j) (SimplexCategory.const ⦋0⦌ ⦋M⦌ j)
        (isBelow_self _)) :
    (V.circleArr (hW := hW) D i i le_rfl).edge = (V.circleArr (hW := hW) D' j j le_rfl).edge := by
  let u := SimplexCategory.const ⦋0⦌ ⦋N⦌ i
  let u' := SimplexCategory.const ⦋0⦌ ⦋M⦌ j
  have e : ∀ {a b : SimplexCategory} (s : a ⟶ ⦋0⦌) (t : b ⟶ ⦋0⦌) (f : a ⟶ ⦋N⦌) (g : b ⟶ ⦋N⦌)
      (k : IsBelow f g) (f' : a ⟶ ⦋M⦌) (g' : b ⟶ ⦋M⦌) (k' : IsBelow f' g'),
      f = s ≫ u → g = t ≫ u → f' = s ≫ u' → g' = t ≫ u' → D.point f g k = D'.point f' g' k' := by
    intro a b s t f g k f' g' k' hf hg hf' hg'
    subst hf hg hf' hg'
    exact (D.map_point u u (isBelow_self _) s t).symm.trans
      ((congrArg ((F.map (pairHom s t).op).app (op ⦋0⦌)) h).trans
        (D'.map_point u' u' (isBelow_self _) s t))
  refine pinPoint_congr (congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋1⦌)) _) ?_)
    (funext fun v ↦ congrArg (V.valueAt (q := op (pairIndex ⦋0⦌ ⦋0⦌)) _) ?_)
    (funext fun v ↦ congrArg (fun x ↦ lift (SSet.const x) (𝟙 Δ[1]) ≫ V.head.app (op ⦋0⦌))
      (congrArg (V.valueAt (q := op (pairIndex (shiftUp.obj ⦋0⦌) ⦋0⦌)) _) ?_))
  · exact e (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) _ _ _ _ _ _ (Category.id_comp _).symm
      (SimplexCategory.const_comp _ u _).symm (Category.id_comp _).symm
      (SimplexCategory.const_comp _ u' _).symm
  · exact e (𝟙 _) (𝟙 _) _ _ _ _ _ _ (by simp [u]) (by simp [u]) (by simp [u'])
      (by simp [u'])
  · refine e (SimplexCategory.const _ ⦋0⦌ 0) (𝟙 _) _ _ _ _ _ _ ?_ (by simp [u]) ?_
      (by simp [u']) <;>
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      induction x using Fin.cases <;> rfl

/-- The side of two vertices between given objects. -/
def sideHomAt (D : RectangleData F ⦋N⦌) (i j : Fin (N + 1)) (hij : i ≤ j)
    (ha : V.circleObj D i = a) (hb : V.circleObj D j = b) : a ⟶ b where
  edge := (V.sideArr (hW := hW) D j i j hij le_rfl).edge
  start_eq := (V.sideArr (hW := hW) D j i j hij le_rfl).start_eq.trans
    (congrArg MarkedBicat.mark ha)
  end_eq := (V.sideArr (hW := hW) D j i j hij le_rfl).end_eq.trans (congrArg MarkedBicat.mark hb)

variable {fi : a ⟶ o} {fj : b ⟶ o}

/-- The cell of two vertices, transported to given circles. -/
def surfaceCellAt (D : RectangleData F ⦋N⦌) (i j : Fin (N + 1)) (hij : i ≤ j)
    (ha : V.circleObj D i = a) (hb : V.circleObj D j = b) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge) :
    fi.point ⟶ (compArr (V.sideHomAt D i j hij ha hb) fj).point :=
  eqToHom (congrArg HoPoint.mk hi) ≫ V.surfaceCell D i j hij ≫
    eqToHom (point_compArr_congr (f' := V.sideHomAt D i j hij ha hb) (g' := fj) ha hb ho rfl
      hj.symm)

/-- **The cell of two vertices between given circles.** -/
def surfaceHomAt (D : RectangleData F ⦋N⦌) (i j : Fin (N + 1)) (hij : i ≤ j)
    (ha : V.circleObj D i = a) (hb : V.circleObj D j = b) (ho : V.lastObj D = o)
    (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge) :
    fi ⟶ V.sideHomAt D i j hij ha hb ≫ fj :=
  V.surfaceCellAt D i j hij ha hb ho hi hj

variable (P : RectanglePath F ⦋N⦌) (hP : P.IsFixed) (i j : Fin (N + 1)) (hij : i ≤ j)
  (ha : V.circleObj (P.at_ 0) i = a) (hb : V.circleObj (P.at_ 0) j = b)
  (ha' : V.circleObj (P.at_ 1) i = a) (hb' : V.circleObj (P.at_ 1) j = b)

/-- The cell of the path of a side between given objects. -/
def sideHomPath : V.sideHomAt (P.at_ 0) i j hij ha hb ⟶ V.sideHomAt (P.at_ 1) i j hij ha' hb' :=
  V.sidePathCell (hW := hW) P hP j i j hij le_rfl

/-- The cell of the path of a side is invertible. -/
theorem isIso_sideHomPath : IsIso (V.sideHomPath P hP i j hij ha hb ha' hb') :=
  let e := @asIso (HoPoint (hW.isPinned.segal 1)) _ _ _
    (V.sidePathCell (hW := hW) P hP j i j hij le_rfl)
    (V.isIso_sidePathCell (hW := hW) P hP j i j hij le_rfl)
  (isoOfCell (f := V.sideHomAt (P.at_ 0) i j hij ha hb)
    (g := V.sideHomAt (P.at_ 1) i j hij ha' hb') e).isIso_hom

/-- **The cell of two vertices moves with its side along a path with constant vertices.** -/
theorem surfaceHomAt_path (ho : V.lastObj (P.at_ 0) = o) (ho' : V.lastObj (P.at_ 1) = o)
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) (P.at_ 0) j j le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) i i le_rfl).edge)
    (hj' : fj.edge = (V.circleArr (hW := hW) (P.at_ 1) j j le_rfl).edge) :
    V.surfaceHomAt (P.at_ 0) i j hij ha hb ho hi hj ≫ V.sideHomPath P hP i j hij ha hb ha' hb' ▷ fj =
      V.surfaceHomAt (P.at_ 1) i j hij ha' hb' ho' hi' hj' := by
  subst ha hb ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  have key := V.surfaceCell_path (hW := hW) P hP i j hij
  change (eqToHom _ ≫ V.surfaceCell (hW := hW) (P.at_ 0) i j hij ≫ eqToHom _) ≫
      horCell (V.sidePathCell P hP j i j hij le_rfl)
        (𝟙 (V.circleArr (hW := hW) (P.at_ 0) j j le_rfl).point) =
    eqToHom _ ≫ V.surfaceCell (hW := hW) (P.at_ 1) i j hij ≫ eqToHom _
  exact (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _))).trans key

end FusionFieldTheory.CosliceTwo.SquareValues
