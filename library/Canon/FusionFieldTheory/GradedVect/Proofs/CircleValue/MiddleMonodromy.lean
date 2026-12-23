/-
The values of shifted cells at the middle of a cut circle over two labels.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddlePoints
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointFamilies

/-!
# Values at the middle of a cut circle

The middle of a cut circle is the fold of two points over two labels, the first in the component
of the framed point. So pinned values of a family of shifted cells at these two points fold to
pinned values at the middle, and each pinned value at the framed point is homotopic to one at the
first of the two points.

## Main results

* `FusionFieldTheory.CircleValue.exists_middleValues`: **the values at the middle.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat.Bridge
  CobordismLow
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells fstLabel sndLabel)
open CobordismLow.Slices (circleVertex UnitCircle)
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (singlePoint familyVertex)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex lineMap)
open FusionFieldTheory.Extension (forgetColour)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {S : SSet.{0}} {M : Local.Diagram 2}
  (W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ M)

/-- A curve over one level, as a shifted point. -/
def pointAt {r : ℕ} (q : (curves.obj (DimensionOne.Index.mk r 0)) _⦋0⦌) :
    (joinCurves.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌ :=
  (curves.map (lineMap r (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :
    DimensionOne.Index.mk r 0 ⟶ joinIndex.obj (Local.Index.mk r (cellIndex 0 0)))).app (op ⦋0⦌) q

/-- Shifted points are natural in the labels. -/
theorem map_pointAt {r r' : ℕ} (g : @Quiver.Hom SegalGamma _ r r')
    (q : (curves.obj (DimensionOne.Index.mk r 0)) _⦋0⦌) :
    (joinCurves.map ((g, 𝟙 _) : Local.Index.mk r (cellIndex 0 0) ⟶
        Local.Index.mk r' (cellIndex 0 0))).app (op ⦋0⦌) (pointAt q) =
      pointAt ((curves.map ((g, 𝟙 _) : DimensionOne.Index.mk r 0 ⟶
        DimensionOne.Index.mk r' 0)).app (op ⦋0⦌) q) := by
  have key : ∀ {i j j' k : DimensionOne.Index} (a : i ⟶ j) (b : j ⟶ k) (a' : i ⟶ j') (b' : j' ⟶ k)
      (x : (curves.obj i) _⦋0⦌), a ≫ b = a' ≫ b' →
      (curves.map b).app (op ⦋0⦌) ((curves.map a).app (op ⦋0⦌) x) =
        (curves.map b').app (op ⦋0⦌) ((curves.map a').app (op ⦋0⦌) x) := fun a b a' b' x h ↦ by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, h,
      Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine key _ (joinIndex.map ((g, 𝟙 _) : Local.Index.mk r (cellIndex 0 0) ⟶
    Local.Index.mk r' (cellIndex 0 0))) _ _ q ?_
  refine Prod.ext ((Category.id_comp g).trans (Category.comp_id g).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  exact SimplexCategory.isTerminalZero.hom_ext _ _

variable {z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z) {φ : joinCurves ⟶ M}
  (ht : W ≫ tailRestrict M = Canon.mapSpace.proj joinCurves S ≫ φ)
  {Y : Type} [TopologicalSpace Y] [SSet.KanComplex ((labelCells M 1 _⦋0⦌) _⦋0⦌)]

include hh ht in
/-- **The values at the middle.** Some shifted point over two labels has at every lift of its
values with constant pins folds lifting the values at the middle corner of a cut circle, and
every lift of the values at the framed point with constant pins is homotopic to one of the values
at its first image, with pins in the components of its own. The second images of lifts lift the
values at one downward point. -/
theorem exists_middleValues (s : S _⦋0⦌) (g : C(UnitCircle, Y))
    {σ : (curves.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex g) = σ) :
    ∃ q : (joinCurves.obj (Local.Index.mk 2 (cellIndex 0 0))) _⦋0⦌,
      (∀ (Φ : S ⟶ (pinned (labelCells M 2) _⦋1⦌) _⦋0⦌)
        (y : Fin 2 → levelPoint (pinned (labelCells M 2)) 0),
        Φ ≫ ((pinnedι (labelCells M 2)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W 2 q →
        (∀ v : Fin 2,
          Φ ≫ vertexApp (pinned (labelCells M 2)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) →
        (Φ ≫ ((pinnedMap (HigherCat.Bridge.cellsMap 1 ((Functor.curry.obj M).map gammaFold))).app
            (op ⦋1⦌)).app (op ⦋0⦌)) ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          familyAt W 1 (pointAt ((curves.map (corner 1)).app (op ⦋0⦌) σ))) ∧
      (∀ (τ : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌)
        (y : Fin 2 → levelPoint (pinned (labelCells M 1)) 0),
        τ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
            familyAt W 1 (pointAt (framesPoint 1)) →
        (∀ v : Fin 2,
          τ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) →
        ∃ (Ψ : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌)
          (y' : Fin 2 → levelPoint (pinned (labelCells M 1)) 0),
          Ψ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
              familyAt W 1 ((joinCurves.map ((fstLabel, 𝟙 _) : Local.Index.mk 2 (cellIndex 0 0) ⟶
                Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) q) ∧
          (∀ v : Fin 2,
            Ψ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v)) ∧
          (∀ v, SSet.π₀.mk (y' v) = SSet.π₀.mk (y v)) ∧ Canon.IsHomotopic τ Ψ) ∧
      ∃ (n : DimensionOne.Lists.Name) (d : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌),
        (toListBord.app _).app (op ⦋0⦌) d = familyVertex (singlePoint false n) ∧
        ∀ (Φ : S ⟶ (pinned (labelCells M 2) _⦋1⦌) _⦋0⦌)
          (y : Fin 2 → levelPoint (pinned (labelCells M 2)) 0),
          Φ ≫ ((pinnedι (labelCells M 2)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W 2 q →
          (∀ v : Fin 2,
            Φ ≫ vertexApp (pinned (labelCells M 2)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v)) →
          (Φ ≫ ((pinnedMap (HigherCat.Bridge.cellsMap 1 ((Functor.curry.obj M).map sndLabel))).app
              (op ⦋1⦌)).app (op ⦋0⦌)) ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
            familyAt W 1 (pointAt ((openCurves.app _).app (op ⦋0⦌) d)) := by
  obtain ⟨q, hfold, hfst, n, d, hd, hlist⟩ := exists_middlePoints g hσ
  refine ⟨pointAt q, fun Φ y hΦ hy ↦ ?_, fun τ y hτ hy ↦ ?_, n, d, hlist, fun Φ y hΦ hy ↦ ?_⟩
  · refine (pinned_familyAt_label W gammaFold _ hΦ hy).1.trans (congrArg (familyAt W 1) ?_)
    exact (map_pointAt gammaFold q).trans (congrArg pointAt hfold)
  · refine exists_isHomotopic_pinned_familyAt W hh ht 1 s ?_ hτ hy
    refine Eq.trans ?_ (congrArg SSet.π₀.mk (map_pointAt fstLabel q)).symm
    exact HigherCat.Bridge.π₀_mk_app_eq (curves.map _) hfst.symm
  · refine (pinned_familyAt_label W sndLabel _ hΦ hy).1.trans (congrArg (familyAt W 1) ?_)
    exact (map_pointAt sndLabel q).trans (congrArg pointAt hd.symm)

end FusionFieldTheory.CircleValue
