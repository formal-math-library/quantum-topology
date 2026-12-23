/-
The rows of lines with ends at one unit have one point at the vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedPoint

/-!
# Rows of lines at a unit

The rows of a family of closed lines of the first two directions whose ends are one unit see,
at a vertex of the second entry, neither the vertex nor the first entry: they are the row of that
unit, which lies among the units of the base.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_rowUnit`: **rows at a unit are one point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (toUnit)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- A smaller line before the rows of a closed line. -/
theorem map_rowRestrict {K K' : Fin 1 → SimplexCategory} (φ : K' ⟶ K) {b : SimplexCategory}
    (g : b ⟶ K' 0) (a : SimplexCategory) :
    (relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).map φ.op ≫ rowRestrict Z g a =
      rowRestrict Z (g ≫ φ 0) a := by
  have h : ∀ (m : ℕ) (n : SimplexCategory),
      (((firstTwo.obj Z).obj (m : SegalGamma)).curry.obj (op n)).map φ.op ≫ rowPart Z m n g a =
        rowPart Z m n (g ≫ φ 0) a := fun m n ↦ by
    refine (((firstTwo.obj Z).obj (m : SegalGamma)).map_comp _ _).symm.trans
      (congrArg ((firstTwo.obj Z).obj (m : SegalGamma)).map
        (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  exact map_linesToPoints (isLineComparison_rowPart Z g a) φ.op
    (isLineComparison_rowPart Z (g ≫ φ 0) a) (h 1 ⦋1⦌) (h 1 ⦋0⦌) (h 0 ⦋0⦌)

/-- At a vertex the rows of a closed line are the row of its end. -/
theorem rowRestrict_vertex (a : SimplexCategory) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    rowRestrict Z (K := lineLevel ⦋1⦌) v a =
      (relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).map (lineHom v).op ≫
        rowRestrict Z (K := lineLevel ⦋0⦌) (𝟙 ⦋0⦌) ⦋0⦌ ≫
          (baseClosedRows Z).map (pairHom (SimplexCategory.const a ⦋0⦌ 0) (𝟙 ⦋0⦌)).op := by
  symm
  refine (congrArg (_ ≫ ·) (rowRestrict_step Z (K := lineLevel ⦋0⦌) (𝟙 ⦋0⦌)
    (SimplexCategory.const a ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans ?_
  refine (map_rowRestrict Z (K := lineLevel ⦋1⦌) (K' := lineLevel ⦋0⦌) (lineHom v)
    (𝟙 ⦋0⦌ ≫ 𝟙 ⦋0⦌) a).trans ?_
  exact congrArg (fun g ↦ rowRestrict Z (K := lineLevel ⦋1⦌) g a)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

variable {Z} {W : SSet.{0}}
  {j : W ⟶ (relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).obj (op (lineLevel ⦋1⦌))}
  {w : ((((firstTwo.obj Z).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
  (hj : ∀ e : Fin 2, j ≫ (relHom ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).map
      (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op =
    SSet.const (((relUnit ((firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ)))).app
      (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w))

include hj in
/-- **The rows of lines with ends at one unit are one point at the vertices, a unit of the
base.** -/
theorem exists_rowUnit :
    ∃ (r : 𝟙_ _ ⟶ baseClosedRows Z) (zR : 𝟙_ _ ⟶ _),
      (rowLines Z j).HasPointRows r ∧
        r ≫ baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) =
          zR ≫ familyUnit (modelFamily (baseFamily (firstTwo.obj Z))) := by
  let u := (firstTwo.obj Z).map (SegalGamma.unitHom (1 : ℕ))
  let a₀ := (doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma)
  let e := (rowRestrict Z (K := lineLevel ⦋0⦌) (𝟙 ⦋0⦌) ⦋0⦌).app (op ⦋0⦌)
    (((relUnit u).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
  let T := baseFamily (firstTwo.obj Z)
  obtain ⟨r, zR, hr, hc⟩ := exists_pair_points
    (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit T)) (familyUnit (modelFamily T)) (e := e)
    (u := ((restrictPoint 0).app (T.obj (op ⦋1⦌))).app (op ⦋0⦌)
      ((((curryMap a₀).app (op ⦋1⦌)).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (relHomMap_doubleUnit_edgesRestrict Z (K := lineLevel ⦋0⦌) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
          (Codiagonal.isBelow_point _ _)) (op ⦋0⦌)) _).symm.trans ?_
      refine (congrArg ((pointRestrict T).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (relUnit_app_map a₀ _
          ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))
            (op (lineLevel ⦋0⦌))) (op ⦋0⦌)) w)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app relUnit_pointRestrict (op ⦋0⦌)) _)
  refine ⟨r, zR, fun {a} f i h ↦ ?_, hc⟩
  obtain ⟨v, rfl⟩ : ∃ v, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ v :=
    ⟨i.toOrderHom 0, SimplexCategory.eq_const_of_zero i⟩
  refine Eq.trans ?_ (toUnit_comp_app r a).symm
  refine (congrArg (j ≫ ·) (rowRestrict_vertex Z a (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hj v)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))))
  exact congrArg (((baseClosedRows Z).map (pairHom (SimplexCategory.const a ⦋0⦌ 0)
    (𝟙 ⦋0⦌)).op).app (op ⦋0⦌)) hr.symm

end FusionFieldTheory.CosliceTwo
