/-
Sheets without wells.
-/
import Canon.Lemmas.CircleCore.Columns.PairGrids
import Canon.Lemmas.CircleCore.Columns.SingleFillings
import Canon.Lemmas.CircleCore.StrictUnits

/-!
# Sheets without wells

A column of a sheet that lies between a line and itself has no wells. There is one sheet without
wells, whose endomorphism is the identity.

## Main definitions and results

* `AdditionalLemmas.CircleCore.labelledWells.plainObj`, `AdditionalLemmas.CircleCore.filledWells.plainObj`:
  the sheet without wells.
* `AdditionalLemmas.CircleCore.labelledWells.restrict_eq_plain`
* `AdditionalLemmas.CircleCore.long_plainObj`: it gives the constant strict grid.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a a' : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

/-- The cells of a column between a line and itself are constant. -/
theorem restrict_comp_proj {S : ColumnSystem} {φ : a' ⟶ a} {θ : a' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ a}
    (h : θ ≫ v = φ) (i : S.ι) :
    ColumnSystem.restrict φ ≫ S.proj x a' i = constAt x (S.ξ i) _ _ _ := by
  subst h
  rw [← ColumnSystem.restrict_comp_restrict, Category.assoc, ColumnSystem.restrict_proj,
    ← Category.assoc, ColumnSystem.restrict_proj, ColumnSystem.proj_line]
  exact constAt_comp x _ (Category.comp_id _)

/-- A column between a line and itself has no wells. -/
theorem labelledWells.restrict_eq_plain {φ : a' ⟶ a} {θ : a' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ a}
    (h : θ ≫ v = φ) : ColumnSystem.restrict φ = plain x a' b ((labelledWells b).space x a) :=
  labelledWells.hom_ext (restrict_comp_proj h _) (restrict_comp_proj h _) (restrict_comp_proj h _)

theorem filledWells.restrict_eq_plain {φ : a' ⟶ a} {θ : a' ⟶ ⦋0⦌} {v : ⦋0⦌ ⟶ a} (h : θ ≫ v = φ) :
    ColumnSystem.restrict φ = plain x a' b ((filledWells b).space x a) :=
  filledWells.hom_ext (restrict_comp_proj h _) (restrict_comp_proj h _)

variable (x a b) in
/-- The sheet without wells. -/
def labelledWells.plainObj : ((labelledWells b).space x a).Obj :=
  objMap (plain x a b ((Functor.const _).obj Δ[0])) (SSet.stdSimplex.obj₀Equiv.symm 0)

variable (x a b) in
/-- The sheet without wells. -/
def filledWells.plainObj : ((filledWells b).space x a).Obj :=
  objMap (plain x a b ((Functor.const _).obj Δ[0])) (SSet.stdSimplex.obj₀Equiv.symm 0)

theorem labelledWells.objMap_plain (w : W.Obj) : objMap (plain x a b W) w = plainObj x a b :=
  (congrArg (fun t => objMap t w) (labelledWells.hom_ext rfl rfl rfl :
    plain x a b W = toPoint W ≫ plain x a b ((Functor.const _).obj Δ[0]))).trans
      (congrArg (objMap (plain x a b ((Functor.const _).obj Δ[0])))
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))

theorem filledWells.objMap_plain (w : W.Obj) : objMap (plain x a b W) w = plainObj x a b :=
  (congrArg (fun t => objMap t w) (filledWells.hom_ext rfl rfl :
    plain x a b W = toPoint W ≫ plain x a b ((Functor.const _).obj Δ[0]))).trans
      (congrArg (objMap (plain x a b ((Functor.const _).obj Δ[0])))
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))

theorem objMap_plainObj : objMap toLabelledWells (filledWells.plainObj x a b) =
    labelledWells.plainObj x a b :=
  congrArg (fun t => objMap t _) plain_comp_toLabelledWells

theorem labelledWells.face_plainObj (i : Fin (b + 2)) :
    objMap (labelledWells.face i) (labelledWells.plainObj x a (b + 1)) =
      labelledWells.plainObj x a b :=
  congrArg (fun t => objMap t _) (labelledWells.hom_ext (constAt_comp_stepMap x _ (𝟙 _) _)
    (constAt_comp_stepMap x _ (𝟙 _) _) (constAt_comp_stepMap x _ (𝟙 _) _) :
      plain x a (b + 1) ((Functor.const _).obj Δ[0]) ≫ labelledWells.face i = plain x a b _)

theorem filledWells.face_plainObj (i : Fin (b + 2)) :
    objMap (filledWells.face i) (filledWells.plainObj x a (b + 1)) = filledWells.plainObj x a b :=
  congrArg (fun t => objMap t _) (filledWells.hom_ext (constAt_comp_stepMap x _ (𝟙 _) _)
    (constAt_comp_stepMap x _ (𝟙 _) _) :
      plain x a (b + 1) ((Functor.const _).obj Δ[0]) ≫ filledWells.face i = plain x a b _)

/-- The endomorphism that the sheet without wells gives is the identity. -/
theorem long_plainObj {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)}
    {x : (R.obj (1 : ℕ)).Obj} :
    objMap filledWells.long (filledWells.plainObj x a b) = strictGrids.unit x a ⦋1⦌ := by
  have h : filledWells.plain x a b ((filledWells b).space x a) ≫ filledWells.long =
      filledWells.long ≫ strictGrids.map (𝟙 a) (δ (2 : Fin 3) ≫ σ (0 : Fin 2)) := by
    rw [← filledPairs.ofLeft_comp_right, Category.assoc, ← filledPairs.grid_right,
      ← Category.assoc, filledPairs.ofLeft_comp_grid, Category.assoc, strictGrids.map_comp_map,
      Category.comp_id]
  have h' : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
      δ (2 : Fin 3) ≫ σ (0 : Fin 2) := by
    ext i
    fin_cases i <;> rfl
  exact (congrArg (objMap filledWells.long) (filledWells.objMap_plain _).symm).trans
    ((congrArg (fun t => objMap t (filledWells.plainObj x a b)) h).trans
      (strictGrids.objMap_map_of_right h' (𝟙 a)
        (objMap filledWells.long (filledWells.plainObj x a b))))

end AdditionalLemmas.CircleCore

end
