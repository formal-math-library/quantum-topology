/-
The sheet of the unit, with states on the unit in its well.
-/
import Canon.Lemmas.CircleCore.Labels.LongEdges
import Canon.Lemmas.CircleCore.Labels.WellSheets

/-!
# The sheet of the unit

In a theory with a single object, the unit and its degeneracies give a sheet with a well. The
states on the unit fill the well, and are then the whole sheet: an endomorphism of the identity of
the unit.

## Main definitions

* `AdditionalLemmas.CircleCore.unitSheet`: the sheet of the unit.
* `AdditionalLemmas.CircleCore.unitFilled`: the states on the unit, in the well of this sheet.
* `AdditionalLemmas.CircleCore.unitStates`: the states on the unit, as strict endomorphisms.

## Main results

* `AdditionalLemmas.CircleCore.unitFilled_comp_toLabelledWells`: the states in the well.
* `AdditionalLemmas.CircleCore.unitFilled_comp_long`: the whole sheet.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

section Unit

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) (e : (R.obj (0 : ℕ)).Obj)

/-- Degeneracies of the unit object are the unit. -/
theorem constAt_gammaBase {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) (W : NUpleSimplicialSpace.{u} n) :
    constAt (gammaBase R e (1 : ℕ)) r a b W = constHom (unitObj h₀ _) W := by
  refine (eq_constHom_unitObj_iff h₀ _).2 fun k l w => unitCells_le_preimage _ k _ ?_
  let K := (toZero (cellIndex (op ⦋0⦌) (op ⦋0⦌) k).unop).op
  let p := ((toPoint W).app k).app l w
  refine ⟨(SSet.const (((R.obj (0 : ℕ)).map K).app (op ⦋0⦌) e) : Δ[0] ⟶ _).app l p, ?_⟩
  have h (y) := congrArg (fun t => (t.app k).app l y)
    (grids_map_gamma R (SegalGamma.unitHom (1 : ℕ)) (op ⦋0⦌) (op ⦋0⦌))
  have h' : (SSet.const (((R.obj (0 : ℕ)).map K).app (op ⦋0⦌) e) : Δ[0] ⟶ _) ≫
      (R.map (SegalGamma.unitHom (1 : ℕ))).app _ =
        SSet.const (((R.obj (1 : ℕ)).map K).app (op ⦋0⦌) (gammaBase R e (1 : ℕ))) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) e)
      ((R.map (SegalGamma.unitHom (1 : ℕ))).naturality K)))
  exact (h _).trans (congrArg (fun t => t.app l p) h')

/-- Degeneracies of the unit object, as objects. -/
theorem lineObj_gammaBase {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) : lineObj (gammaBase R e (1 : ℕ)) r a b = unitObj h₀ _ := by
  let w : NUpleSimplicialSpace.Obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
    (Δ[0] : SSet.{u})) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  exact (objMap_constAt (gammaBase R e (1 : ℕ)) r a b w).symm.trans ((congrArg (objMap · w)
    (constAt_gammaBase h₀ e r a b _)).trans (objMap_constHom _ w))

variable {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj} (hs : s = unitObj h₀ _)

/-- The sheet of the unit, with the unit in the well. -/
def unitSheet : WellSheet (gammaBase R e (1 : ℕ)) s where
  floor := unitObj h₀ _
  sheet := unitObj h₀ _
  part := (objMap_unitObj h₀ _).trans hs.symm
  fold := (objMap_unitObj h₀ _).trans (objMap_unitObj h₀ _).symm
  line := (objMap_unitObj h₀ _).trans (lineObj_gammaBase h₀ e _ _ _).symm
  top := (objMap_unitObj h₀ _).trans (lineObj_gammaBase h₀ e _ _ _).symm
  floorWall _ := (objMap_unitObj h₀ _).trans (lineObj_gammaBase h₀ e _ _ _).symm
  sheetWall _ := (objMap_unitObj h₀ _).trans (lineObj_gammaBase h₀ e _ _ _).symm

/-- A face of a cell is the unit if it is a face of a face that is the unit. -/
theorem map_comp_map_eq_unit {W : NUpleSimplicialSpace.{u} n}
    {c c' d d' : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {y : W ⟶ (grids R).obj c}
    {φ : c ⟶ c'} {ψ : c' ⟶ d} {χ : c ⟶ d'} {ω : d' ⟶ d} (h : φ ≫ ψ = χ ≫ ω)
    (hy : y ≫ (grids R).map χ = constHom (unitObj h₀ _) W) :
    (y ≫ (grids R).map φ) ≫ (grids R).map ψ = constHom (unitObj h₀ _) W :=
  (map_comp_map_eq h).trans ((congrArg (· ≫ (grids R).map ω) hy).trans ((constHom_comp _ _).trans
    (congrArg (constHom · W) (objMap_unitObj h₀ ω))))

include hs in
/-- States on the unit end at the unit. -/
theorem fillingsι_top : fillingsι s ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
    constHom (unitObj h₀ _) _ :=
  (fillingsι_face s).trans (congrArg (constHom · _) hs)

/-- The lines of a state are the unit. -/
theorem fillingsι_line {b : ℕ} (s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj)
    (v : ⦋0⦌ ⟶ ⦋1⦌) : fillingsι s ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) =
      constHom (unitObj h₀ _) _ := by
  rw [SimplexCategory.eq_const_of_zero v]
  exact fillingsι_side h₀ s _

/-- States on the unit, in the well of a sheet. -/
def unitFilled : Fillings s ⟶ (filledWells 0).space (gammaBase R e (1 : ℕ)) ⦋1⦌ :=
  filledWells.lift (fillingsι s ≫ (grids R).map (SegalGamma.insertion 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _))
    (fillingsι s ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.σ 1).op))
    (by
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      refine congrArg (fun g => fillingsι s ≫ (grids R).map g) (Prod.ext ?_ (Prod.ext rfl ?_))
      · exact (insertion_comp_fold 1).trans (Category.comp_id _).symm
      · exact congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))).symm)
    ((map_comp_map_eq_unit h₀ (label_comp_step _ _) (fillingsι_row h₀ s)).trans
      (constAt_gammaBase h₀ e _ _ _ _).symm)
    (by
      rw [Category.assoc, ← Functor.map_comp]
      exact (comp_map_eq_constHom h₀ _ (SegalGamma.insertion 1 ≫ SegalGamma.segalMorphism 2 0)
        (fun j => by fin_cases j <;> rfl) _).trans (constAt_gammaBase h₀ e _ _ _ _).symm)
    ((map_comp_map_eq_unit h₀ (φ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.σ 1).op)
      (ψ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices 2 2) (χ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) (ω := 𝟙 _)
      (Prod.ext rfl (Prod.ext rfl (Quiver.Hom.unop_inj (by decide)))) (fillingsι_top h₀ hs)).trans
        (constAt_gammaBase h₀ e _ _ _ _).symm)
    (fun v => (map_comp_map_eq_unit h₀ (face_comp_line _ _ _) (fillingsι_line h₀ s v)).trans
      (constAt_gammaBase h₀ e _ _ _ _).symm)
    (fun v => (map_comp_map_eq_unit h₀ (face_comp_line _ _ _) (fillingsι_line h₀ s v)).trans
      (constAt_gammaBase h₀ e _ _ _ _).symm)

/-- The wells are filled by the states. -/
theorem unitFilled_comp_beside : unitFilled h₀ e hs ≫ filledWells.beside _ _ 0 =
    fillingsι s ≫ (grids R).map (SegalGamma.insertion 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
  rfl

/-- The whole sheet is a degeneracy of the states. -/
theorem unitFilled_comp_whole : unitFilled h₀ e hs ≫ filledWells.whole _ _ 0 =
    fillingsι s ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.σ 1).op) :=
  rfl

/-- The state in the well of the sheet of the unit. -/
theorem unitFilled_comp_toLabelledWells :
    unitFilled h₀ e hs ≫ toLabelledWells = (unitSheet h₀ e hs).label h₀ := by
  refine labelledWells.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, toLabelledWells_comp_state, ← Category.assoc, unitFilled_comp_beside,
      WellSheet.label_comp_state]
    have h : (SegalGamma.insertion 1 ×ₘ 𝟙 (op ⦋1⦌) ×ₘ 𝟙 (op ⦋0 + 1⦌)) ≫
        (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _) = 𝟙 _ :=
      Prod.ext (SegalGamma.insertion_comp_segalMorphism_self 1) (Category.id_comp _)
    rw [Category.assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id, Category.comp_id]
  · rw [Category.assoc, toLabelledWells_comp_floor, ← Category.assoc, unitFilled_comp_beside,
      WellSheet.label_comp_floor]
    exact map_comp_map_eq_unit h₀ (label_comp_step _ _) (fillingsι_top h₀ hs)
  · rw [Category.assoc, toLabelledWells_comp_sheet, ← Category.assoc, unitFilled_comp_whole,
      WellSheet.label_comp_sheet]
    exact map_comp_map_eq_unit h₀ (φ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.σ 1).op)
      (ψ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)
      (χ := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) (ω := 𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.σ 0).op)
      (Prod.ext rfl (Prod.ext rfl (Quiver.Hom.unop_inj (by decide)))) (fillingsι_top h₀ hs)

end Unit

section Strict

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) (e : (R.obj (0 : ℕ)).Obj)
  {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj} (hs : s = unitObj h₀ _)

include hs in
/-- The ends of a state on the unit. -/
theorem fillingsι_end (w : ⦋0⦌ ⟶ ⦋1⦌) : fillingsι s ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w.op) =
    constHom (unitObj h₀ _) _ := by
  rw [SimplexCategory.eq_const_of_zero w]
  generalize w.toOrderHom 0 = i
  fin_cases i
  · exact fillingsι_row h₀ s
  · have h : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
    exact (congrArg (fun g => fillingsι s ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ Quiver.Hom.op g)) h).trans
      (fillingsι_top h₀ hs)

/-- **States on the unit** are endomorphisms of its identity. -/
def unitStates : Fillings s ⟶ strictGrids (gammaBase R e (1 : ℕ)) ⦋1⦌ ⦋1⦌ :=
  toStrictGrids (fillingsι s)
    (fun v => (fillingsι_line h₀ s v).trans (constAt_gammaBase h₀ e _ _ _ _).symm)
    fun w => (fillingsι_end h₀ hs w).trans (constAt_gammaBase h₀ e _ _ _ _).symm

/-- The states on the unit as cells. -/
theorem unitStates_comp : unitStates h₀ e hs ≫ gridCells _ ⦋1⦌ ⦋1⦌ = fillingsι s :=
  rfl

/-- **The whole sheet** is the state in its well. -/
theorem unitFilled_comp_long :
    unitFilled (n := n + 1) h₀ e hs ≫ filledWells.long = unitStates h₀ e hs := by
  rw [← cancel_mono (gridCells _ ⦋1⦌ ⦋1⦌), Category.assoc, filledWells.long_comp, unitStates_comp,
    ← Category.assoc, unitFilled_comp_whole, Category.assoc, ← Functor.map_comp]
  have h : (@CategoryStruct.id SegalGamma _ (1 : ℕ) ×ₘ 𝟙 (op ⦋1⦌) ×ₘ (SimplexCategory.σ 1).op) ≫
      (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.diag (0 + 2)).op) = 𝟙 _ :=
    Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (by decide)))
  refine (congrArg (fun g => fillingsι s ≫ (grids R).map g) h).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end Strict

end AdditionalLemmas.CircleCore
