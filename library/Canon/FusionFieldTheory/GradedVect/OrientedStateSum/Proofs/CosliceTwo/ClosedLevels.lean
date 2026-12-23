/-
Closed edges of the levels over grids and their lifts to the unit.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.GridSteps

/-!
# Closed edges of the levels over grids

An edge of the levels with both ends at the unit is an edge of the undercategory over a grid with
both ends at the unit whose edge of the base comes from the strict grid and is there the unit.
A chain of such edges with a step of the grid that ends at the unit reads, below, as a chain of
edges of the base whose start is the unit of the strict grid.

## Main definitions

* `FusionFieldTheory.CosliceTwo.closedBase`, `closedPinned`, `closedPinnedBase`: edges with both
  ends at the unit in the base, with the base pinned, and of the pins.
* `FusionFieldTheory.CosliceTwo.closedLevels`, `closedLevelsBase`: those whose strict edge of the
  base is the unit.
* `FusionFieldTheory.CosliceTwo.unitSteps`: steps of the grid with pinned ends.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels decalageFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

section PinBase

variable (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0})

/-- An invariant of the base pinned to the strict grids. -/
abbrev gridPinBase : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (𝟙 (gridValue Z rowsConstant E)) (strictValue Z E)

/-- A pinned invariant below in the base. -/
abbrev gridPinProj : pinnedValue Z E ⟶ gridPinBase Z E :=
  hoPullbackFunctor.map (projValue Z E) (𝟙 _) (𝟙 _) rfl
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The strict grids in the pinned base. -/
abbrev gridPinSection : colLevels.op ⋙ gridValue Z rowsConstant E ⟶ gridPinBase Z E :=
  hoPullbackFunctor.lift (a := strictValue Z E) (b := 𝟙 _) (f := 𝟙 (gridValue Z rowsConstant E))
    (g := strictValue Z E) ((Category.comp_id _).trans (Category.id_comp _).symm)

end PinBase

variable {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}

/-- A map of invariants of the pinned base. -/
abbrev gridPinBaseMap (τ : E ⟶ E') : gridPinBase Z E ⟶ gridPinBase Z E' :=
  hoPullbackFunctor.map (gridValueMap Z rowsConstant τ)
    (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ))
    (gridValueMap Z rowsConstant τ) ((Category.id_comp _).trans (Category.comp_id _).symm)
    (strictValue_naturality Z τ)

/-- The edges at the unit label in the base. -/
abbrev baseUnits : NUpleSimplicialSpace.{0} 2 :=
  gridValue Z rowsConstant (totalEval 0 ⦋1⦌)

/-- Edges of the base with both ends at the unit. -/
abbrev closedBase : NUpleSimplicialSpace.{0} 2 :=
  closedPoints (gridValueMap Z rowsConstant (edgeVertex 0))
    (gridValueMap Z rowsConstant (edgeVertex 1)) (gridValueMap Z rowsConstant gridPointUnit)

/-- The units as edges of the base. -/
def closedBaseUnit : baseUnits Z ⟶ closedBase Z :=
  closedPointsLift (gridValueMap Z rowsConstant (totalUnit ⦋1⦌))
    (gridValueMap Z rowsConstant (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
    (gridValueMap Z rowsConstant (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
    (by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
    (by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])

/-- Edges of the base at the strict grids with both ends at the unit. -/
abbrev closedStrict : NUpleSimplicialSpace.{0} 2 :=
  closedPoints (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant (edgeVertex 0)))
    (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant (edgeVertex 1)))
    (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant gridPointUnit))

/-- The units as edges of the base at the strict grids. -/
def closedStrictUnit : colLevels.op ⋙ baseUnits Z ⟶ closedStrict Z :=
  closedPointsLift
    (Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant (totalUnit ⦋1⦌)))
    (Functor.whiskerLeft colLevels.op
      (gridValueMap Z rowsConstant (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))))
    (Functor.whiskerLeft colLevels.op
      (gridValueMap Z rowsConstant (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))))
    (by rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex,
      Functor.whiskerLeft_comp, Functor.whiskerLeft_comp])
    (by rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex,
      Functor.whiskerLeft_comp, Functor.whiskerLeft_comp])

/-- Edges with the base pinned and both ends at the unit. -/
abbrev closedPinned : NUpleSimplicialSpace.{0} 2 :=
  closedPoints (pinnedMap Z (edgeVertex 0)) (pinnedMap Z (edgeVertex 1)) (pinnedMap Z gridPointUnit)

/-- Edges of the pinned base with both ends at the unit. -/
abbrev closedPinnedBase : NUpleSimplicialSpace.{0} 2 :=
  closedPoints (gridPinBaseMap Z (edgeVertex 0)) (gridPinBaseMap Z (edgeVertex 1))
    (gridPinBaseMap Z gridPointUnit)

/-- Pinned maps compose. -/
theorem pinnedMap_comp {E'' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    (τ : E ⟶ E') (σ : E' ⟶ E'') : pinnedMap Z (τ ≫ σ) = pinnedMap Z τ ≫ pinnedMap Z σ :=
  ((hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ (Functor.whiskerLeft_comp _ _ _).symm
      ((Functor.whiskerLeft_comp _ _ _).symm.trans
        (congrArg _ (Functor.whiskerLeft_comp _ _ _).symm))
      (Functor.whiskerLeft_comp _ _ _).symm)).symm

/-- A commutative square of invariants pins to one. -/
theorem pinnedMap_comp_congr {E₁ E₂ : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    {τ : E ⟶ E₁} {σ : E₁ ⟶ E₂} {τ' : E ⟶ E'} {σ' : E' ⟶ E₂} (h : τ ≫ σ = τ' ≫ σ') :
    pinnedMap Z τ ≫ pinnedMap Z σ = pinnedMap Z τ' ≫ pinnedMap Z σ' := by
  rw [← pinnedMap_comp, ← pinnedMap_comp]
  simp only [h]

/-- The pinned maps commute with the first projection. -/
theorem pinnedMap_fstNat (τ : E ⟶ E') :
    pinnedMap Z τ ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ gridValueMap Z decalageFunctor τ :=
  NatTrans.ext (funext fun q ↦ pinnedMap_fst Z τ q)

/-- The pinned maps commute with the strict grids below. -/
theorem pinnedMap_sndNat (τ : E ⟶ E') :
    pinnedMap Z τ ≫ hoPullbackFunctor.snd _ _ = hoPullbackFunctor.snd _ _ ≫
      Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ) :=
  NatTrans.ext (funext fun q ↦ hoPullback.map_snd _ _ _
    (NatTrans.congr_app (projValue_naturality Z τ) q)
    (NatTrans.congr_app (strictValue_naturality Z τ) q))

/-- The maps of the pinned base commute with the base. -/
theorem gridPinBaseMap_fst (τ : E ⟶ E') :
    gridPinBaseMap Z τ ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ gridValueMap Z rowsConstant τ :=
  NatTrans.ext (funext fun q ↦ hoPullback.map_fst _ _ _
    (NatTrans.congr_app ((Category.id_comp _).trans (Category.comp_id _).symm) q)
    (NatTrans.congr_app (strictValue_naturality Z τ) q))

/-- The maps of the pinned base commute with the strict grids. -/
theorem gridPinBaseMap_snd (τ : E ⟶ E') :
    gridPinBaseMap Z τ ≫ hoPullbackFunctor.snd _ _ = hoPullbackFunctor.snd _ _ ≫
      Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ) :=
  NatTrans.ext (funext fun q ↦ hoPullback.map_snd _ _ _
    (NatTrans.congr_app ((Category.id_comp _).trans (Category.comp_id _).symm) q)
    (NatTrans.congr_app (strictValue_naturality Z τ) q))

/-- Maps of the pinned base compose. -/
theorem gridPinBaseMap_comp {E'' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    (τ : E ⟶ E') (σ : E' ⟶ E'') :
    gridPinBaseMap Z (τ ≫ σ) = gridPinBaseMap Z τ ≫ gridPinBaseMap Z σ :=
  ((hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ (Functor.whiskerLeft_comp _ _ _).symm
      ((Functor.whiskerLeft_comp _ _ _).symm.trans
        (congrArg _ (Functor.whiskerLeft_comp _ _ _).symm))
      (Functor.whiskerLeft_comp _ _ _).symm)).symm

/-- A commutative square of invariants gives one of pinned bases. -/
theorem gridPinBaseMap_comp_congr {E₁ E₂ : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    {τ : E ⟶ E₁} {σ : E₁ ⟶ E₂} {τ' : E ⟶ E'} {σ' : E' ⟶ E₂} (h : τ ≫ σ = τ' ≫ σ') :
    gridPinBaseMap Z τ ≫ gridPinBaseMap Z σ = gridPinBaseMap Z τ' ≫ gridPinBaseMap Z σ' := by
  rw [← gridPinBaseMap_comp, ← gridPinBaseMap_comp]
  simp only [h]

/-- The maps of the pinned invariants commute with the pinned base. -/
theorem pinnedMap_gridPinProj (τ : E ⟶ E') :
    pinnedMap Z τ ≫ gridPinProj Z E' = gridPinProj Z E ≫ gridPinBaseMap Z τ := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullbackFunctor.map_congr _ _ (projValue_naturality Z τ).symm ?_ ?_ <;>
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The maps of invariants commute with the sections of the strict grids. -/
theorem gridPinSection_naturality (τ : E ⟶ E') :
    Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ) ≫ gridPinSection Z E' =
      gridPinSection Z E ≫ gridPinBaseMap Z τ := by
  refine Eq.trans ?_ (hoPullbackFunctor_lift_comp_map _ _ _ _ _ _ ?_
    (strictValue_naturality Z τ) (Category.id_comp _)).symm
  · exact NatTrans.ext (funext fun q ↦
      (hoPullback.comp_lift (NatTrans.congr_app
        ((Category.comp_id (strictValue Z E')).trans (Category.id_comp _).symm) q) _).trans
        (hoPullback.lift_congr _ rfl (Category.comp_id _)))
  · exact (Category.comp_id _).trans rfl

/-- A closed pinned edge in the undercategory. -/
abbrev closedPinnedFst : closedPinned Z ⟶ closedEdges Z :=
  closedPointsMap (hoPullbackFunctor.fst _ _) (hoPullbackFunctor.fst _ _)
    (hoPullbackFunctor.fst _ _) (pinnedMap_fstNat Z _) (pinnedMap_fstNat Z _)
    (pinnedMap_fstNat Z _)

/-- The strict edge of a closed pinned edge. -/
abbrev closedPinnedSnd : closedPinned Z ⟶ closedStrict Z :=
  closedPointsMap (hoPullbackFunctor.snd _ _) (hoPullbackFunctor.snd _ _) (hoPullbackFunctor.snd _ _)
    (pinnedMap_sndNat Z _) (pinnedMap_sndNat Z _) (pinnedMap_sndNat Z _)

/-- A closed pinned edge in the pinned base. -/
abbrev closedPinnedProj : closedPinned Z ⟶ closedPinnedBase Z :=
  closedPointsMap (gridPinProj Z _) (gridPinProj Z _) (gridPinProj Z _) (pinnedMap_gridPinProj Z _)
    (pinnedMap_gridPinProj Z _) (pinnedMap_gridPinProj Z _)

/-- A closed edge of the pinned base in the base. -/
abbrev closedPinnedBaseFst : closedPinnedBase Z ⟶ closedBase Z :=
  closedPointsMap (hoPullbackFunctor.fst _ _) (hoPullbackFunctor.fst _ _)
    (hoPullbackFunctor.fst _ _) (gridPinBaseMap_fst Z _) (gridPinBaseMap_fst Z _) (gridPinBaseMap_fst Z _)

/-- The strict edge of a closed edge of the pinned base. -/
abbrev closedPinnedBaseSnd : closedPinnedBase Z ⟶ closedStrict Z :=
  closedPointsMap (hoPullbackFunctor.snd _ _) (hoPullbackFunctor.snd _ _) (hoPullbackFunctor.snd _ _)
    (gridPinBaseMap_snd Z _) (gridPinBaseMap_snd Z _) (gridPinBaseMap_snd Z _)

/-- A closed edge in the base. -/
abbrev closedEdgesProj : closedEdges Z ⟶ closedBase Z :=
  closedPointsMap (projValue Z _) (projValue Z _) (projValue Z _)
    (projValue_naturality Z _).symm (projValue_naturality Z _).symm
    (projValue_naturality Z _).symm

/-- The pinned base of a pinned invariant lies over the base of the undercategory. -/
theorem gridPinProj_fst (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}) :
    gridPinProj Z E ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ ≫ projValue Z E :=
  NatTrans.ext (funext fun q ↦ hoPullback.map_fst _ _ _
    (NatTrans.congr_app (rfl : projValue Z E ≫ 𝟙 _ = projValue Z E ≫ 𝟙 _) q)
    (NatTrans.congr_app ((Category.comp_id (strictValue Z E)).trans (Category.id_comp _).symm) q))

/-- The strict grid of a pinned invariant is that of its pinned base. -/
theorem gridPinProj_snd (E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}) :
    gridPinProj Z E ≫ hoPullbackFunctor.snd _ _ = hoPullbackFunctor.snd _ _ :=
  NatTrans.ext (funext fun q ↦ (hoPullback.map_snd _ _ _
    (NatTrans.congr_app (rfl : projValue Z E ≫ 𝟙 _ = projValue Z E ≫ 𝟙 _) q)
    (NatTrans.congr_app ((Category.comp_id (strictValue Z E)).trans (Category.id_comp _).symm) q)).trans
      (Category.comp_id _))

/-- The strict edge is that of the pinned base. -/
theorem closedPinnedProj_snd :
    closedPinnedProj Z ≫ closedPinnedBaseSnd Z = closedPinnedSnd Z := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullbackFunctor.map_congr _ _ (gridPinProj_snd Z _) ?_ ?_) <;>
    rw [tensorHom_comp_tensorHom, gridPinProj_snd]

/-- The base of a closed pinned edge. -/
theorem closedPinnedProj_fst :
    closedPinnedProj Z ≫ closedPinnedBaseFst Z = closedPinnedFst Z ≫ closedEdgesProj Z := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullbackFunctor.map_congr _ _ (gridPinProj_fst Z _) ?_ ?_ <;>
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, gridPinProj_fst]

/-- **Closed edges of the levels**: closed pinned edges whose strict edge is the unit. -/
abbrev closedLevels : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (closedPinnedSnd Z) (closedStrictUnit Z)

/-- Closed edges of the base over the unit of the strict grid. -/
abbrev closedLevelsBase : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor (closedPinnedBaseSnd Z) (closedStrictUnit Z)

/-- A closed edge of the levels in the undercategory. -/
abbrev closedLevelsEdge : closedLevels Z ⟶ closedEdges Z :=
  hoPullbackFunctor.fst _ _ ≫ closedPinnedFst Z

/-- A closed edge of the levels in the base. -/
abbrev closedLevelsProj : closedLevels Z ⟶ closedLevelsBase Z :=
  hoPullbackFunctor.map (closedPinnedProj Z) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (closedPinnedProj_snd Z).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A closed edge of the base over the unit, in the base. -/
abbrev closedLevelsBaseEdge : closedLevelsBase Z ⟶ closedBase Z :=
  hoPullbackFunctor.fst _ _ ≫ closedPinnedBaseFst Z

/-- The base of a closed edge of the levels. -/
theorem closedLevelsProj_edge :
    closedLevelsProj Z ≫ closedLevelsBaseEdge Z = closedLevelsEdge Z ≫ closedEdgesProj Z := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (hoPullback.map_fst _ _ _ (NatTrans.congr_app
      ((Category.comp_id _).trans (closedPinnedProj_snd Z).symm) q)
      (NatTrans.congr_app ((Category.comp_id _).trans (Category.id_comp _).symm) q))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (NatTrans.congr_app (closedPinnedProj_fst Z) q)).trans (Category.assoc _ _ _).symm)

/-- The edges of the base at the strict grids, pinned. -/
abbrev closedBaseSection : closedStrict Z ⟶ closedPinnedBase Z :=
  closedPointsMap (gridPinSection Z _) (gridPinSection Z _) (gridPinSection Z _) (gridPinSection_naturality Z _)
    (gridPinSection_naturality Z _) (gridPinSection_naturality Z _)

/-- The section lies over the strict grids. -/
theorem closedBaseSection_snd : closedBaseSection Z ≫ closedPinnedBaseSnd Z = 𝟙 _ := by
  have h : ∀ E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0},
      gridPinSection Z E ≫ hoPullbackFunctor.snd _ _ = 𝟙 _ := fun E ↦
    NatTrans.ext (funext fun q ↦ hoPullback.lift_snd (NatTrans.congr_app
      ((Category.comp_id (strictValue Z E)).trans (Category.id_comp _).symm) q))
  let L {E E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}} (τ : E ⟶ E') :=
    Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant τ)
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    ((hoPullbackFunctor.map_congr
      (f := lift (L (edgeVertex 0)) (L (edgeVertex 1))) (g := L gridPointUnit ⊗ₘ L gridPointUnit)
      _ _ (a' := 𝟙 _) (b' := 𝟙 _) (c' := 𝟙 _)
      (h _) ?_ ?_).trans ?_)
  · rw [tensorHom_comp_tensorHom, h, id_tensorHom_id]
  · rw [tensorHom_comp_tensorHom, h, id_tensorHom_id]
  · exact NatTrans.ext (funext fun q ↦ hoPullback.map_id _ _)

/-- **The unit of the strict grid as a closed edge of the base over it.** -/
abbrev strictUnit : colLevels.op ⋙ baseUnits Z ⟶ closedLevelsBase Z :=
  hoPullbackFunctor.lift (a := closedStrictUnit Z ≫
      closedBaseSection Z) (b := 𝟙 _)
    (f := closedPinnedBaseSnd Z) (g := closedStrictUnit Z)
    (by rw [Category.assoc, closedBaseSection_snd, Category.comp_id, Category.id_comp])

/-- Units of closed edges lie over units of the base. -/
theorem lineUnit_proj :
    lineUnit Z ≫ closedEdgesProj Z = projValue Z (totalEval 0 ⦋1⦌) ≫ closedBaseUnit Z :=
  closedPointsLift_map
    (k₀ := by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
    (k₁ := by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
    (k₀' := by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
    (k₁' := by rw [← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
    (projValue Z _) (projValue Z _) (projValue Z _) (projValue_naturality Z _).symm
    (projValue_naturality Z _).symm (projValue_naturality Z _).symm _
    (projValue_naturality Z _).symm (projValue_naturality Z _).symm
    (projValue_naturality Z _).symm

/-- The edges at the unit label with the base pinned, as closed edges. -/
def pinnedLineUnit : pinnedValue Z (totalEval 0 ⦋1⦌) ⟶ closedPinned Z :=
  closedPointsLift (pinnedMap Z (totalUnit ⦋1⦌))
    (pinnedMap Z (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
    (pinnedMap Z (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
    (pinnedMap_comp_congr Z (totalUnit_line_edgeVertex 0))
    (pinnedMap_comp_congr Z (totalUnit_line_edgeVertex 1))

/-- Steps of closed edges from an edge of the levels to the unit. -/
abbrev liftSteps : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  unitSteps (X := closedEdges Z) (Functor.whiskerLeft (gridLine ⦋0⦌) (closedLevelsEdge Z))
    (Functor.whiskerLeft (gridLine ⦋0⦌) (lineUnit Z))

/-- Steps of edges of the base from the pinned unit to the unit. -/
abbrev baseSteps : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  unitSteps (X := closedBase Z) (Functor.whiskerLeft (gridLine ⦋0⦌) (closedLevelsBaseEdge Z))
    (Functor.whiskerLeft (gridLine ⦋0⦌) (closedBaseUnit Z))

/-- **Steps to the unit, below.** -/
abbrev liftStepsProj : liftSteps Z ⟶ baseSteps Z :=
  unitStepsMap (closedEdgesProj Z) (Functor.whiskerLeft _ (closedLevelsProj Z))
    (Functor.whiskerLeft _ (projValue Z (totalEval 0 ⦋1⦌)))
    (congrArg (Functor.whiskerLeft _) (closedLevelsProj_edge Z).symm)
    (congrArg (Functor.whiskerLeft _) (lineUnit_proj Z))

/-- The strict unit in the base, along the grids. -/
abbrev strictBaseUnit : colLevels.op ⋙ baseUnits Z ⟶ closedBase Z :=
  strictUnit Z ≫ closedLevelsBaseEdge Z

/-- **Steps of edges of the base from the strict unit to the unit.** -/
abbrev strictSteps : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  unitSteps (X := closedBase Z) (Functor.whiskerLeft (gridLine ⦋0⦌) (strictBaseUnit Z))
    (Functor.whiskerLeft (gridLine ⦋0⦌) (closedBaseUnit Z))

/-- Steps from the strict unit start at the unit over it. -/
abbrev strictStepsMap : strictSteps Z ⟶ baseSteps Z :=
  unitStepsMap (𝟙 _) (Functor.whiskerLeft _ (strictUnit Z)) (𝟙 _)
    ((Category.comp_id _).trans (Functor.whiskerLeft_comp _ _ _))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end FusionFieldTheory.CosliceTwo
