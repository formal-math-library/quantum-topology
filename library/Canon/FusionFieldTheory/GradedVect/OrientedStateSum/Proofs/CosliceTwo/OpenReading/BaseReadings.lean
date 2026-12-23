/-
The rows of the base family read at the units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedReadings

/-!
# The rows of the base family at the units

The closed edges of the rows of the first two directions go to the closed edges of the base
family by the units and to the pinned edges by their degenerations in the top direction.  A map
out of the closed edges of the base family which extends the latter reads the projection of the
closed edges of the levels as their rows at the units: **the comparison of the corners with the
base.**

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.baseClosedUnit`, `baseClosedPins`: the units and the pins.
* `FusionFieldTheory.CosliceTwo.sameClass_closedEdgePins_baseReading`: **the comparison.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels colCollapse lineFunctor lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- A move of the number of steps, on the rows of the first two directions. -/
abbrev baseRowsMove {n n' : SimplexCategory} (f : n ⟶ n') : baseRows Z m n' ⟶ baseRows Z m n :=
  Functor.whiskerLeft (lastEntry.op ⋙ rowsAt (firstTwo.obj Z) ⋙
    (evaluation SegalGamma (NUpleSimplicialSpace.{0} 1)).obj (m : SegalGamma))
    ((evaluation _ _).map (lineFunctor.map f).op)

/-- The unit label on the rows of the first two directions. -/
abbrev baseRowsLabel (n : SimplexCategory) : baseRows Z 0 n ⟶ baseRows Z 1 n :=
  Functor.whiskerLeft (lastEntry.op ⋙ rowsAt (firstTwo.obj Z))
    (Functor.whiskerRight ((evaluation SegalGamma (NUpleSimplicialSpace.{0} 1)).map
      (SegalGamma.unitHom (1 : ℕ))) ((evaluation _ _).obj (op (lineFunctor.obj n))))

/-- The closed edges of the rows of the first two directions. -/
abbrev baseClosedRows : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  closedPoints (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) (baseRowsLabel Z ⦋0⦌)

/-- The rows of the strict grids evaluated at the heights. -/
def gridRowsEval (n : SimplexCategory) :
    colLevels.op ⋙ placeRows Z m (pairIndex n ⦋0⦌) ⟶ baseRows Z m n where
  app q := (((gridEval Z).app q).app (m : SegalGamma)).app (op (lineFunctor.obj n))
  naturality _ _ u := NatTrans.congr_app (NatTrans.congr_app ((gridEval Z).naturality u)
    (m : SegalGamma)) (op (lineFunctor.obj n))

/-- The evaluation moves with the ends. -/
theorem gridRowsEval_rowCellEnd (e : Fin 2) :
    Functor.whiskerLeft colLevels.op (rowCellEnd Z m e) ≫ gridRowsEval Z m ⦋0⦌ =
      gridRowsEval Z m ⦋1⦌ ≫ baseRowsMove Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine Eq.trans ?_ ((((gridEval Z).app q).app (m : SegalGamma)).naturality
    (lineFunctor.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op)
  refine congrArg (· ≫ _) ?_
  exact congrArg (((gridPower Z).obj (colLevels.op.obj q)).obj (m : SegalGamma)).map
    (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- The evaluation is natural in the label. -/
theorem gridRowsEval_rowLabel :
    Functor.whiskerLeft colLevels.op (rowLabel Z (pairIndex ⦋0⦌ ⦋0⦌)) ≫ gridRowsEval Z 1 ⦋0⦌ =
      gridRowsEval Z 0 ⦋0⦌ ≫ baseRowsLabel Z ⦋0⦌ :=
  NatTrans.ext (funext fun q ↦ NatTrans.congr_app
    (((gridEval Z).app q).naturality (SegalGamma.unitHom (1 : ℕ))) (op (lineFunctor.obj ⦋0⦌)))

/-- The units of the rows move with the ends. -/
theorem baseRowsUnit_move (e : Fin 2) :
    baseRowsMove Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) ≫ baseRowsUnit Z m ⦋0⦌ =
      baseRowsUnit Z m ⦋1⦌ ≫ familyEnd (baseFamily (firstTwo.obj Z)) m e := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (((Codiagonal.baseUnit ((rowsAt (firstTwo.obj Z)).obj (lastEntry.op.obj q))).app
    (m : SegalGamma)).naturality (lineFunctor.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.comp_id _).symm.trans ((NatTrans.congr_app (NatTrans.congr_app
    ((baseRelabel (firstTwo.obj Z)).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)
      (m : SegalGamma)) q).trans (Category.id_comp _)))

/-- The units of the rows are natural in the label. -/
theorem baseRowsUnit_label :
    baseRowsLabel Z ⦋0⦌ ≫ baseRowsUnit Z 1 ⦋0⦌ =
      baseRowsUnit Z 0 ⦋0⦌ ≫ familyLabel (baseFamily (firstTwo.obj Z)) ⦋0⦌ := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (NatTrans.congr_app ((Codiagonal.baseUnit ((rowsAt (firstTwo.obj Z)).obj
    (lastEntry.op.obj q))).naturality (SegalGamma.unitHom (1 : ℕ)))
      (op (lineFunctor.obj ⦋0⦌))).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.comp_id _).symm.trans ((NatTrans.congr_app
    (((baseRelabel (firstTwo.obj Z)).app (op ⦋0⦌)).naturality (SegalGamma.unitHom (1 : ℕ)))
      q).trans (Category.id_comp _)))

/-- **The units of the closed rows.** -/
def baseClosedUnit : baseClosedRows Z ⟶ familyEdges (baseFamily (firstTwo.obj Z)) :=
  closedPointsMap (baseRowsUnit Z 1 ⦋1⦌) (baseRowsUnit Z 1 ⦋0⦌) (baseRowsUnit Z 0 ⦋0⦌)
    (baseRowsUnit_move Z 1 0) (baseRowsUnit_move Z 1 1) (baseRowsUnit_label Z)

/-- The closed strict rows evaluated at the heights. -/
def gridClosedEval : strictClosedRows Z ⟶ baseClosedRows Z :=
  closedPointsMap (gridRowsEval Z 1 ⦋1⦌) (gridRowsEval Z 1 ⦋0⦌) (gridRowsEval Z 0 ⦋0⦌)
    (gridRowsEval_rowCellEnd Z 1 0) (gridRowsEval_rowCellEnd Z 1 1) (gridRowsEval_rowLabel Z)

/-- The units of the strict rows in the base family are those of the rows. -/
theorem strictRowsUnit_baseLevelsMap (n : SimplexCategory) :
    strictRowsUnit Z m n ≫ ((baseLevelsMap Z).app (op n)).app (m : SegalGamma) =
      gridRowsEval Z m n ≫ baseRowsUnit Z m n :=
  NatTrans.ext (funext fun q ↦ (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (NatTrans.congr_app (NatTrans.congr_app (baseUnitTrans.naturality ((gridEval Z).app q))
      (m : SegalGamma)) (op (lineFunctor.obj n))).symm)

/-- The units of the closed strict rows in the base family are those of the closed rows. -/
theorem strictClosedUnit_baseLevelsMap :
    strictClosedUnit Z ≫ familyEdgesMap (baseLevelsMap Z) =
      gridClosedEval Z ≫ baseClosedUnit Z := by
  dsimp only [strictClosedUnit, gridClosedEval, baseClosedUnit, familyEdgesMap, closedPointsMap]
  rw [hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  refine hoPullbackFunctor.map_congr _ _ (strictRowsUnit_baseLevelsMap Z 1 ⦋1⦌) ?_ ?_
  all_goals rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, strictRowsUnit_baseLevelsMap]

/-- The degenerations of the evaluated edges are the cells of the rows. -/
theorem gridRowsEval_edgeValue :
    gridRowsEval Z m ⦋1⦌ ≫ baseRowsValue Z m ⦋1⦌ =
      Functor.whiskerRight (NatTrans.op colCollapse) _ ≫ edgeRowValue Z m := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine Eq.trans ?_ ((edgeRowValue Z m).naturality (colCollapse.app q.unop).op).symm
  refine (congrArg (· ≫ _) (rowEval_colLevels Z q (m : SegalGamma)
    (op (lineFunctor.obj ⦋1⦌))).symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Z.map_comp _ _).symm.trans (congrArg Z.map (Prod.ext (Category.comp_id _)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The degenerations of the evaluated objects are the vertices of the rows. -/
theorem gridRowsEval_pointValue :
    gridRowsEval Z m ⦋0⦌ ≫ baseRowsValue Z m ⦋0⦌ =
      Functor.whiskerRight (NatTrans.op colCollapse) _ ≫ pointTail Z m := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let a : (Fin 1 → SimplexCategory)ᵒᵖ := op (lineFunctor.obj ⦋0⦌)
  refine Eq.trans ?_ ((pointTail Z m).naturality (colCollapse.app q.unop).op).symm
  refine (congrArg (· ≫ _) (rowEval_colLevels Z q (m : SegalGamma) a).symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
  · refine Eq.trans ?_ (map_gridCellValue Z m (𝟙 _ ≫ Codiagonal.rowCollapse.app
      (sidePlace ⦋0⦌)) _ _).symm
    exact congrArg₂ (gridCellValue Z m)
      (funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _)
      (funext fun i ↦ by fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  · refine (Z.map_comp _ _).symm.trans (congrArg Z.map (Prod.ext (Category.comp_id _)
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable {Z} {m} {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z 1 ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌)

/-- The degenerations of the rows are natural in the label. -/
theorem baseRowsValue_label :
    baseRowsLabel Z ⦋0⦌ ≫ baseRowsValue Z 1 ⦋0⦌ =
      baseRowsValue Z 0 ⦋0⦌ ≫ stepsUnit Z 1 ⦋0⦌ := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  have h := uncurry_firstTwo_map Z (rowEntries.map
    (X := (lastEntry.op.obj q, (((0 : ℕ) : SegalGamma), op (lineFunctor.obj ⦋0⦌))))
    (Y := (lastEntry.op.obj q, (((1 : ℕ) : SegalGamma), op (lineFunctor.obj ⦋0⦌))))
    (𝟙 _, (SegalGamma.unitHom (1 : ℕ), 𝟙 _)))
  refine Eq.trans (congrArg (· ≫ _) h) ?_
  refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
  refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The degenerations of the rows move with the ends. -/
theorem baseRowsValue_ends :
    baseRowsValue Z 1 ⦋1⦌ ≫ stepEnds Z 1 =
      lift (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ baseRowsValue Z 1 ⦋0⦌)
        (baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ baseRowsValue Z 1 ⦋0⦌) := by
  rw [stepEnds, CartesianMonoidalCategory.comp_lift]
  have h : ∀ e : Fin 2, baseRowsValue Z 1 ⦋1⦌ ≫ endCells Z 1 e =
      baseRowsMove Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) ≫ baseRowsValue Z 1 ⦋0⦌ := fun e ↦ by
    refine NatTrans.ext (funext fun q ↦ ?_)
    refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) ((Z.map_comp _ _).trans
      (congrArg (· ≫ _) (uncurry_firstTwo_map Z (rowEntries.map
        (X := (lastEntry.op.obj q, (((1 : ℕ) : SegalGamma), op (lineFunctor.obj ⦋1⦌))))
        (Y := (lastEntry.op.obj q, (((1 : ℕ) : SegalGamma), op (lineFunctor.obj ⦋0⦌))))
        (𝟙 _, (𝟙 _, (lineFunctor.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op)))).symm)))
    refine Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  rw [h, h]

/-- **The closed rows, degenerated and pinned.** -/
def baseClosedPins : baseClosedRows Z ⟶ closedPins k :=
  hoPullbackFunctor.map (baseRowsValue Z 1 ⦋1⦌ ≫ resolve (stepEnds Z 1))
    ((baseRowsValue Z 0 ⦋0⦌ ≫ j₀) ⊗ₘ (baseRowsValue Z 0 ⦋0⦌ ≫ j₀))
    (baseRowsValue Z 1 ⦋0⦌ ⊗ₘ baseRowsValue Z 1 ⦋0⦌)
    (by rw [CartesianMonoidalCategory.lift_map, Category.assoc, resolve_image, baseRowsValue_ends])
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, hj,
      baseRowsValue_label])

/-- **On the strict rows the degenerations are the cells of the rows.** -/
theorem gridClosedEval_baseClosedPins
    (he : edgeRowValue Z 1 ≫ stepEnds Z 1 =
      lift (rowCellEnd Z 1 0 ≫ pointTail Z 1) (rowCellEnd Z 1 1 ≫ pointTail Z 1)) :
    gridClosedEval Z ≫ baseClosedPins hj = collapseRows Z ≫ rowPins hj he := by
  rw [gridClosedEval, baseClosedPins, collapseRows, rowPins, closedPointsMap, closedPointsMap,
    hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  refine hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_
  · rw [← Category.assoc, gridRowsEval_edgeValue, Category.assoc]
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc,
      gridRowsEval_pointValue, Category.assoc]
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, gridRowsEval_pointValue]

section Reading

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ in
/-- The closed rows are weakly equivalent to the closed edges of the base family. -/
theorem isWeakEquivalence_baseClosedUnit (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((baseClosedUnit Z).app q) := by
  have hC : CobordismLow.Local.IsTarget (firstTwo.obj Z) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  have hB := isSymmetricMonoidal_rowsAt hC (lastEntry.op.obj q)
  have hw : ∀ (r : ℕ) (n : SimplexCategory), IsWeakEquivalence ((baseRowsUnit Z r n).app q) :=
    fun r n ↦ Codiagonal.isWeakEquivalence_baseUnit hB _ _
  have hR : ∀ (r : ℕ) (n : SimplexCategory), SSet.KanComplex ((baseRows Z r n).obj q) :=
    fun r n ↦ Codiagonal.kanComplex_of_isSymmetricMonoidal hB _ _
  have hF : ∀ (r : ℕ) (n : SimplexCategory), SSet.KanComplex
      ((((baseFamily (firstTwo.obj Z)).obj (op n)).obj (r : SegalGamma)).obj q) := fun r n ↦
    Codiagonal.kanComplex_obj (Codiagonal.isTarget_constantColumns hB) _
  have := hR 1 ⦋1⦌
  have := hR 1 ⦋0⦌
  have := hR 0 ⦋0⦌
  have := hF 1 ⦋1⦌
  have := hF 1 ⦋0⦌
  have := hF 0 ⦋0⦌
  exact isWeakEquivalence_closedPointsMap _ _ _ (baseRowsUnit_move Z 1 0) (baseRowsUnit_move Z 1 1)
    (baseRowsUnit_label Z) q (hw 1 ⦋1⦌) (hw 1 ⦋0⦌) (hw 0 ⦋0⦌)

variable (hK : Canon.IsInjectivelyFibrant K)

include hZ hZ' hK in
/-- **Readings of the closed edges of the base family at the units exist.** -/
theorem exists_baseClosedReading :
    ∃ g : familyEdges (baseFamily (firstTwo.obj Z)) ⟶ closedPins k,
      SameClass (baseClosedUnit Z ≫ g) (baseClosedPins hj) := by
  have hw := Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_baseClosedUnit hZ q))
    (isInjectivelyFibrant_closedPins k hZ' hK)
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (Canon.mapSpace.ofHom (baseClosedPins hj)))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨g, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hc
  exact ⟨g, hc⟩

variable {ρ₀ : rowsValue Z 0 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 0 ⦋0⦌}
  {ρ : rowsValue Z 1 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 1 ⦋0⦌}
  {Q : rowsValue Z 1 ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z 1 ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z 1 e ≫ ρ)
  {σ : rowsValue Z 1 ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z 1)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z 1 0 ≫ ρ) (horEndRows Z 1 1 ≫ ρ))
  {τ₀ : resolved (resolvedImage (stepEnds Z 1)) ⟶ resolved (stepEnds Z 1)}
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z 1) = resolvedImage _)
  (hlabel : familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail ρ = baseTail ρ₀ ≫ stepsUnit Z 1 ⦋0⦌)
  (hρ : toRowsValue Z 1 ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z 1)
  (hρ₀ : toRowsValue Z 0 ⦋0⦌ ⦋0⦌ ≫ ρ₀ = pointTail Z 0)
  (hQ' : toRowsValue Z 1 ⦋0⦌ ⦋1⦌ ≫ Q =
    rowsVertex Z 1 (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _)
  (hσ : toRowsValue Z 1 ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z 1 ≫ resolve (stepEnds Z 1))
  (hτ₀ : resolve (resolvedImage (stepEnds Z 1)) ≫ τ₀ = 𝟙 _)

include hZ hZ' hK hρ hρ₀ hQ' hσ hτ₀ in
/-- **The corners are the base at the units**: a reading of the closed edges of the base family
which extends the degenerations of the rows reads the projection of the closed edges of the
levels as their rows, with both ends pinned. -/
theorem sameClass_closedEdgePins_baseReading
    {g : familyEdges (baseFamily (firstTwo.obj Z)) ⟶ closedPins k}
    (hg : SameClass (baseClosedUnit Z ≫ g) (baseClosedPins hj)) :
    SameClass
      (closedEdgePins (levelsEnd Z 1 0) (levelsEnd Z 1 1) (levelsPins_spec hj hlabel) ≫
        overPins (resolvedImage (stepEnds Z 1)) (k ⊗ₘ k) (levelsRowValue hQ hσ' τ₀)
          (levelsRowValue_image hQ hσ' hτ₀'))
      (familyEdgesMap (levelsBase Z) ≫ g) := by
  refine sameClass_closedEdgePins_levelsBase hZ hZ' hQ hσ' hτ₀' hK hj hlabel hρ hρ₀ hQ' hσ hτ₀ ?_
  rw [← gridClosedEval_baseClosedPins hj, ← Category.assoc (strictClosedUnit Z),
    strictClosedUnit_baseLevelsMap, Category.assoc]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left (gridClosedEval Z) hg

end Reading

end FusionFieldTheory.CosliceTwo
