/-
The edge of the strict base read in the base family of the first two directions.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.SquareCells

/-!
# The corners of the levels in the base family

The rows of the target at each height go to the base family by the units, a levelwise weak
equivalence, so a map out of the base family which extends the degeneracy in the top direction
reads the projection of the levels as the edge of the strict base does.

## Main results

* `FusionFieldTheory.CosliceTwo.sameClass_strictEdge_levelsBase`: **the edge of the strict base is
  the projection of the levels.**
* `FusionFieldTheory.CosliceTwo.exists_baseReading`: readings of the base family.
* `FusionFieldTheory.CosliceTwo.sameClass_corner_levelsBase`: **the corners forget.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colLevels colCollapse pairIndex pairHom lineFunctor lastEntry)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The rows of the first two directions with a given number of steps, over the grids. -/
abbrev baseRows (n : SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  lastEntry.op ⋙ rowsAt (firstTwo.obj Z) ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (evaluation _ _).obj (op (lineFunctor.obj n))

/-- Their units in the base family. -/
def baseRowsUnit (n : SimplexCategory) : baseRows Z m n ⟶
    ((baseFamily (firstTwo.obj Z)).obj (op n)).obj (m : SegalGamma) where
  app q := ((Codiagonal.baseUnit ((rowsAt (firstTwo.obj Z)).obj (lastEntry.op.obj q))).app
    (m : SegalGamma)).app (op (lineFunctor.obj n))
  naturality q q' u := by
    have h₁ := NatTrans.congr_app (NatTrans.congr_app (baseUnitTrans.naturality
      ((rowsAt (firstTwo.obj Z)).map (lastEntry.op.map u))) (m : SegalGamma))
        (op (lineFunctor.obj n))
    have h₂ := (((baseRelabel (firstTwo.obj Z)).app (op n)).app (m : SegalGamma)).naturality u
    exact h₁.trans (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
      (h₂.trans (Category.id_comp _))))

/-- A row at a height, over all grids above it. -/
def baseRowsPlace (n : SimplexCategory) (q : Fin 2 → SimplexCategory) :
    (stepPlace n).obj q ⟶ evalPlace q (lineFunctor.obj n) := fun i ↦ match i with
  | 0 => 𝟙 n
  | 1 => 𝟙 (q 1)
  | 2 => SimplexCategory.const (q 0) ⦋0⦌ 0

/-- The rows degenerated in the top direction, as cells of the target. -/
def baseRowsValue (n : SimplexCategory) : baseRows Z m n ⟶ stepCells Z m n where
  app q := Z.map (placeMap m (baseRowsPlace n q.unop))
  naturality q q' u := by
    refine Eq.trans (congrArg (· ≫ _) (uncurry_firstTwo_map Z (rowEntries.map
      (X := (lastEntry.op.obj q, ((m : SegalGamma), op (lineFunctor.obj n))))
      (Y := (lastEntry.op.obj q', ((m : SegalGamma), op (lineFunctor.obj n))))
      (lastEntry.op.map u, 𝟙 _)))) ?_
    refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    · exact (Category.comp_id _).trans
        ((HigherCat.Bridge.toCanonGamma.map_id _).trans (Category.id_comp _).symm)
    · fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The rows of the strict grids of one length in the totals of the bases. -/
def strictRowsUnit (n : SimplexCategory) :
    colLevels.op ⋙ gridPower Z ⋙ rowsConstant ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
        (evaluation _ _).obj (op (pairIndex n ⦋0⦌)) ⟶
      ((baseLevels Z).obj (op n)).obj (m : SegalGamma) where
  app q := ((Codiagonal.baseUnit (Codiagonal.rowCells ((gridPower Z).obj (colLevels.op.obj q)))).app
      (m : SegalGamma)).app (op (lineFunctor.obj n))
  naturality _ _ u := NatTrans.congr_app (NatTrans.congr_app (baseUnitTrans.naturality
    (Codiagonal.rowCellsFunctor.map ((gridPower Z).map (colLevels.op.map u)))) (m : SegalGamma))
      (op (lineFunctor.obj n))

/-- The totals over the strict grids in the base family. -/
def baseLevelsEval : ((baseLevels Z).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶
    ((baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌)).obj (m : SegalGamma) :=
  (((flipFunctor _ _ _).map (byLength.map (baseEval Z)) ≫ baseRelabel (firstTwo.obj Z)).app
    (op ⦋1⦌)).app (m : SegalGamma)

/-- The units of the strict grids, in the levels of the horizontal edges, are those of the rows. -/
theorem strictRowsUnit_baseEdgeMap :
    strictRowsUnit Z m ⦋1⦌ ≫ baseEdgeMap Z m =
      Functor.whiskerLeft colLevels.op (toEdgeBases Z m) := by
  refine NatTrans.ext (funext fun q ↦ (Category.assoc _ _ _).trans ?_)
  let B := Codiagonal.rowCells ((gridPower Z).obj (colLevels.op.obj q))
  refine (congrArg (_ ≫ ·) (Codiagonal.ofSquares_restrict (Codiagonal.constantColumns B) m
    (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (Codiagonal.isBelow_const_zero _ _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (Eq.trans ((B.obj (m : SegalGamma)).map_comp _ _).symm ?_).trans ((B.obj _).map_id _)
  exact congrArg (B.obj (m : SegalGamma)).map (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i; exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

variable {Z} {m}
  {β : ((baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ stepCells Z m ⦋1⦌}

/-- A reading of the base family reads the totals of the strict grids as their rows. -/
theorem strictRowsUnit_baseLevelsEval (hβ : baseRowsUnit Z m ⦋1⦌ ≫ β = baseRowsValue Z m ⦋1⦌)
    {ρ : edgeBases Z m ⟶ stepCells Z m ⦋1⦌} (hρ : toEdgeBases Z m ≫ ρ = edgeRowValue Z m) :
    strictRowsUnit Z m ⦋1⦌ ≫ baseLevelsEval Z m ≫ β =
      strictRowsUnit Z m ⦋1⦌ ≫ baseEdgeMap Z m ≫ strictValue Z (levelEval m ⦋1⦌ ⦋0⦌) ≫ ρ := by
  rw [← Category.assoc (strictRowsUnit Z m ⦋1⦌) (baseEdgeMap Z m), strictRowsUnit_baseEdgeMap]
  refine NatTrans.ext (funext fun q ↦ ?_)
  let a : (Fin 1 → SimplexCategory)ᵒᵖ := op (lineFunctor.obj ⦋1⦌)
  have hu : (strictRowsUnit Z m ⦋1⦌).app q ≫ (baseLevelsEval Z m).app q =
      (((gridEval Z).app q).app (m : SegalGamma)).app a ≫ (baseRowsUnit Z m ⦋1⦌).app q :=
    (congrArg (_ ≫ ·) (Category.comp_id _)).trans (NatTrans.congr_app (NatTrans.congr_app
      (baseUnitTrans.naturality ((gridEval Z).app q)) (m : SegalGamma)) a).symm
  have hr : (colCollapse.app q.unop).op = (NatTrans.op colCollapse).app q := rfl
  have hc : (toEdgeBases Z m).app (colLevels.op.obj q) ≫
      (strictValue Z (levelEval m ⦋1⦌ ⦋0⦌)).app q =
      (edgeRows Z m).map (colCollapse.app q.unop).op ≫ (toEdgeBases Z m).app q :=
    ((toEdgeBases Z m).naturality (colCollapse.app q.unop).op).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app hβ q)).trans ?_)))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ ρ.app q) hc).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (NatTrans.congr_app hρ q)).symm
  refine Eq.trans ?_ ((edgeRowValue Z m).naturality (colCollapse.app q.unop).op).symm
  refine (congrArg (· ≫ _) (rowEval_colLevels Z q (m : SegalGamma) a).symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Z.map_comp _ _).symm.trans (congrArg Z.map (Prod.ext (Category.comp_id _)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- **The edge of the strict base is the projection of the levels to the base family**, for every
reading of the base family which extends the degeneracy of the rows. -/
theorem sameClass_strictEdge_levelsBase (hβ : baseRowsUnit Z m ⦋1⦌ ≫ β = baseRowsValue Z m ⦋1⦌)
    {ρ : edgeBases Z m ⟶ stepCells Z m ⦋1⦌} (hρ : toEdgeBases Z m ≫ ρ = edgeRowValue Z m) :
    SameClass (strictEdge Z m ≫ ρ)
      (((levelsBase Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ β) := by
  have hY := isInjectivelyFibrant_stepCells m hZ' ⦋1⦌
  have h : SameClass (baseEdgeMap Z m ≫ strictValue Z (levelEval m ⦋1⦌ ⦋0⦌) ≫ ρ)
      (baseLevelsEval Z m ≫ β) :=
    sameClass_of_precomp hY (i := strictRowsUnit Z m ⦋1⦌)
      (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (Codiagonal.isWeakEquivalence_baseUnit
        (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' (colLevels.op.obj q))) _ _))
      (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
        (strictRowsUnit_baseLevelsEval hβ hρ).symm)
  have e : ((levelsBase Z).app (op ⦋1⦌)).app (m : SegalGamma) =
      ((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ baseLevelsEval Z m :=
    NatTrans.congr_app (NatTrans.congr_app (levelsBase_eq Z) (op ⦋1⦌)) (m : SegalGamma)
  rw [e, strictEdge, Category.assoc, Category.assoc]
  simpa only [Category.assoc] using Canon.mapSpace.π₀_mk_ofHom_comp_left
    (((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma)) h

variable (m)

include hZ hZ' in
/-- Readings of the base family exist. -/
theorem exists_baseReading :
    ∃ β : ((baseFamily (firstTwo.obj Z)).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ stepCells Z m ⦋1⦌,
      baseRowsUnit Z m ⦋1⦌ ≫ β = baseRowsValue Z m ⦋1⦌ := by
  have hC : CobordismLow.Local.IsTarget (firstTwo.obj Z) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  have : ∀ q, Mono ((baseRowsUnit Z m ⦋1⦌).app q) := fun q ↦
    mono_baseUnit_app ((rowsAt (firstTwo.obj Z)).obj (lastEntry.op.obj q)) m ⦋1⦌
  exact isInjectivelyFibrant_stepCells m hZ' ⦋1⦌ _ (NatTrans.mono_of_mono_app _)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (Codiagonal.isWeakEquivalence_baseUnit
      (isSymmetricMonoidal_rowsAt hC _) _ _)) _

/-- Readings of the edges of the bases exist. -/
theorem exists_edgeReading (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ ρ : edgeBases Z m ⟶ stepCells Z m ⦋1⦌, toEdgeBases Z m ≫ ρ = edgeRowValue Z m := by
  have : ∀ q, Mono ((toEdgeBases Z m).app q) := fun q ↦
    Codiagonal.mono_toLevels_app (rowsConstant.obj ((gridPower Z).obj q)) m (op edgeShape)
  exact isInjectivelyFibrant_stepCells m hZ' ⦋1⦌ _ (NatTrans.mono_of_mono_app _)
    (fun q ↦ (Bridge.isWeakEquivalence_iff _).2
      (Codiagonal.isWeakEquivalence_toLevels (rowsConstant.obj ((gridPower Z).obj q)) m
        (op edgeShape))) _

variable {m}

include hZ hZ' in
/-- **The corners forget**: on the arrows whose first end is joined to a point with degenerate
value, a value read at the corners is a reading of the projection of the levels to the base. -/
theorem sameClass_corner_levelsBase {φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌}
    (hφ : toGridModel Z m (sidePlace ⦋0⦌) ≫ φ = pointValue Z m)
    (hβ : baseRowsUnit Z m ⦋1⦌ ≫ β = baseRowsValue Z m ⦋1⦌)
    {Φ : levelsModel Z m ⦋0⦌ ⟶ stepCells Z m ⦋1⦌}
    (hΦ : Codiagonal.toLevels ((levels Z).obj (op ⦋0⦌)) m ≫ Φ =
      (((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m) ≫ φ)
    {C R : levelsModel Z m ⦋1⦌ ⟶ stepCells Z m ⦋1⦌}
    (hC : SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C) (arrowCorner Z m ≫ φ))
    (hR : SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ R)
      (((levelsBase Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ β))
    {x : ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    {u : ((stepCells Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
    (hx : SSet.π₀.mk ((Φ.app _).app (op ⦋0⦌) x) = SSet.π₀.mk
      (((stepMove Z m (SimplexCategory.σ (0 : Fin 1))).app _).app (op ⦋0⦌) u)) :
    SameClass (endsArrow Z m x ≫ C) (endsArrow Z m x ≫ R) := by
  obtain ⟨ρ, hρ⟩ := exists_edgeReading m hZ'
  exact sameClass_corner_forget hZ hZ' hφ hρ hΦ hC
    (hR.trans (sameClass_strictEdge_levelsBase hZ hZ' hβ hρ).symm) hx

end FusionFieldTheory.CosliceTwo
