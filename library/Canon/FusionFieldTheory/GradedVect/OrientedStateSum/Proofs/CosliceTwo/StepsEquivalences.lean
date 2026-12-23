import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.ClosedLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilySteps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.HorizontalEnd

/-!
# The steps to the unit are determined by their starts

The unit is terminal among closed edges over the grids, so a step of closed edges which ends at a
unit and starts at an edge of the levels is that edge. Over the strict grids the unit is all there
is of a closed edge of the base over it, so steps from the strict unit are the steps from such
edges.

## Main results

* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_liftStepsStart`
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_strictStepsMap`
* `FusionFieldTheory.CosliceTwo.kanComplex_familySteps`, `kanComplex_liftSteps`,
  `kanComplex_baseSteps`, `kanComplex_strictSteps`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (pairIndex colLevels decalageFunctor lineIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The total spaces of a target at the unit label are weakly contractible. -/
theorem isWeakEquivalence_toUnit_totalEval_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsTarget C) (n : SimplexCategory) :
    IsWeakEquivalence (toUnit ((totalEval 0 n).obj C)) := by
  let k : (Fin 1 → SimplexCategory)ᵒᵖ := op (Codiagonal.lineFunctor.obj n)
  have h := Codiagonal.isWeakEquivalence_segalMap_obj hC 0 k
  have hiso : IsIso (toUnit (∏ᶜ fun _ : Fin 0 ↦
      ((Codiagonal.obj C).obj ((1 : ℕ) : SegalGamma)).obj k)) :=
    ⟨Limits.Pi.lift fun i ↦ i.elim0, Limits.Pi.hom_ext _ _ fun i ↦ i.elim0, toUnit_unique _ _⟩
  exact (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
    (h.comp (@isWeakEquivalence_of_isIso _ _ _ hiso))

/-- The two steps of a closed cell of a family of targets form a Kan complex. -/
theorem kanComplex_familySteps
    {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (hT : ∀ n, IsTarget (T.obj n)) : SSet.KanComplex (familySteps T) :=
  have k : ∀ n (m : ℕ) q, SSet.KanComplex (((T.obj n).obj (m : SegalGamma)).obj q) :=
    fun n m q ↦ (hT n).kan ((m : SegalGamma), q)
  have kE : ∀ q, SSet.KanComplex ((familyEdges T).obj q) := fun q ↦
    have := k (op ⦋1⦌) 1 q
    have := k (op ⦋0⦌) 1 q
    have := k (op ⦋0⦌) 0 q
    kanComplex_closedPoints q
  have := kE (op (pairIndex ⦋0⦌ ⦋0⦌))
  have := kE (op (pairIndex ⦋1⦌ ⦋0⦌))
  have := kE (op (pairIndex ⦋0⦌ ⦋1⦌))
  have := k (op ⦋1⦌) 0 (op (pairIndex ⦋0⦌ ⦋0⦌))
  have : SSet.KanComplex (familyStart T) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (familyFinish T) := kanComplex_hoPullback _ _
  kanComplex_hoPullback _ _

variable (Z : Canon.GammaSpace.{0} 3)

/-- The units are the degenerate edges at the unit label. -/
theorem edgeUnit_eq :
    edgeUnit Z = gridValueMap Z decalageFunctor
        (totalEvalMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫ lineUnit Z := by
  let d := gridValueMap Z decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  have hv : ∀ j : Fin 2, d ≫
      gridValueMap Z decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) =
        𝟙 (unitObjects Z) := fun j ↦ by
    refine (Functor.whiskerLeft_comp _ _ _).symm.trans ?_
    refine (congrArg (gridValueMap Z decalageFunctor) ?_).trans (Functor.whiskerLeft_id' _)
    rw [totalEvalMap, totalEvalMap, ← Functor.whiskerLeft_comp, ← Functor.map_comp]
    rw [show Codiagonal.lineMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
        Codiagonal.lineMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) = 𝟙 _ from
      Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ hom_zero_ext _ _))]
    rw [CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
  have hs : d ≫ gridValueMap Z decalageFunctor (totalUnit ⦋1⦌) =
      gridValueMap Z decalageFunctor
        (totalUnit ⦋0⦌ ≫ totalEvalMap 1 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) := by
    refine (Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (gridValueMap Z _) ?_)
    rw [totalUnit, totalUnit, totalEvalMap, totalEvalMap, ← Functor.whiskerLeft_comp,
      ← Functor.whiskerLeft_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g ↦ Functor.whiskerLeft diagramFunctor ((evaluation _ _).map g))
      (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hl : d ≫ lift
      (gridValueMap Z decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
      (gridValueMap Z decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))) =
        lift (𝟙 (unitObjects Z)) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, lift_fst]; exact hv 0)
      (by rw [Category.assoc, lift_snd, lift_snd]; exact hv 1)
  have hw : gridValueMap Z decalageFunctor (totalUnit ⦋1⦌) ≫ edgeEnds Z =
      lift (gridValueMap Z decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)))
        (gridValueMap Z decalageFunctor (totalEvalMap 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))) ≫
          (objectUnit Z ⊗ₘ objectUnit Z) :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, Category.assoc, lift_fst, tensorHom_fst, lift_fst_assoc,
        ← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
      (by rw [Category.assoc, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc,
        ← Functor.whiskerLeft_comp, totalUnit_line_edgeVertex, Functor.whiskerLeft_comp])
  refine NatTrans.ext (funext fun q ↦ ?_)
  exact ((hoPullback.comp_lift (NatTrans.congr_app hw q) (d.app q)).trans (hoPullback.lift_congr _
    (NatTrans.congr_app hs q) (NatTrans.congr_app hl q))).symm

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The edges at the unit label over the grids are Kan complexes. -/
theorem kanComplex_lineUnits (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((lineUnits Z).obj q) :=
  Codiagonal.kanComplex_obj (isTarget_gridDecalage hZ hZ' q) _

/-- Closed edges of the base are Kan complexes. -/
theorem kanComplex_closedBase (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedBase Z).obj q) :=
  have : SSet.KanComplex ((gridValue Z rowsConstant (totalEval 1 ⦋1⦌)).obj q) :=
    Codiagonal.kanComplex_obj (isTarget_rowsConstant hZ hZ' q) _
  have : SSet.KanComplex ((gridValue Z rowsConstant (levelEval 1 ⦋0⦌ ⦋0⦌)).obj q) :=
    kanComplex_levelEval _ _ _ (isTarget_rowsConstant hZ hZ' q)
  have : SSet.KanComplex ((gridValue Z rowsConstant (totalEval 0 ⦋0⦌)).obj q) :=
    Codiagonal.kanComplex_obj (isTarget_rowsConstant hZ hZ' q) _
  kanComplex_closedPoints q

/-- The units of the base are Kan complexes. -/
theorem kanComplex_baseUnits (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((baseUnits Z).obj q) :=
  Codiagonal.kanComplex_obj (isTarget_rowsConstant hZ hZ' q) _

/-- Closed edges of the base at the strict grids are Kan complexes. -/
theorem kanComplex_closedStrict (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedStrict Z).obj q) :=
  have hq := isTarget_rowsConstant hZ hZ' (colLevels.op.obj q)
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant (totalEval 1 ⦋1⦌)).obj q) :=
    Codiagonal.kanComplex_obj hq _
  have : SSet.KanComplex
      ((colLevels.op ⋙ gridValue Z rowsConstant (levelEval 1 ⦋0⦌ ⦋0⦌)).obj q) :=
    kanComplex_levelEval _ _ _ hq
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant (totalEval 0 ⦋0⦌)).obj q) :=
    Codiagonal.kanComplex_obj hq _
  kanComplex_closedPoints q

/-- Pinned invariants of the bases with fibrant values are Kan complexes. -/
theorem kanComplex_gridPinBase {E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}}
    (hE : ∀ C, IsTarget C → SSet.KanComplex (E.obj C)) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((gridPinBase Z E).obj q) :=
  have : SSet.KanComplex ((gridValue Z rowsConstant E).obj q) :=
    hE _ (isTarget_rowsConstant hZ hZ' q)
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant E).obj q) :=
    hE _ (isTarget_rowsConstant hZ hZ' _)
  kanComplex_hoPullback _ _

/-- Closed pinned edges are Kan complexes. -/
theorem kanComplex_closedPinned (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedPinned Z).obj q) :=
  have := kanComplex_pinnedValue (E := totalEval 1 ⦋1⦌) hZ hZ'
    (fun _ hC ↦ Codiagonal.kanComplex_obj hC _) q
  have := kanComplex_pinnedValue (E := levelEval 1 ⦋0⦌ ⦋0⦌) hZ hZ'
    (fun C hC ↦ kanComplex_levelEval _ _ C hC) q
  have := kanComplex_pinnedValue (E := totalEval 0 ⦋0⦌) hZ hZ'
    (fun _ hC ↦ Codiagonal.kanComplex_obj hC _) q
  kanComplex_closedPoints q

/-- Closed edges of the pinned base are Kan complexes. -/
theorem kanComplex_closedPinnedBase (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedPinnedBase Z).obj q) :=
  have := kanComplex_gridPinBase (E := totalEval 1 ⦋1⦌) hZ hZ'
    (fun _ hC ↦ Codiagonal.kanComplex_obj hC _) q
  have := kanComplex_gridPinBase (E := levelEval 1 ⦋0⦌ ⦋0⦌) hZ hZ'
    (fun C hC ↦ kanComplex_levelEval _ _ C hC) q
  have := kanComplex_gridPinBase (E := totalEval 0 ⦋0⦌) hZ hZ'
    (fun _ hC ↦ Codiagonal.kanComplex_obj hC _) q
  kanComplex_closedPoints q

/-- Closed edges of the levels are Kan complexes. -/
theorem kanComplex_closedLevels (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedLevels Z).obj q) :=
  have := kanComplex_closedPinned hZ hZ' q
  have := kanComplex_closedStrict hZ hZ' q
  have : SSet.KanComplex ((colLevels.op ⋙ baseUnits Z).obj q) := kanComplex_baseUnits hZ hZ' _
  kanComplex_hoPullback _ _

/-- Closed edges of the base over the strict unit are Kan complexes. -/
theorem kanComplex_closedLevelsBase (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((closedLevelsBase Z).obj q) :=
  have := kanComplex_closedPinnedBase hZ hZ' q
  have := kanComplex_closedStrict hZ hZ' q
  have : SSet.KanComplex ((colLevels.op ⋙ baseUnits Z).obj q) := kanComplex_baseUnits hZ hZ' _
  kanComplex_hoPullback _ _

omit hZ hZ' in
/-- Steps with pinned ends between Kan complexes are Kan complexes. -/
theorem kanComplex_unitSteps {X : NUpleSimplicialSpace.{0} 2}
    {A B : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {a : A ⟶ gridLine ⦋0⦌ ⋙ X} {b : B ⟶ gridLine ⦋0⦌ ⋙ X}
    (hX : ∀ q, SSet.KanComplex (X.obj q)) (hA : ∀ r, SSet.KanComplex (A.obj r))
    (hB : ∀ r, SSet.KanComplex (B.obj r)) (r : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((unitSteps a b).obj r) :=
  have : SSet.KanComplex ((gridLine ⦋1⦌ ⋙ X).obj r) := hX _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ X).obj r) := hX _
  have := hA r; have := hB r
  have : SSet.KanComplex ((endSteps b).obj r) := kanComplex_hoPullback _ _
  kanComplex_hoPullback _ _

/-- Steps from the levels to the unit are Kan complexes. -/
theorem kanComplex_liftSteps (r : SimplexCategoryᵒᵖ) : SSet.KanComplex ((liftSteps Z).obj r) :=
  kanComplex_unitSteps (kanComplex_closedEdges hZ hZ')
    (fun _ ↦ kanComplex_closedLevels hZ hZ' _) (fun _ ↦ kanComplex_lineUnits hZ hZ' _) r

/-- Steps in the base from edges over the strict unit are Kan complexes. -/
theorem kanComplex_baseSteps (r : SimplexCategoryᵒᵖ) : SSet.KanComplex ((baseSteps Z).obj r) :=
  kanComplex_unitSteps (kanComplex_closedBase hZ hZ')
    (fun _ ↦ kanComplex_closedLevelsBase hZ hZ' _) (fun _ ↦ kanComplex_baseUnits hZ hZ' _) r

/-- Steps in the base from the strict unit are Kan complexes. -/
theorem kanComplex_strictSteps (r : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((strictSteps Z).obj r) :=
  kanComplex_unitSteps (kanComplex_closedBase hZ hZ')
    (fun _ ↦ kanComplex_baseUnits hZ hZ' _) (fun _ ↦ kanComplex_baseUnits hZ hZ' _) r

/-- The degenerate edges at the unit label are a weak equivalence. -/
theorem isWeakEquivalence_lineUnits_degenerate (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((gridValueMap Z decalageFunctor
      (totalEvalMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app q) := by
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_toUnit_totalEval_zero (isTarget_gridDecalage hZ hZ' q) ⦋1⦌) ?_
  refine (congrArg IsWeakEquivalence (toUnit_unique _ _)).mp
    (isWeakEquivalence_toUnit_unitObjects hZ hZ' q)

/-- A step of closed edges which ends at an edge at the unit label is its start. -/
theorem isWeakEquivalence_endStepsStart_lineUnit (r : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence
      ((endStepsStart (Functor.whiskerLeft (gridLine ⦋0⦌) (lineUnit Z))).app r) := by
  have := kanComplex_closedEdges hZ hZ' (op (pairIndex r.unop ⦋1⦌))
  have := kanComplex_closedEdges hZ hZ' (op (pairIndex r.unop ⦋0⦌))
  have := kanComplex_unitObjects hZ hZ' (op (pairIndex r.unop ⦋0⦌))
  have := kanComplex_lineUnits hZ hZ' (op (pairIndex r.unop ⦋0⦌))
  let d := (gridValueMap Z decalageFunctor
    (totalEvalMap 0 (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op (pairIndex r.unop ⦋0⦌))
  have e : (edgeUnit Z).app (op (pairIndex r.unop ⦋0⦌)) ≫ 𝟙 _ =
      d ≫ (lineUnit Z).app (op (pairIndex r.unop ⦋0⦌)) :=
    (Category.comp_id _).trans (NatTrans.congr_app (edgeUnit_eq Z) _)
  refine IsWeakEquivalence.of_comp_left
    (f := hoPullback.map (f := (closedEdges Z).map (gridStep r.unop 1))
      (g := (edgeUnit Z).app (op (pairIndex r.unop ⦋0⦌))) (𝟙 _) d (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) e)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_lineUnits_degenerate hZ hZ' _) (isWeakEquivalence_id _) _ _) ?_
  refine (congrArg IsWeakEquivalence ?_).mp (isWeakEquivalence_edgesToUnitStart hZ hZ' r.unop
    (isWeakEquivalence_closedHor_end hZ hZ'))
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst _ _ _ _ _)).trans
    (congrArg (· ≫ _) (Category.comp_id _)))).symm

/-- **A step to the unit is determined by the edge of the levels at its start.** -/
theorem isWeakEquivalence_liftStepsStart (r : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((unitStepsStart (X := closedEdges Z)
      (Functor.whiskerLeft (gridLine ⦋0⦌) (closedLevelsEdge Z))
      (Functor.whiskerLeft (gridLine ⦋0⦌) (lineUnit Z))).app r) := by
  have := kanComplex_closedEdges hZ hZ' (op (pairIndex r.unop ⦋1⦌))
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ closedEdges Z).obj r) :=
    kanComplex_closedEdges hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ lineUnits Z).obj r) := kanComplex_lineUnits hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ closedLevels Z).obj r) :=
    kanComplex_closedLevels hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋1⦌ ⋙ closedEdges Z).obj r) :=
    kanComplex_closedEdges hZ hZ' _
  have : SSet.KanComplex
      ((endSteps (Functor.whiskerLeft (gridLine ⦋0⦌) (lineUnit Z))).obj r) :=
    kanComplex_hoPullback _ _
  exact isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    (isWeakEquivalence_endStepsStart_lineUnit hZ hZ' r) _

/-- Closed edges of the pinned base are those of the strict grids. -/
theorem isWeakEquivalence_closedPinnedBaseSnd (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((closedPinnedBaseSnd Z).app q) := by
  have k₁ : ∀ C, IsTarget C → SSet.KanComplex ((totalEval 1 ⦋1⦌).obj C) :=
    fun _ hC ↦ Codiagonal.kanComplex_obj hC _
  have k₂ : ∀ C, IsTarget C → SSet.KanComplex ((levelEval 1 ⦋0⦌ ⦋0⦌).obj C) :=
    fun C hC ↦ kanComplex_levelEval _ _ C hC
  have k₃ : ∀ C, IsTarget C → SSet.KanComplex ((totalEval 0 ⦋0⦌).obj C) :=
    fun _ hC ↦ Codiagonal.kanComplex_obj hC _
  have := kanComplex_gridPinBase hZ hZ' k₁ q
  have := kanComplex_gridPinBase hZ hZ' k₂ q
  have := kanComplex_gridPinBase hZ hZ' k₃ q
  have hw : ∀ {E : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}},
      (∀ C, IsTarget C → SSet.KanComplex (E.obj C)) →
        IsWeakEquivalence ((hoPullbackFunctor.snd (𝟙 (gridValue Z rowsConstant E))
          (strictValue Z E)).app q) := fun {E} hE ↦
    have : SSet.KanComplex ((gridValue Z rowsConstant E).obj q) :=
      hE _ (isTarget_rowsConstant hZ hZ' q)
    have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant E).obj q) :=
      hE _ (isTarget_rowsConstant hZ hZ' _)
    isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (isWeakEquivalence_id _) _
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant (totalEval 1 ⦋1⦌)).obj q) :=
    k₁ _ (isTarget_rowsConstant hZ hZ' _)
  have : SSet.KanComplex
      ((colLevels.op ⋙ gridValue Z rowsConstant (levelEval 1 ⦋0⦌ ⦋0⦌)).obj q) :=
    k₂ _ (isTarget_rowsConstant hZ hZ' _)
  have : SSet.KanComplex ((colLevels.op ⋙ gridValue Z rowsConstant (totalEval 0 ⦋0⦌)).obj q) :=
    k₃ _ (isTarget_rowsConstant hZ hZ' _)
  exact isWeakEquivalence_closedPointsMap _ _ _ _ _ _ q (hw k₁) (hw k₂) (hw k₃)

/-- The unit of the strict grid is the only closed edge of the base over it. -/
theorem isWeakEquivalence_strictUnit (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((strictUnit Z).app q) := by
  have := kanComplex_closedPinnedBase hZ hZ' q
  have := kanComplex_closedStrict hZ hZ' q
  have : SSet.KanComplex ((colLevels.op ⋙ baseUnits Z).obj q) := kanComplex_baseUnits hZ hZ' _
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    (isWeakEquivalence_closedPinnedBaseSnd hZ hZ' q) ((closedStrictUnit Z).app q)) ?_
  have hw : (closedStrictUnit Z ≫ closedBaseSection Z) ≫ closedPinnedBaseSnd Z =
      𝟙 (colLevels.op ⋙ baseUnits Z) ≫ closedStrictUnit Z := by
    rw [Category.assoc, closedBaseSection_snd, Category.comp_id, Category.id_comp]
  exact (congrArg IsWeakEquivalence (hoPullback.lift_snd (NatTrans.congr_app hw q))).mpr
    (isWeakEquivalence_id _)

/-- **Steps from the strict unit are the steps from closed edges over it.** -/
theorem isWeakEquivalence_strictStepsMap (r : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((strictStepsMap Z).app r) := by
  have : SSet.KanComplex ((gridLine ⦋1⦌ ⋙ closedBase Z).obj r) := kanComplex_closedBase hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ closedBase Z).obj r) := kanComplex_closedBase hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ baseUnits Z).obj r) := kanComplex_baseUnits hZ hZ' _
  have : SSet.KanComplex ((closedLevelsBase Z).obj ((gridLine ⦋0⦌).obj r)) :=
    kanComplex_closedLevelsBase hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ closedLevelsBase Z).obj r) :=
    kanComplex_closedLevelsBase hZ hZ' _
  have : SSet.KanComplex ((colLevels.op ⋙ baseUnits Z).obj ((gridLine ⦋0⦌).obj r)) :=
    kanComplex_baseUnits hZ hZ' _
  have : SSet.KanComplex ((gridLine ⦋0⦌ ⋙ colLevels.op ⋙ baseUnits Z).obj r) :=
    kanComplex_baseUnits hZ hZ' _
  have : SSet.KanComplex (hoPullback ((stepVertex (closedBase Z) 1).app r)
      ((Functor.whiskerLeft (gridLine ⦋0⦌) (closedBaseUnit Z)).app r)) :=
    kanComplex_hoPullback _ _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _)
      (NatTrans.congr_app (stepVertex_map (𝟙 (closedBase Z)) 1) r)
      (NatTrans.congr_app ((Category.comp_id _).trans (Category.id_comp _).symm :
        Functor.whiskerLeft (gridLine ⦋0⦌) (closedBaseUnit Z) ≫ 𝟙 _ =
          𝟙 _ ≫ Functor.whiskerLeft (gridLine ⦋0⦌) (closedBaseUnit Z)) r))
    (isWeakEquivalence_strictUnit hZ hZ' _) (isWeakEquivalence_id _)
    (NatTrans.congr_app (endStepsMap_start (𝟙 (closedBase Z)) (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) r)
    (NatTrans.congr_app ((Category.comp_id _).trans (Functor.whiskerLeft_comp _ _ _)) r)

end FusionFieldTheory.CosliceTwo
