import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEndStage
import Canon.CobordismGeneral.Generation.Proofs.Slopes.AxisOpen
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLinks
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarShrinkEnd
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarShrinkNatural

/-!
# The path to the end of the shrink across the wall

With the marks of the star part as factors, the shrink across the wall of the collared stars with
their fold on the wall is a link, which starts where the squeeze ends.  It ends at a stage of
models across the wall.

## Main definitions

* `CobordismProgram.Transfer.foldShrink`: the deformation.
* `CobordismProgram.Transfer.starCollarShrinkEnd`: the models at its end.

## Main results

* `CobordismProgram.Transfer.keepsFoldClasses_foldShrink`: it keeps the classes.
* `CobordismProgram.Transfer.isAxisStage_starCollarShrinkEnd`: the models form a stage.
* `CobordismProgram.Transfer.isWallAxis_starCollarShrinkEnd`: on the wall they are across it.
* `CobordismProgram.Transfer.transGen_collarShrunk`: the path of links to the stage.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (BirthChart AxisModel IsAxisStage shrinkStage shrinkStage_start
  shrinkStage_finish starPart starChart starMark one_lt_starMark starMark_map isScaleFactor_starMark
  isEndFactor_starMark isAxisMargin_starMark isOpenCondition_axisStep axisStep_of_smul_hessian
  chartShrinkSweep_start)
open CobordismGeneral.Sites (familyOf labelled_comp_map)
open Relation (TransGen)
open scoped unitInterval

noncomputable section

-- The jets hold iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}

/-- The mark of a collared star with its fold on the wall. -/
abbrev foldMark {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, ℝ) :=
  starMark (isOpenCondition_axisStep (n := j + 1) (p : ℕ)).isOpen (foldStar x)

/-- The marks are at least one. -/
theorem one_le_foldMark {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L) (s) :
    1 ≤ foldMark x s :=
  (one_lt_starMark _ (foldStar x) s).le

/-- The stages of the plain shrink by the marks are placed. -/
theorem isPlaced_foldShrinkStage {L : SimplexCategoryᵒᵖ}
    (x : (foldStarPart p d : SSet.{0}).obj L) :
    ((foldChart x).shrinkPatches (shrinkStage (foldMark x) (one_le_foldMark x))
      (foldChart x).starGrid).IsPlaced
      ((foldChart x).starGrid.comap (shrinkStage (foldMark x) (one_le_foldMark x)).base) :=
  (foldChart x).isPlaced_shrinkStage _ (one_le_foldMark x)
    fun s ↦ isScaleFactor_starMark _ (foldStar x) (foldChart x) s

/-- The stages of the shrink across the wall by the marks are placed. -/
theorem isPlaced_foldCollarStage {L : SimplexCategoryᵒᵖ}
    (x : (foldStarPart p d : SSet.{0}).obj L) :
    (collarShrinkPatches (foldChart x) (shrinkStage (foldMark x) (one_le_foldMark x))
      (foldChart x).starGrid).IsPlaced
      ((foldChart x).starGrid.comap (shrinkStage (foldMark x) (one_le_foldMark x)).base) := by
  have : CompactSpace (Canon.TopologicalSimplex L.unop.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (L.unop.len + 1)))
  obtain ⟨M, hM⟩ := (isCompact_range
    (shrinkStage (foldMark x) (one_le_foldMark x)).factor.continuous).bddAbove
  exact isPlaced_collarShrinkPatches (fun w ↦ hM ⟨w, rfl⟩) (isPlaced_foldShrinkStage x)

variable (p d) in
/-- **The shrink across the wall**, by the marks along the chosen charts. -/
def foldShrink : Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := collarShrinkFamily (isPlaced_foldCollarStage x) (b := ⦋b⦌) w
  map_value _ x b c α w :=
    (labelled_comp_map (isPlaced_foldCollarStage x) ((foldChart x).continuousOn_shrinkTag _ _)
      (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map L L' f x b w :=
    collarShrinkFamily_eq_reindex (C := foldChart x)
      (C' := foldChart ((foldStarPart p d : SSet.{0}).map f x)) f.unop
      (NatTrans.naturality_apply (foldStarPart p d).ι f x)
      (isPlaced_foldShrinkStage x) (isPlaced_foldShrinkStage _)
      (isPlaced_foldCollarStage x) (isPlaced_foldCollarStage _)
      ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I))
      ((foldChart x).starGrid_eq_reindex f.unop
        (NatTrans.naturality_apply (foldStarPart p d).ι f x) _)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun v ↦ by
        change 1 + _ * (foldMark ((foldStarPart p d : SSet.{0}).map f x) v.1 - 1) = _
        rw [show foldMark ((foldStarPart p d : SSet.{0}).map f x) v.1 = _ from
          starMark_map _ (foldStar x) f v.1]
        rfl)
      (b := ⦋b⦌) w

/-- The shrink across the wall starts where the squeeze ends. -/
theorem foldShrink_start {L : SimplexCategoryᵒᵖ} (x : (foldStarPart p d : SSet.{0}).obj L) :
    (foldShrink p d).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (foldSqueeze p d).value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  (collarShrinkFamily_eq_shrinkFamily (isPlaced_foldShrinkStage x) (isPlaced_foldCollarStage x)
      (b := L.unop) _ x.2.2 (fun s ↦ (shrinkStage_start _ _ s).1)
      (fun s ↦ (shrinkStage_start _ _ s).2.1) fun s ↦ (shrinkStage_start _ _ s).2.2).trans
    (chartShrinkSweep_start (foldStarPart p d).ι (fun _ x ↦ foldChart x) (fun _ x ↦ foldMark x)
      (fun _ x ↦ one_le_foldMark x) (fun _ _ f x s ↦ starMark_map _ (foldStar x) f s)
      (fun _ x s ↦ isScaleFactor_starMark _ (foldStar x) (foldChart x) s) x)

/-- **The shrink across the wall keeps the classes.** -/
theorem keepsFoldClasses_foldShrink : KeepsFoldClasses (foldShrink p d) := by
  refine keepsFoldClasses_of_charts fun L x C b w ↦ ?_
  have hQc : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
        (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (CobordismGeneral.Generation.rowDir i) =
          J.slope u (CobordismGeneral.Generation.rowDir i)) →
          Relative.AxisData p J → Relative.AxisData p J' :=
    fun J J' c hc hH hl hC hS h ↦ axisStep_of_smul_hessian hc hH hl hC hS h
  have hA := isPlaced_foldShrinkStage x
  have hR := isRepositioned_collarShrink (isPlaced_foldCollarStage x) (b := ⦋b⦌) w hA
  have hdata := (foldChart x).hasCriticalPointsIn_shrinkChart (b := ⦋b⦌) hA w hQc
    (foldChart x).isStarFold_squeezed (fun _ h ↦ h.1) x.2.1.1.2
  refine ⟨(hR.starData ((foldChart x).shrinkChart hA w hQc (foldChart x).isStarFold_squeezed)
      hdata).2,
    hasCollar_collarShrinkFamily x.2.1.2.1 x.2.2 hA,
    foldOnWall_collarShrinkFamily hA hQc (foldChart x).isStarFold_squeezed,
    hR.birthChart ((foldChart x).shrinkChart hA w hQc (foldChart x).isStarFold_squeezed),
    fun s ↦ ?_⟩
  have hprof : (fun X ↦ (hR.birthChart ((foldChart x).shrinkChart hA w hQc
      (foldChart x).isStarFold_squeezed)).profile (X, s)) =
        fun X ↦ (foldChart x).profile (X, (w s).1) :=
    funext ((foldChart x).profile_shrinkChart hA w hQc (foldChart x).isStarFold_squeezed s)
  refine ⟨fun hno X hX ↦ ?_, fun ⟨X, hX, hd⟩ ↦ ?_⟩
  · have hX' := ((foldChart x).fold_congr C
      (((foldChart x).mem_shrink_axis_iff (b := ⦋b⦌) w s X).1 hX).1).1
    exact (congrArg (deriv · X) hprof).trans_ne
      ((C.deriv_profile_eq (foldChart x) hX').trans_ne (hno X hX'))
  · have hX' := (C.fold_congr (foldChart x) hX).1
    have hd' := (C.deriv_profile_eq (foldChart x) hX).trans_lt hd
    exact ⟨X, ((foldChart x).mem_shrink_axis_iff (b := ⦋b⦌) w s X).2
      ⟨hX', (foldChart x).map_mem_span_squeezed hX' (Or.inl hd'.le)⟩,
        (congrArg (deriv · X) hprof).trans_lt hd'⟩

/-! ### The stage at the end -/

variable (p d) in
/-- The models at the end of the shrink across the wall, constant along the interval. -/
def starCollarShrinkEnd ⦃L : SimplexCategoryᵒᵖ⦄
    (x : (starPart p (Relative.AxisData p) d : SSet.{0}).obj L) :
    AxisModel (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card :=
  (collarShrinkEnd (starChart x)
    (starMark (isOpenCondition_axisStep (n := j + 1) (p : ℕ)).isOpen x)).comap
    ⟨Prod.fst, continuous_fst⟩

/-- **The models at the end form a stage.** -/
theorem isAxisStage_starCollarShrinkEnd : IsAxisStage (starCollarShrinkEnd p d) where
  birth _ x := (isAxisBirth_collarShrinkEnd (isEndFactor_starMark _ x (starChart x))
    (fun _ _ _ hc hH hl hC hS h ↦ axisStep_of_smul_hessian hc hH hl hC hS h)
    fun s ↦ isAxisMargin_starMark _ x (starChart x) s).comap _
  face L L' f x := by
    obtain ⟨Ψ, hΨ⟩ := exists_isLinearChange_collarShrinkEnd (C := starChart x)
      (L := starMark (isOpenCondition_axisStep (n := j + 1) (p : ℕ)).isOpen x) f.unop
      (NatTrans.naturality_apply (starPart p (Relative.AxisData p) d).ι f x)
      (starChart ((starPart p (Relative.AxisData p) d : SSet.{0}).map f x))
      (starMark_map _ x f)
    exact ⟨_, hΨ.comap (⟨Prod.fst, continuous_fst⟩ :
      C(Canon.TopologicalSimplex L'.unop.len × I, Canon.TopologicalSimplex L'.unop.len))⟩
  slope _ x q X hX := (starChart x).isBirthSlope_shrinkEnd
    (isEndFactor_starMark _ x (starChart x)) (fun _ h ↦ h.1) x.2.2 (Ioo_subset_Icc_self (hX 0))
  rise _ x q hno X hX := (starChart x).deriv_profile_shrinkEnd_ne
    (L := starMark (isOpenCondition_axisStep (n := j + 1) (p : ℕ)).isOpen x) hno hX
  fall _ x q hneg := (starChart x).exists_deriv_profile_shrinkEnd_neg
    (L := starMark (isOpenCondition_axisStep (n := j + 1) (p : ℕ)).isOpen x) hneg

/-- **On the wall the models at the end are across it.** -/
theorem isWallAxis_starCollarShrinkEnd {L : SimplexCategoryᵒᵖ}
    (x : (foldStarPart p d : SSet.{0}).obj L) :
    IsWallAxis p (starCollarShrinkEnd p d (foldStar x)) :=
  (isWallAxis_collarShrinkEnd (isEndFactor_starMark _ (foldStar x) (starChart (foldStar x)))
    x.2.1.2.1 x.2.2).comap _

/-- **The squeeze and the shrink across the wall lead to the start of the stage.** -/
theorem transGen_collarShrunk :
    TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d)
      fun _ x ↦ (isAxisStage_starCollarShrinkEnd (p := p) (d := d)).initial (foldStar x) :=
  .tail (.single foldLink_squeeze)
    ⟨foldShrink p d, keepsFoldClasses_foldShrink, fun _ x ↦ foldShrink_start x, fun L x ↦
      (collarShrinkFamily_eq_family (isEndFactor_starMark _ (foldStar x) (foldChart x))
        (isPlaced_foldShrinkStage x) (isPlaced_foldCollarStage x) (b := L.unop)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : I)))
        (fun s ↦ (shrinkStage_finish _ _ s).1) (fun s ↦ (shrinkStage_finish _ _ s).2.1)
        fun s ↦ (shrinkStage_finish _ _ s).2.2).trans
        ((isAxisModel_collarShrinkEnd
          (isEndFactor_starMark _ (foldStar x) (foldChart x))).family_comap
            (⟨Prod.fst, continuous_fst⟩ : C(Canon.TopologicalSimplex L.unop.len × I,
              Canon.TopologicalSimplex L.unop.len)) (a := L.unop) _).symm⟩

end CobordismProgram.Transfer
