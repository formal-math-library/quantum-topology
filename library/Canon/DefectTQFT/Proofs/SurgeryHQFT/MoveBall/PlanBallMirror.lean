/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorFigure
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBall

/-!
# The mirrored ball of a plan

The reflection in a horizontal plane carries the ball of a plan to that of the opposite sign: the
cells are reflected, the column is read upside down and reflected, the two drawings are upside
down with their ends exchanged, and the tails are reflected.  So the opposite sign has its ball
as soon as the slab values of the two mirrored drawings differ by the dimension of the colour of
the edge.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.planChartMirror`,
  `DefectTQFT.MoveBall.PatternPlan.turnedReadMirror`: the chart and the reading of the mirror
  image.

## Main results

* `DefectTQFT.MoveBall.isInnerRegular_mirror_squeezedCells`: regularity with opposite signs.
* `DefectTQFT.MoveBall.PatternPlan.isDrawnBy_labelled_mirror`: the two mirrored drawings.
* `DefectTQFT.MoveBall.PatternPlan.hasMoveBall_plan_mirror_of_presentedVal`,
  `DefectTQFT.MoveBall.PatternPlan.hasMoveBall_plan_mirror`: the ball of the opposite sign, from
  values and from slab values.
-/

open Set Filter Function CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open DGGPR.Spanning (column columnSlab)
open LatticeConjectures.Skein (IsPositiveMap IsSpaceChart)
open TangleB.RibbonCat (signedObj)
open scoped Manifold ContDiff Topology

universe w' v u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)
open SurgeryHQFT (HasMoveBall colourDim)

/-- **The mirrored systems of squeezed cells are regular inside** with the opposite signs. -/
theorem isInnerRegular_mirror_squeezedCells {τ : Fin 5 → ℝ × ℝ → ℝ}
    (hτ : IsTilt τ) {o : Equiv.Perm (Fin 5)} {P : Finset (Fin 5)}
    (ho : ∀ m, o m ∈ P ↔ layerSide m = false) {σ : Bool}
    (hsign : ∀ i, ∀ l ∈ sideSet P i, ∀ w, 0 < (if cellSign σ i l then (1 : ℝ) else -1) *
      det3 (fderiv ℝ (reslot o l) w (1, 0, 0)) (fderiv ℝ (reslot o l) w (0, 1, 0))
        (fderiv ℝ (reslot o l) w (0, 0, 1))) (i : Bool) :
    ((squeezedCells hτ ho).mirror.system (!σ) i).IsInnerRegular :=
  (squeezedCells hτ ho).isInnerRegular_mirror σ i
    (fun l hl _ hp => (piece_squeezedCells hτ ho l hp _ (hsign i l hl)).1)
    (fun l hl _ hp => (piece_squeezedCells hτ ho l hp _ (hsign i l hl)).2)
    fun _ hl _ hm hne => sew_squeezedCells hτ ho hl hm hne.symm

theorem centreDistSq_mirror (x : ℝ × ℝ × ℝ) : centreDistSq (mirror x) = centreDistSq x := by
  simp [centreDistSq, mirror_apply]

theorem mirror_mem_core {x : ℝ × ℝ × ℝ} : mirror x ∈ core ↔ x ∈ core := by
  simp [core, centreDistSq_mirror]

theorem squash_mirror (x : ℝ × ℝ × ℝ) : squash (mirror x) = mirror (squash x) := by
  rw [squash, centreDistSq_mirror]
  simp [squash, mirror_apply]

namespace PatternPlan

variable {plan : PatternPlan} {P : Finset (Fin 5)} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
  (ht : plan.IsTurning) (E : EndTurns)

/-- The reading of the mirror image. -/
def turnedReadMirror (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  upsideDown ((bands ht).shape.turnedRead E (MoveBall.mirror x))

/-- Space from the column of the mirror image, before the squash. -/
def turnedChartMirror (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  MoveBall.mirror ((bands ht).shape.turnedChart E (upsideDown q))

/-- **The chart of the inside of the mirrored ball.** -/
def planChartMirror : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  squash ∘ turnedChartMirror ht E

theorem planChartMirror_eq :
    planChartMirror ht E = fun q => MoveBall.mirror (planChart ht E (upsideDown q)) :=
  funext fun _ => squash_mirror _

theorem turnedChartMirror_turnedReadMirror :
    LeftInverse (turnedChartMirror ht E) (turnedReadMirror ht E) := fun x => by
  rw [turnedChartMirror, turnedReadMirror, upsideDown_upsideDown,
    (bands ht).shape.turnedChart_turnedRead E, mirror_mirror]

theorem turnedReadMirror_turnedChartMirror :
    LeftInverse (turnedReadMirror ht E) (turnedChartMirror ht E) := fun x => by
  rw [turnedChartMirror, turnedReadMirror, mirror_mirror,
    (bands ht).shape.turnedRead_turnedChart E, upsideDown_upsideDown]

theorem contDiff_turnedChartMirror : ContDiff ℝ ∞ (turnedChartMirror ht E) :=
  MoveBall.mirror.contDiff.comp
    (((bands ht).shape.contDiff_turnedChart E).comp contDiff_upsideDown)

theorem mapsTo_planChartMirror :
    MapsTo (planChartMirror ht E) (upsideDown ⁻¹' planDomain ht E)
      (interior (MoveBall.mirror '' ballSpace)) := fun q hq => by
  rw [FiveCells.interior_mirror, planChartMirror_eq]
  exact mem_image_of_mem _ (mapsTo_planChart ht E hq)

variable {ht} {E} {σ : Bool} (hd : plan.IsDrawable P spotOf σ ht E)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false)
include hd

/-- The legs of the mirror image run over the fixed disc. -/
theorem spaceChart_mirror_leg_mem_core {i : Bool} (c : Fin (sideSet P i).card × Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).spaceChart c.1 (leg c.2 u) ∈
      core := by
  rw [(squeezedCells plan.isTilt_tiltMap ho).spaceChart_mirror σ i c.1]
  exact mirror_mem_core.2 (spaceChart_leg_mem_core hd ho c hu)

/-- The coupons of the mirror image are over the fixed disc. -/
theorem turnedChartMirror_readSquare_mem_core {i : Bool} (t : Fin (sideSet P i).card) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    turnedChartMirror ht E (((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).readSquare
      (turnedReadMirror ht E) t q) ∈ core := by
  refine mem_of_eq_of_mem ((congrArg (turnedChartMirror ht E)
    ((squeezedCells plan.isTilt_tiltMap ho).readSquare_mirror σ i
      ((bands ht).shape.turnedRead E) t q)).trans ?_) (mirror_mem_core.2
        (turnedChart_readSquare_mem_core hd ho t
          (show (q.1, 1 - q.2) ∈ unitSquare from
            ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩)))
  rw [turnedChartMirror, upsideDown_upsideDown]

end PatternPlan

/-! ### The ball -/

namespace PatternPlan

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}
  (c : ∀ g, (γ.component g).FullSubcategory) (N : NeutralBraiding C)
  (hN : ∀ {Y : C}, γ.component 1 Y → N.mem Y) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)
  {plan : PatternPlan} {P : Finset (Fin 5)} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
  {ht : plan.IsTurning} {E : EndTurns} {σ : Bool} (hd : plan.IsDrawable P spotOf σ ht E)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false)

/-- **The two mirrored drawings of a pattern**, from the top to the bottom of the drawings. -/
theorem isDrawnBy_labelled_mirror (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
    (hreg' : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular)
    (i : Bool) :
    ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsDrawnBy
      (turnedReadMirror ht E) (plan.cuts P spotOf i)
      (((squeezedCells plan.isTilt_tiltMap ho).mirror.labelling (!σ) g hg i).data c N hN)
      (hd.planTop c N hN g hg ho) (hd.planBottom c N hN g hg ho) :=
  (squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
    (isDrawnBy_labelled c N hN g hg hd ho hord hclear hreg i) (hreg' i) _ fun _ => rfl

include hd in
/-- The mirrored sides have one figure of tails. -/
theorem freeTail_system_mirror (i i' : Bool) :
    (((squeezedCells plan.isTilt_tiltMap ho).mirror.labelling (!σ) g hg i).data c N hN).freeTail
        (plan.fars P spotOf i) =
      (((squeezedCells plan.isTilt_tiltMap ho).mirror.labelling (!σ) g hg i').data c N hN).freeTail
        (plan.fars P spotOf i') := by
  refine Prod.ext ?_ rfl
  exact ((squeezedCells plan.isTilt_tiltMap ho).freeTail_mirror σ i
      (((squeezedCells plan.isTilt_tiltMap ho).labelling σ g hg i).data c N hN) _
        fun _ => rfl).trans
    ((congrArg _ (congrArg Prod.fst (freeTail_system hd ho (fun i =>
      ((squeezedCells plan.isTilt_tiltMap ho).labelling σ g hg i).data c N hN)
      (fun i i' e => FiveCells.obj_outer _ σ g hg c N hN i i' e) i i'))).trans
    ((squeezedCells plan.isTilt_tiltMap ho).freeTail_mirror σ i'
      (((squeezedCells plan.isTilt_tiltMap ho).labelling σ g hg i').data c N hN) _
        fun _ => rfl).symm)

end PatternPlan

namespace PatternPlan

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) (hS : S.IsGModular)
  {plan : PatternPlan} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
  {ht : plan.IsTurning} {E : EndTurns} {σ : Bool}

/-- **The ball of a plan for the opposite sign from the values of its drawings**: it exists as soon
as these values differ by the dimension of the colour of the edge. -/
theorem hasMoveBall_plan_mirror_of_presentedVal {a b : Fin 5} (hab : a < b)
    (hd : plan.IsDrawable {a, b} spotOf σ ht E)
    (ho : ∀ m, plan.places m ∈ ({a, b} : Finset (Fin 5)) ↔ layerSide m = false)
    (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
    (hreg' : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (_ : (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord
        hclear hreg hreg' true).drawing.presentedVal (GModular.isModular_neutral hS).1.2
          (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) =
      colourDim (k := k) c (g a b) •
        (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord
          hclear hreg hreg' false).drawing.presentedVal (GModular.isModular_neutral hS).1.2
          (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _)),
      HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
        (GModular.isModular_neutral hS) (!σ) {a, b} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro hval
  set F := squeezedCells plan.isTilt_tiltMap ho
  have hcol : ∀ i, (F.mirror.system (!σ) i).IsColumnedBy (turnedReadMirror ht E)
      (plan.cuts {a, b} spotOf i) (plan.fars {a, b} spotOf i) := fun i =>
    F.isColumnedBy_mirror σ i (hreg i)
      (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord hclear
        hreg i).positive_map
      (fun x hx => ((isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho
        hord hclear hreg i).cut_mem x hx).1.le)
      (isColumnedBy hd ho)
  have htail := fun i => freeTail_system_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg
    hd ho false i
  obtain ⟨hstr, hcou⟩ := (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h)
    g hg hd ho hord hclear hreg hreg' false).freeTail_notMem_squash (hcol false)
      (fun c _ hu => spaceChart_mirror_leg_mem_core hd ho (i := false) c hu)
      (turnedReadMirror_turnedChartMirror ht E)
  refine F.mirror.hasMoveBall (!σ)
    (isCompact_ballSpace.image MoveBall.mirror.continuous) hreg'
    (F.mirror_germ (germ_squeezedCells plan.isTilt_tiltMap ho)) _ _
    (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) _
    (fun i x q _ => (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg
      hd ho hord hclear hreg hreg' i).drawing_upright x q)
    (planChartMirror ht E) (upsideDown ⁻¹' planDomain ht E)
    (planChartMirror_eq ht E ▸ isSpaceChart_mirror (isSpaceChart_planChart ht E))
    (fun _ hq => column_subset_planDomain ht E (upsideDown_mem_column.2 hq))
    (mapsTo_planChartMirror ht E) _ hstr hcou
    (fun i => by
      rw [htail i]
      exact TetraSystem.IsDrawnBy.image_spaceFigure_squash _ (hcol i)
        (fun c _ hu => spaceChart_mirror_leg_mem_core hd ho (i := i) c hu)
        (contDiff_turnedChartMirror ht E) (turnedChartMirror_turnedReadMirror ht E)
        fun t _ hq => turnedChartMirror_readSquare_mem_core hd ho (i := i) t hq)
    ?_
  rw [SurgeryHQFT.prod_edgesOn_pair _ hab, SurgeryHQFT.prod_edgesOn_compl_pair _ hab, one_smul]
  exact hval

/-- **The ball of a plan for the opposite sign**: it exists as soon as the slab values of the two
mirrored drawings from the bottom to the top differ by the dimension of the colour of the edge. -/
theorem hasMoveBall_plan_mirror {a b : Fin 5} (hab : a < b)
    (hd : plan.IsDrawable {a, b} spotOf σ ht E)
    (ho : ∀ m, plan.places m ∈ ({a, b} : Finset (Fin 5)) ↔ layerSide m = false)
    (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
    (hreg' : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (W : Bool → Finset (ℝ × ℝ)) (L : Bool → Set ℝ)
      (_ : ∀ i, (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho
        hord hclear hreg hreg' i).drawing.IsLevelled (W i) (L i))
      (R R' : ∀ i, (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd
        ho hord hclear hreg hreg' i).drawing.Row)
      (_ : ∀ i, (R i).height = 0) (_ : ∀ i, (R' i).height = 1)
      (u w : List ((S.grading.component 1).FullSubcategory × Bool))
      (eu : ∀ i, (R i).word = u) (ew : ∀ i, (R' i).word = w)
      (f : Bool → (listObj signedObj u ⟶ listObj signedObj w))
      (_ : ∀ i, Diagram.HasSlabValue (GModular.isModular_neutral hS).1.2
        (isDrawnBy_labelled_mirror c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord
          hclear hreg hreg' i).drawing (W i) (L i) (R i) (R' i)
        ((castIso signedObj (eu i)).hom ≫ f i ≫ (castIso signedObj (ew i)).inv))
      (_ : f true = colourDim (k := k) c (g a b) • f false),
      HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
        (GModular.isModular_neutral hS) (!σ) {a, b} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro W L hlev R R' hR hR' u w eu ew f hf hrel
  exact hasMoveBall_plan_mirror_of_presentedVal S c g hg hS hab hd ho hord hclear hreg hreg'
    (Diagram.presentedVal_smul_of_slabValues _ (hd.isCentred_planBoundary _ _ _)
      (hd.isCentred_planBoundary _ _ _) (hlev false) (hlev true) (hR false) (hR' false) (hR true)
      (hR' true) (eu false) (ew false) (eu true) (ew true) (hf false) (hf true) hrel)

end PatternPlan

end DefectTQFT.MoveBall

end
