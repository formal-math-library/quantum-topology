/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.DrawnSquash
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanApart
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanTails
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Values

/-!
# The ball of a plan

The squashed column of a drawable plan is a chart of the inside of the ball of its pattern.  The
dual graph of either side is the drawing of that side in this column and the tails outside, which
are the same for both sides, so the ball exists as soon as the slab values of the two drawings
differ by the dimension of the colour of the edge.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.planChart`, `DefectTQFT.MoveBall.PatternPlan.planDomain`: the
  chart and where it is in the ball.
* `DefectTQFT.MoveBall.PatternPlan.IsDrawable.planBottom`,
  `DefectTQFT.MoveBall.PatternPlan.IsDrawable.planTop`: the common ends of the two drawings.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.spaceChart_leg_mem_core`,
  `DefectTQFT.MoveBall.PatternPlan.turnedChart_readSquare_mem_core`: where the squash does nothing.
* `DefectTQFT.MoveBall.PatternPlan.isDrawnBy_labelled`: the two drawings of a pattern.
* `DefectTQFT.MoveBall.PatternPlan.hasMoveBall_plan_of_presentedVal`,
  `DefectTQFT.MoveBall.PatternPlan.hasMoveBall_plan`: the ball, from values and from slab values.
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

namespace PatternPlan

variable {plan : PatternPlan} {P : Finset (Fin 5)} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
  (ht : plan.IsTurning) (E : EndTurns)

/-- **The chart of the inside of the ball**: the turned column, squashed. -/
def planChart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  squash ∘ (bands ht).shape.turnedChart E

/-- Where the chart is in the ball. -/
def planDomain : Set (ℝ × ℝ × ℝ) :=
  {q | ((bands ht).shape.turnedChart E q).2.2 ∈ Ioo (1 / 50 : ℝ) (199 / 50)}

theorem isSpaceChart_planChart :
    IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (planChart ht E) (planDomain ht E) := by
  have h := isPositiveMap_squash.comp_univ ((bands ht).shape.isPositiveMap_turnedChart E)
  exact IsPositiveMap.isSpaceChart ⟨h.contDiffOn.mono (subset_univ _),
      h.injOn.mono (subset_univ _), fun q _ => h.det_pos q trivial⟩
    (isOpen_Ioo.preimage
      (continuous_snd.comp
        (continuous_snd.comp ((bands ht).shape.contDiff_turnedChart E).continuous)))

theorem column_subset_planDomain : column ⊆ planDomain ht E := fun q hq => by
  have h := (bands ht).shape.level_symm q.2.2
  rw [← (bands ht).shape.turnedChart_height E q] at h
  obtain ⟨a, b⟩ := mem_height_of_columnLevel_mem (z := ((bands ht).shape.turnedChart E q).2.2)
    (show columnLevel _ ∈ Icc (-1 : ℝ) 2 by
      rw [show columnLevel ((bands ht).shape.turnedChart E q).2.2 = q.2.2 from h]; exact hq.2)
  exact ⟨by linarith, by linarith⟩

theorem mapsTo_planChart : MapsTo (planChart ht E) (planDomain ht E) (interior ballSpace) :=
  mapsTo_squash_comp _

variable {ht} {E} {σ : Bool} (hd : plan.IsDrawable P spotOf σ ht E)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false)
include hd

/-- The legs of a side run over the fixed disc. -/
theorem spaceChart_leg_mem_core {i : Bool} (c : Fin (sideSet P i).card × Fin 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart c.1 (leg c.2 u) ∈ core := by
  rw [spaceChart_leg ho c hu]
  exact plan.cellSpace_leg_mem_core _ hd.coreTilt hd.steep.slow c.2 hu

/-- The coupons of a side are over the fixed disc. -/
theorem turnedChart_readSquare_mem_core {i : Bool} (t : Fin (sideSet P i).card) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    (bands ht).shape.turnedChart E (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
      ((bands ht).shape.turnedRead E) t q) ∈ core := by
  show (bands ht).shape.turnedChart E ((bands ht).shape.turnedRead E
    (((squeezedCells plan.isTilt_tiltMap ho).system σ i).spaceChart t _)) ∈ core
  rw [(bands ht).shape.turnedChart_turnedRead E]
  exact mem_of_eq_of_mem (plan.cellChart_squeezedCells_eq (missed P i t) ho
      (square_core (readSquare_eq hd ho t hq).1).1)
    (cellSpace_square_mem hd (missed P i t) (readSquare_eq hd ho t hq).1).2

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

/-- The colours of the six faces between the sides. -/
def endColour (σ : Bool) (e : Fin (P ×ˢ Pᶜ).card) : (γ.component 1).FullSubcategory :=
  (((squeezedCells plan.isTilt_tiltMap ho).labelling σ g hg false).data c N hN).obj
    (FiveCells.outer false e)

/-- The directions of the legs there. -/
def endDirection (σ : Bool) (e : Fin (P ×ˢ Pᶜ).card) : Bool :=
  ((squeezedCells plan.isTilt_tiltMap ho).system σ false).outgoing (FiveCells.outer false e)

/-- **The ends at the bottom of the two drawings.** -/
def IsDrawable.planBottom : Boundary (γ.component 1).FullSubcategory :=
  hd.planBoundary (endColour c N hN g hg ho σ) (endDirection ho σ) false

/-- **The ends at the top of the two drawings.** -/
def IsDrawable.planTop : Boundary (γ.component 1).FullSubcategory :=
  hd.planBoundary (endColour c N hN g hg ho σ) (endDirection ho σ) true

/-- **The two drawings of a pattern.** -/
theorem isDrawnBy_labelled (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular) (i : Bool) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
      ((bands ht).shape.turnedRead E) (plan.cuts P spotOf i)
      (((squeezedCells plan.isTilt_tiltMap ho).labelling σ g hg i).data c N hN)
      (hd.planBottom c N hN g hg ho) (hd.planTop c N hN g hg ho) :=
  isDrawnBy hd ho (hreg i)
    (fun _ hk _ hk' _ _ hu _ hq e =>
      eq_of_read_square_eq ht ho hd.coreTilt hd.steep hord hclear hk hk' hu hq e)
    (fun e => FiveCells.obj_outer _ σ g hg c N hN i false e)
    fun e => FiveCells.outgoing_outer _ σ i false e

end PatternPlan

namespace PatternPlan

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d) (hS : S.IsGModular)
  {plan : PatternPlan} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
  {ht : plan.IsTurning} {E : EndTurns} {σ : Bool}

/-- **The ball of a plan from the values of its drawings**: the pattern has its ball as soon as
these values differ by the dimension of the colour of its edge. -/
theorem hasMoveBall_plan_of_presentedVal {a b : Fin 5} (hab : a < b)
    (hd : plan.IsDrawable {a, b} spotOf σ ht E)
    (ho : ∀ m, plan.places m ∈ ({a, b} : Finset (Fin 5)) ↔ layerSide m = false)
    (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (_ : (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord
        hclear hreg true).drawing.presentedVal (GModular.isModular_neutral hS).1.2
          (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) =
      colourDim (k := k) c (g a b) •
        (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord
          hclear hreg false).drawing.presentedVal (GModular.isModular_neutral hS).1.2
          (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _)),
      HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
        (GModular.isModular_neutral hS) σ {a, b} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro hval
  have htail := fun i => freeTail_system hd ho (fun i =>
    ((squeezedCells plan.isTilt_tiltMap ho).labelling σ g hg i).data c
      (NeutralBraiding.ofCrossed S) (fun h => h))
    (fun i i' e => FiveCells.obj_outer _ σ g hg c (NeutralBraiding.ofCrossed S) (fun h => h)
      i i' e) false i
  obtain ⟨hstr, hcou⟩ := (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd
    ho hord hclear hreg false).freeTail_notMem_squash (isColumnedBy hd ho)
      (fun c _ hu => spaceChart_leg_mem_core hd ho (i := false) c hu)
      ((bands ht).shape.turnedRead_turnedChart E)
  refine (squeezedCells plan.isTilt_tiltMap ho).hasMoveBall σ isCompact_ballSpace hreg
    (germ_squeezedCells plan.isTilt_tiltMap ho) _ _
    (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) _
    (fun i x q _ => (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho
      hord hclear hreg i).drawing_upright x q)
    (planChart ht E) (planDomain ht E) (isSpaceChart_planChart ht E)
    (column_subset_planDomain ht E) (mapsTo_planChart ht E) _ hstr hcou
    (fun i => by
      rw [htail i]
      exact TetraSystem.IsDrawnBy.image_spaceFigure_squash _ (isColumnedBy hd ho)
        (fun c _ hu => spaceChart_leg_mem_core hd ho (i := i) c hu)
        ((bands ht).shape.contDiff_turnedChart E) ((bands ht).shape.turnedChart_turnedRead E)
        fun t _ hq => turnedChart_readSquare_mem_core hd ho (i := i) t hq) ?_
  rw [SurgeryHQFT.prod_edgesOn_pair _ hab, SurgeryHQFT.prod_edgesOn_compl_pair _ hab, one_smul]
  exact hval

/-- **The ball of a plan**: the pattern has its ball as soon as the slab values of the two
drawings from the bottom to the top differ by the dimension of the colour of its edge. -/
theorem hasMoveBall_plan {a b : Fin 5} (hab : a < b)
    (hd : plan.IsDrawable {a, b} spotOf σ ht E)
    (ho : ∀ m, plan.places m ∈ ({a, b} : Finset (Fin 5)) ↔ layerSide m = false)
    (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (W : Bool → Finset (ℝ × ℝ)) (L : Bool → Set ℝ)
      (_ : ∀ i, (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord
        hclear hreg i).drawing.IsLevelled (W i) (L i))
      (R R' : ∀ i, (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho
        hord hclear hreg i).drawing.Row)
      (_ : ∀ i, (R i).height = 0) (_ : ∀ i, (R' i).height = 1)
      (u w : List ((S.grading.component 1).FullSubcategory × Bool))
      (eu : ∀ i, (R i).word = u) (ew : ∀ i, (R' i).word = w)
      (f : Bool → (listObj signedObj u ⟶ listObj signedObj w))
      (_ : ∀ i, Diagram.HasSlabValue (GModular.isModular_neutral hS).1.2
        (isDrawnBy_labelled c (NeutralBraiding.ofCrossed S) (fun h => h) g hg hd ho hord hclear
          hreg i).drawing (W i) (L i) (R i) (R' i)
        ((castIso signedObj (eu i)).hom ≫ f i ≫ (castIso signedObj (ew i)).inv))
      (_ : f true = colourDim (k := k) c (g a b) • f false),
      HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h)
        (GModular.isModular_neutral hS) σ {a, b} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro W L hlev R R' hR hR' u w eu ew f hf hrel
  exact hasMoveBall_plan_of_presentedVal S c g hg hS hab hd ho hord hclear hreg
    (Diagram.presentedVal_smul_of_slabValues _ (hd.isCentred_planBoundary _ _ _)
      (hd.isCentred_planBoundary _ _ _) (hlev false) (hlev true) (hR false) (hR' false) (hR true)
      (hR' true) (eu false) (ew false) (eu true) (ew true) (hf false) (hf true) hrel)

end PatternPlan

end DefectTQFT.MoveBall

end
