/-
The balls of the plans with one colour of faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBallMirror
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.System

/-!
# The ball of a plan with one colour

The column of a drawable plan draws the two sides of its pattern for any colour of the faces and
any five coupons, one for each missed vertex.  So the pattern has a ball as soon as the values of
the two drawings are in a given ratio, and by reflection the opposite sign has one too.

## Main definitions

* `FieldTheoryResults.Orbifold.cellData F σ X g i`: one colour and five coupons on a side.
* `FieldTheoryResults.Orbifold.HasColouredBall hθ X σ P g r₀ r₁`: the existence of the ball.

## Main results

* `FieldTheoryResults.Orbifold.hasColouredBall_plan`, `FieldTheoryResults.Orbifold.hasColouredBall_plan_mirror`: the
  balls of a plan, from the values of its drawings.
-/

open Set Filter Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open DGGPR.Spanning (column columnSlab)
open DefectTQFT DefectTQFT.MoveBall DefectTQFT.MoveBall.PatternPlan
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One colour `X` and the coupon `g l` at the cell that misses `l`, on a side of five cells. -/
def cellData {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ : Bool) (X : C)
    (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)) (i : Bool) : (F.system σ i).DualData C :=
  constData (T := F.system σ i) X fun t => g (missed P i t)

variable [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {k : Type w} [Semiring k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- **A pattern has a ball with one colour**: in the first system the tetrahedra miss the places
in `P`, in the second the others; the signs alternate with the missing place, beginning with `σ`;
the faces have the colour `X` and the cell that misses `l` has the coupon `g l`; `r₁` times the
drawing of the second system is `r₀` times that of the first. -/
def HasColouredBall (X : C) (σ : Bool) (P : Finset (Fin 5)) (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X))
    (r₀ r₁ : k) : Prop :=
  ∃ (l : ℕ) (M : ModelBall C Bool l) (miss : ∀ i, Fin (M.system i).card ↪ Fin 5),
    M.FiveCoordinates miss ∧ range (miss false) = (P : Set (Fin 5)) ∧
    range (miss true) = (P : Set (Fin 5))ᶜ ∧
    (∀ i t, (M.system i).positive t =
      xor σ (bif i then decide (Odd (miss i t : ℕ)) else decide (Even (miss i t : ℕ)))) ∧
    (∀ i, M.data i = constData X fun t => g (miss i t)) ∧
    r₁ • (M.drawing true).presentedVal hθ M.isCentred_bottom M.isCentred_top =
      r₀ • (M.drawing false).presentedVal hθ M.isCentred_bottom M.isCentred_top

variable {hθ}

/-- **The ball read backwards** is that of the opposite pattern. -/
theorem HasColouredBall.compl {X : C} {σ : Bool} {P : Finset (Fin 5)}
    {g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)} {r₀ r₁ : k}
    (h : HasColouredBall hθ X σ P g r₀ r₁) : HasColouredBall hθ X (!σ) Pᶜ g r₁ r₀ := by
  obtain ⟨l, M, miss, hM, h₀, h₁, hpos, hdata, hrel⟩ := h
  refine ⟨l, M.reindex not, fun i => miss (!i), hM.reindex not, ?_, ?_, fun i t => ?_,
    fun i => hdata (!i), hrel.symm⟩
  · simp only [Finset.coe_compl]
    exact h₁
  · simp only [Finset.coe_compl, compl_compl]
    exact h₀
  · refine (hpos (!i) t).trans ?_
    cases i <;> cases σ <;> simp [← Nat.not_even_iff_odd] <;> rfl

variable (hθ) {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)}

/-- **Five cells with one column make a coloured ball.** -/
theorem hasColouredBall_fiveCells (F : FiveCells K P) (σ : Bool) (X : C)
    (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X)) {r₀ r₁ : k} (hK : IsCompact K)
    (hreg : ∀ i, (F.system σ i).IsInnerRegular)
    (hgerm : ∀ a ∈ P, ∀ b ∉ P, ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
      cellChart (F.cell a) (TetraSystem.inward (TetraSystem.place a b) w.1 w.2.1 w.2.2) =
        cellChart (F.cell b) (TetraSystem.inward (TetraSystem.place b a) w.1 w.2.1 w.2.2))
    (bottom top : Boundary C) (hbottom : bottom.IsCentred) (htop : top.IsCentred)
    (drawing : Bool → Diagram bottom top)
    (hupright : ∀ i x, ∀ q ∈ unitSquare, ((drawing i).plaque x q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((drawing i).plaque x) q (0, 1) = (0, 0, s))
    (chart : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (domain : Set (ℝ × ℝ × ℝ))
    (hchart : IsSpaceChart (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      chart domain)
    (hcolumn : column ⊆ domain) (hinterior : MapsTo chart domain (interior K))
    (rest : Set (Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) × Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C))
    (hstrands : ∀ z ∈ rest.1, z.1 ∉ chart '' columnSlab)
    (hcoupons : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ chart '' column)
    (hfigure : ∀ i, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (cellData F σ X g i).spaceFigure =
      rest ⊔ Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) chart
        (RT.drawingColumn bottom top (drawing i).figure))
    (hvalue : r₁ • (drawing true).presentedVal hθ hbottom htop =
      r₀ • (drawing false).presentedVal hθ hbottom htop) :
    HasColouredBall hθ X σ P g r₀ r₁ := by
  let M : ModelBall C Bool (P ×ˢ Pᶜ).card :=
    { space := K
      isCompact_space := hK
      system := F.system σ
      outer := FiveCells.outer
      outer_injective := FiveCells.outer_injective
      mate_eq_none_iff := F.mate_eq_none_iff σ
      cell_outer := F.cell_outer σ
      germ_outer := fun i i' m => by
        have key : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, 0 ≤ w.2.2 →
            cellChart (F.cell (missed P false (FiveCells.outer false m).1))
                (TetraSystem.inward (FiveCells.outer false m).2 w.1 w.2.1 w.2.2) =
              cellChart (F.cell (missed P true (FiveCells.outer true m).1))
                (TetraSystem.inward (FiveCells.outer true m).2 w.1 w.2.1 w.2.2) := by
          simp only [FiveCells.outer, missed_slot, Bool.not_false, Bool.not_true]
          exact hgerm _ (freeEnd_mem P false m) _ (freeEnd_not_mem P false m)
        cases i <;> cases i'
        exacts [Eventually.of_forall fun w _ => rfl, key,
          key.mono fun w h hw => (h hw).symm, Eventually.of_forall fun w _ => rfl]
      outgoing_outer := F.outgoing_outer σ
      isInnerRegular := hreg
      data := cellData F σ X g
      obj_outer := fun _ _ _ => rfl
      bottom := bottom
      top := top
      isCentred_bottom := hbottom
      isCentred_top := htop
      drawing := drawing
      drawing_upright := hupright
      chart := chart
      domain := domain
      isSpaceChart := hchart
      column_subset := hcolumn
      mapsTo_chart := hinterior
      rest := rest
      rest_strands := hstrands
      rest_coupons := hcoupons
      figure_eq := hfigure }
  refine ⟨_, M, fun i => (missed P i).toEmbedding,
    ⟨fun i t t' y y' => F.cell_eq_iff i _ (missed_mem P i t) _ (missed_mem P i t') y y', ?_,
      fun i t y => ?_⟩,
    range_missed P false, (range_missed P true).trans (Finset.coe_compl P),
    fun i t => rfl, fun i => rfl, hvalue⟩
  · intro i i' t t' y y' e hf
    cases i <;> cases i'
    · exact (F.cell_eq_iff false _ (missed_mem P false t) _ (missed_mem P false t') y y').1 e
    · exact F.point_eq_of_cell_eq _ (missed_mem P false t) _
        (Finset.mem_compl.1 (missed_mem P true t')) y y' e hf
    · refine (F.point_eq_of_cell_eq _ (missed_mem P false t') _
        (Finset.mem_compl.1 (missed_mem P true t)) y' y e.symm ?_).symm
      exact congrArg Subtype.val e ▸ hf
    · exact (F.cell_eq_iff true _ (missed_mem P true t) _ (missed_mem P true t') y y').1 e
  · refine (F.mem_frontier_iff i _ (missed_mem P i t) y).trans
      (exists_congr fun l => and_congr_left' (not_congr ?_))
    show l ∈ sideSet P i ↔ l ∈ range (missed P i)
    rw [range_missed]
    rfl

variable {plan : PatternPlan} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3} {ht : plan.IsTurning}
  {E : EndTurns} {σ : Bool} (hd : plan.IsDrawable P spotOf σ ht E)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (X : C) (g : Fin 5 → (X ⊗ X ⟶ X ⊗ X))

/-- The ends of the drawings of a plan with one colour. -/
abbrev planEnd (top : Bool) : Boundary C :=
  hd.planBoundary (fun _ => X) (endDirection ho σ) top

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The two drawings of a pattern with one colour.** -/
theorem isDrawnBy_cellData (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular) (i : Bool) :
    ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
      ((bands ht).shape.turnedRead E) (plan.cuts P spotOf i)
      (cellData (squeezedCells plan.isTilt_tiltMap ho) σ X g i)
      (planEnd hd ho X false) (planEnd hd ho X true) :=
  isDrawnBy hd ho (hreg i)
    (fun _ hk _ hk' _ _ hu _ hq e =>
      eq_of_read_square_eq ht ho hd.coreTilt hd.steep hord hclear hk hk' hu hq e)
    (fun _ => rfl) fun e => FiveCells.outgoing_outer _ σ i false e

/-- **The ball of a plan from the values of its drawings.** -/
theorem hasColouredBall_plan (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular) {r₀ r₁ : k}
    (hval : r₁ • (isDrawnBy_cellData hd ho X g hord hclear hreg true).drawing.presentedVal hθ
        (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) =
      r₀ • (isDrawnBy_cellData hd ho X g hord hclear hreg false).drawing.presentedVal hθ
        (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _)) :
    HasColouredBall hθ X σ P g r₀ r₁ := by
  have htail := fun i => freeTail_system hd ho
    (cellData (squeezedCells plan.isTilt_tiltMap ho) σ X g) (fun _ _ _ => rfl) false i
  obtain ⟨hstr, hcou⟩ := (isDrawnBy_cellData hd ho X g hord hclear hreg
    false).freeTail_notMem_squash (isColumnedBy hd ho)
      (fun c _ hu => spaceChart_leg_mem_core hd ho (i := false) c hu)
      ((bands ht).shape.turnedRead_turnedChart E)
  exact hasColouredBall_fiveCells hθ (squeezedCells plan.isTilt_tiltMap ho) σ X g
    isCompact_ballSpace hreg (germ_squeezedCells plan.isTilt_tiltMap ho) _ _
    (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) _
    (fun i x q _ => (isDrawnBy_cellData hd ho X g hord hclear hreg i).drawing_upright x q)
    (planChart ht E) (planDomain ht E) (isSpaceChart_planChart ht E)
    (column_subset_planDomain ht E) (mapsTo_planChart ht E) _ hstr hcou
    (fun i => by
      rw [htail i]
      exact TetraSystem.IsDrawnBy.image_spaceFigure_squash _ (isColumnedBy hd ho)
        (fun c _ hu => spaceChart_leg_mem_core hd ho (i := i) c hu)
        ((bands ht).shape.contDiff_turnedChart E) ((bands ht).shape.turnedChart_turnedRead E)
        fun t _ hq => turnedChart_readSquare_mem_core hd ho (i := i) t hq) hval

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **The two mirrored drawings of a pattern with one colour**, from the top to the bottom. -/
theorem isDrawnBy_cellData_mirror (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
    (hreg' : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular)
    (i : Bool) :
    ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsDrawnBy
      (turnedReadMirror ht E) (plan.cuts P spotOf i)
      (cellData (squeezedCells plan.isTilt_tiltMap ho).mirror (!σ) X g i)
      (planEnd hd ho X true) (planEnd hd ho X false) :=
  (squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
    (isDrawnBy_cellData hd ho X g hord hclear hreg i) (hreg' i) _ fun _ => rfl

/-- **The ball of a plan for the opposite sign from the values of its drawings.** -/
theorem hasColouredBall_plan_mirror (hord : plan.IsOrdered) (hclear : plan.IsClear)
    (hreg : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsInnerRegular)
    (hreg' : ∀ i, ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular)
    {r₀ r₁ : k}
    (hval : r₁ • (isDrawnBy_cellData_mirror hd ho X g hord hclear hreg hreg'
        true).drawing.presentedVal hθ
        (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) =
      r₀ • (isDrawnBy_cellData_mirror hd ho X g hord hclear hreg hreg'
        false).drawing.presentedVal hθ
        (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _)) :
    HasColouredBall hθ X (!σ) P g r₀ r₁ := by
  set F := squeezedCells plan.isTilt_tiltMap ho
  have hcol : ∀ i, (F.mirror.system (!σ) i).IsColumnedBy (turnedReadMirror ht E)
      (plan.cuts P spotOf i) (plan.fars P spotOf i) := fun i =>
    F.isColumnedBy_mirror σ i (hreg i)
      (isDrawnBy_cellData hd ho X g hord hclear hreg i).positive_map
      (fun x hx => ((isDrawnBy_cellData hd ho X g hord hclear hreg i).cut_mem x hx).1.le)
      (isColumnedBy hd ho)
  have htail : ∀ i, (cellData F.mirror (!σ) X g false).freeTail (plan.fars P spotOf false) =
      (cellData F.mirror (!σ) X g i).freeTail (plan.fars P spotOf i) := fun i => by
    refine Prod.ext ?_ rfl
    exact (F.freeTail_mirror σ false (cellData F σ X g false) _ fun _ => rfl).trans
      ((congrArg _ (congrArg Prod.fst (freeTail_system hd ho (cellData F σ X g)
        (fun _ _ _ => rfl) false i))).trans
      (F.freeTail_mirror σ i (cellData F σ X g i) _ fun _ => rfl).symm)
  obtain ⟨hstr, hcou⟩ := (isDrawnBy_cellData_mirror hd ho X g hord hclear hreg hreg'
    false).freeTail_notMem_squash (hcol false)
      (fun c _ hu => spaceChart_mirror_leg_mem_core hd ho (i := false) c hu)
      (turnedReadMirror_turnedChartMirror ht E)
  exact hasColouredBall_fiveCells hθ F.mirror (!σ) X g
    (isCompact_ballSpace.image MoveBall.mirror.continuous) hreg'
    (F.mirror_germ (germ_squeezedCells plan.isTilt_tiltMap ho)) _ _
    (hd.isCentred_planBoundary _ _ _) (hd.isCentred_planBoundary _ _ _) _
    (fun i x q _ =>
      (isDrawnBy_cellData_mirror hd ho X g hord hclear hreg hreg' i).drawing_upright x q)
    (planChartMirror ht E) (upsideDown ⁻¹' planDomain ht E)
    (planChartMirror_eq ht E ▸ isSpaceChart_mirror (isSpaceChart_planChart ht E))
    (fun _ hq => column_subset_planDomain ht E (upsideDown_mem_column.2 hq))
    (mapsTo_planChartMirror ht E) _ hstr hcou
    (fun i => by
      rw [htail i]
      exact TetraSystem.IsDrawnBy.image_spaceFigure_squash _ (hcol i)
        (fun c _ hu => spaceChart_mirror_leg_mem_core hd ho (i := i) c hu)
        (contDiff_turnedChartMirror ht E) (turnedChartMirror_turnedReadMirror ht E)
        fun t _ hq => turnedChartMirror_readSquare_mem_core hd ho (i := i) t hq) hval

end FieldTheoryResults.Orbifold

end
