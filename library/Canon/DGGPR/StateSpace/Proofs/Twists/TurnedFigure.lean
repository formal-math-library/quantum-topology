/-
The figure of a moved filling which shows a turn in a column.
-/
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnSpin
import Canon.DGGPR.StateSpace.Proofs.Twists.CouponColumn
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedFilling
import Canon.DGGPR.StateSpace.Proofs.Twists.SlabTurn

/-!
# Moved fillings which show a turn in a column

If near the graph a diffeomorphism of the handlebody is a map of space which is the turn of the
block over the middle part of a row in the coordinates of a column and the identity elsewhere,
then the moved filling is the rest of the graph and, in the column, the coupon followed by the
turn.

## Main results

* `FieldTheoryResults.DGGPR.image_map_rowFigure_eq_turnedColumn`.
* `FieldTheoryResults.DGGPR.figure_movedFilling_eq_turnedColumn`.
* `FieldTheoryResults.DGGPR.slabTurn_couponColumn_eventuallyEq`: in a column the turn about a line is the turn
  of the block.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle)
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo figureMap_map turnAngle turnRatio layer_pos)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- Over the middle of the block the turn about a line is, in the column, the turn of the block. -/
theorem slabTurn_couponColumn {A h : ℝ → ℝ} {m : ℝ}
    (hA : ∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), A y = m + 4 / 5 * (y - 5 / 8)) {q : ℝ × ℝ × ℝ}
    (h1 : |q.1 - 1 / 2| < 1 / 100) (h2 : |q.2.1 - 5 / 8| < 7 / 100) (h3 : 4 / 9 ≤ q.2.2) :
    slabTurn m (couponColumn A h q) = couponColumn A h (columnSpin (layerAngle h) q) := by
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h2
  have hs : shearPlace q = q.2.1 := shearPlace_of_ge h3
  have hx : A (shearPlace q) = m + 4 / 5 * (q.2.1 - 5 / 8) := by
    rw [hs, hA _ ⟨by linarith, by linarith⟩]
  rw [columnSpin, if_pos (h2.trans (by norm_num))]
  simp only [layerAngle, show (1 + (2 * q.2.2 - 1)) / 2 = q.2.2 by ring]
  set α := turnAngle (-(17 / 10)) (-(13 / 10)) (h q.2.2) with hα
  set u := (q.2.1 - 5 / 8) * Real.cos α + (q.1 - 1 / 2) / 4 * Real.sin α with hu
  have hub : |u| ≤ 3 / 40 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1' : |(q.1 - 1 / 2) / 4| ≤ 1 / 400 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (q.2.1 - 5 / 8), abs_nonneg ((q.1 - 1 / 2) / 4),
      Real.abs_cos_le_one α, Real.abs_sin_le_one α]
  obtain ⟨u1, u2⟩ := abs_le.1 hub
  have hs' : ∀ a : ℝ, shearPlace (a, 5 / 8 + u, q.2.2) = 5 / 8 + u := fun a => shearPlace_of_ge h3
  have hx' : A (5 / 8 + u) = m + 4 / 5 * u := by
    rw [hA _ ⟨by linarith, by linarith⟩]
    ring
  rw [couponColumn, slabTurn, if_pos (by
    show |A (shearPlace q) - m| < 1 / 10
    rw [hx, abs_lt]
    constructor <;> linarith)]
  dsimp only
  rw [show ((5 / 8 : ℝ) + (q.2.1 - 5 / 8) * Real.cos α + (q.1 - 1 / 2) / 4 * Real.sin α) =
    5 / 8 + u by rw [hu]; ring, couponColumn, hs', hx', hx, ← hα]
  have hl := layer_pos.ne'
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [turnRatio, hu]
    field_simp
    ring
  · simp only [turnRatio]
    field_simp
    ring

/-- **Near the straight ribbons over a row the turn about a line is the turn of the block**, when
each is well inside the block or far from the line. -/
theorem slabTurn_couponColumn_eventuallyEq {g : ℕ} {A h : ℝ → ℝ} (hc : IsColumn g A h) {m : ℝ}
    (hA : ∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10), A y = m + 4 / 5 * (y - 5 / 8)) {b t : ℝ}
    (hb : |b - 5 / 8| ≤ 1 / 16 ∨ 1 / 10 < |b - 5 / 8| ∧ 1 / 10 < |A b - m|) (ht : 4 / 9 < t) :
    (slabTurn m ∘ couponColumn A h) =ᶠ[𝓝 (1 / 2, b, t)]
      (couponColumn A h ∘ columnSpin (layerAngle h)) := by
  have hcd : ContinuousAt (couponColumn A h) (1 / 2, b, t) :=
    (contDiff_couponColumn hc.contDiff_abscissa hc.contDiff_level).continuous.continuousAt
  rcases hb with hb | ⟨hS, hfar⟩
  · have o1 : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - 1 / 2| := by fun_prop
    have o2 : Continuous fun q : ℝ × ℝ × ℝ => |q.2.1 - 5 / 8| := by fun_prop
    filter_upwards [(isOpen_lt o1 continuous_const).mem_nhds
        (show |((1 / 2 : ℝ), b, t).1 - 1 / 2| < 1 / 100 by norm_num),
      (isOpen_lt o2 continuous_const).mem_nhds
        (show |((1 / 2 : ℝ), b, t).2.1 - 5 / 8| < 7 / 100 from hb.trans_lt (by norm_num)),
      (isOpen_lt continuous_const continuous_snd.snd).mem_nhds
        (show (4 / 9 : ℝ) < ((1 / 2 : ℝ), b, t).2.2 from ht)] with q q1 q2 q3
    exact slabTurn_couponColumn hA q1 q2 q3.le
  · have hT := slabTurn_eventuallyEq (m := m) (q := couponColumn A h (1 / 2, b, t))
      (Or.inl (show 1 / 10 < |A (shearPlace ((1 / 2 : ℝ), b, t)) - m| by
        rwa [shearPlace_of_ge (p := ((1 / 2 : ℝ), b, t)) ht.le]))
    filter_upwards [hcd.eventually hT,
      columnSpin_eventuallyEq_of_far (ang := layerAngle h) (p := (1 / 2, b, t)) hS] with q hq hq'
    exact hq.trans (congrArg (couponColumn A h) hq').symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of the column over a coupon followed by straight ribbons. -/
theorem fst_mem_columnFigure {Y : FreeMonoidalCategory (C × Bool)}
    {f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (columnFigure ((RibbonDiagramB.coupon _ Y f).comp (RibbonDiagramB.id Y))).1) :
    z.1.2.2 ≤ 1 / 2 ∨ 1 ≤ z.1.2.2 ∨
      ∃ b ∈ rowSpots Y, ∃ t ∈ Ioo (1 / 2 : ℝ) 1, z.1 = (1 / 2, b.1, t) := by
  obtain ⟨(⟨z₀, ⟨a, ha, -⟩, -⟩ | (⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩)) | ⟨z₀, hz₀, rfl⟩, -⟩ := hz
  · simp [RibbonDiagramB.boundary, Boundary.empty] at ha
  · refine Or.inl ?_
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    linarith [(fst_mem_coupon f).1 z₀ hz₀]
  · obtain ⟨a, ha, s, hs, x, -, y, -, w, rfl⟩ := hz₀
    obtain ⟨b, hb, rfl⟩ := (mem_boundary_iff Y a).1 ha
    simp only [squeeze, level, if_true]
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · exact Or.inl (by norm_num)
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · exact Or.inr (Or.inl (by norm_num))
    exact Or.inr (Or.inr ⟨b, hb, (1 + s) / 2, ⟨by linarith, by linarith⟩, rfl⟩)
  · obtain ⟨-, -, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary Y) hz₀
    refine Or.inr (Or.inl ?_)
    simp only [shift]
    linarith [ht.1]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of a row are well inside the block or well outside it. -/
theorem abs_rowSpot_sub {L P R : FreeMonoidalCategory (C × Bool)}
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5)) {b : ℝ × C × Bool}
    (hb : b ∈ rowSpots (L.tensor (P.tensor R))) :
    |b.1 - 5 / 8| ≤ 3 / 40 ∨ 1 / 10 < |b.1 - 5 / 8| := by
  simp only [rowSpots_tensor, List.mem_append, List.mem_map, List.map_append] at hb
  rcases hb with ⟨c, hc, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  · exact Or.inr (lt_abs.2 (Or.inr (by dsimp only; linarith [(rowSpots_mem hc).2])))
  · obtain ⟨h1, h2⟩ := hP c hc
    exact Or.inl (abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩)
  · exact Or.inr (lt_abs.2 (Or.inl (by dsimp only; linarith [(rowSpots_mem hc).1])))

variable {g : ℕ} {s : Shrink} {row : List (C × Bool)} {X : Fin (g + 1) → C}
  {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)} {A h : ℝ → ℝ} {ψ : HandlebodyDiffeo g}
  {hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ}
  {hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w}

/-- **The row, turned in space.** A map of space which is the turn of the block in a column near
the straight ribbons and the identity elsewhere keeps the row in the solid and carries it to the
rest of the graph and the column with a turn. -/
theorem image_map_rowFigure_eq_turnedColumn (hc : IsColumn g A h)
    (L P R : FreeMonoidalCategory (C × Bool))
    (hY : RibbonDiagramB.ends (L.tensor (P.tensor R)) = fillingRow g row X)
    (hA : (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
      fillingLegs g s row X)
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5))
    {ang : ℝ → ℝ} (hang : IsRestingAngle ang) {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hrest : ∀ q : ℝ × ℝ × ℝ, q.2.1 ≤ -(9 / 5) ∨ -(5 / 4) ≤ q.2.1 → T =ᶠ[𝓝 q] id)
    (hout : ∀ z ∈ (columnRest g s row X φ A h).1, T =ᶠ[𝓝 z.1] id)
    (hmid : ∀ b ∈ rowSpots (L.tensor (P.tensor R)), ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      (T ∘ couponColumn A h) =ᶠ[𝓝 (1 / 2, b.1, t)] (couponColumn A h ∘ columnSpin ang))
    (hdiff : ∀ z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1, DifferentiableAt ℝ T z.1) :
    (∀ z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1, T z.1 ∈ Handlebody.openSolid g) ∧
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
          (((rowCubeFigure g row X φ).map (rowMap g s)).map T) =
        Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
          Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
            ((turnedColumn L P R (φ ≫ (rowObjIso _ hY).hom) ang).map (couponColumn A h)) := by
  set col := couponColumn A h with hcol
  let f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R)) :=
    φ ≫ (rowObjIso (L.tensor (P.tensor R)) hY).hom
  set S := columnSpin ang
  let E := columnFigure ((RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).comp
    (RibbonDiagramB.id (L.tensor (P.tensor R))))
  have hrow := rowFigure_eq_column (φ := φ) hc (L.tensor (P.tensor R)) hY hA
  have hturn : turnedColumn L P R f ang = E.map S :=
    turnedColumn_eq_map_columnSpin hang L P R hP f
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := hc.level_values
  have hmono := hc.strictMono_level
  have hcold : Differentiable ℝ col :=
    (contDiff_couponColumn hc.contDiff_abscissa hc.contDiff_level).differentiable (by simp)
  have hF : ((rowCubeFigure g row X φ).map (rowMap g s)).1 =
      (columnRest g s row X φ A h).1 ∪ (E.map col).1 := by
    rw [map_couponColumn hc.contDiff_abscissa hc.contDiff_level hc.deriv_level_pos, hA, y2, y5]
    exact fst_rowFigure_eq_column hc
  -- the turn in the column
  have hST : ∀ z ∈ E.1, DifferentiableAt ℝ S z.1 ∧ (T ∘ col) =ᶠ[𝓝 z.1] (col ∘ S) := by
    intro z hz
    have rest : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 1 / 2 ∨ 1 ≤ p.2.2 →
        DifferentiableAt ℝ S p ∧ (T ∘ col) =ᶠ[𝓝 p] (col ∘ S) := fun p hp => by
      have e := columnSpin_eventuallyEq_of_rest (ang := ang) hang hp
      refine ⟨differentiableAt_id.congr_of_eventuallyEq e, ?_⟩
      have hT : T =ᶠ[𝓝 (col p)] id := hrest _ (by
        rcases hp with hp | hp
        · exact Or.inl (y3 ▸ hmono.monotone hp)
        · exact Or.inr (y4 ▸ hmono.monotone hp))
      filter_upwards [e, (hcold p).continuousAt.eventually hT] with q hq hq'
      exact hq'.trans (congrArg col hq).symm
    rcases fst_mem_columnFigure hz with hp | hp | ⟨b, hb, t, ht, e⟩
    · exact rest _ (Or.inl hp)
    · exact rest _ (Or.inr hp)
    · rw [e]
      refine ⟨differentiableAt_columnSpin hang ?_, hmid b hb t ht⟩
      rcases abs_rowSpot_sub hP hb with h' | h'
      · exact Or.inl (h'.trans_lt (by norm_num))
      · exact Or.inr h'
  have hmap : ((E.map col).map T).1 = ((E.map S).map col).1 := by
    rw [figureMap_map fun z hz => ⟨hcold _, hdiff (col z.1, _, _, z.2.2.2) (hF.ge (Or.inr
        ⟨z, hz, rfl⟩))⟩, figureMap_map fun z hz => ⟨(hST z hz).1, hcold _⟩]
    refine image_congr fun z hz => ?_
    rw [(hST z hz).2.eq_of_nhds, (hST z hz).2.fderiv_eq]
  have hrestT : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (T z.1,
      fderiv ℝ T z.1 z.2.1, fderiv ℝ T z.1 z.2.2.1, z.2.2.2)) ''
      (columnRest g s row X φ A h).1 = (columnRest g s row X φ A h).1 := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    rw [(hout z hz).eq_of_nhds, (hout z hz).fderiv_eq, fderiv_id]
    rfl
  -- the points of the turned graph stay inside
  have hsolid : ∀ z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1,
      T z.1 ∈ Handlebody.openSolid g := by
    intro z hz
    rcases hF.le hz with hz' | ⟨z₀, hz₀, rfl⟩
    · rw [(hout z hz').eq_of_nhds]
      obtain ⟨z₁, hz₁, rfl⟩ := hz
      exact ((mem_rowNhd_of_mem_rowCubeFigure s).1 z₁ hz₁).2
    · show T (col z₀.1) ∈ _
      rw [show T (col z₀.1) = col (S z₀.1) from (hST z₀ hz₀).2.eq_of_nhds]
      refine hc.mapsTo_openSolid (columnSlab_subset_column ?_)
      refine (columnSpin_slab ?_ hang).2 hz₀.2
      rcases fst_mem_columnFigure hz₀ with hp | hp | ⟨b, hb, t, -, e⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · rw [e]
        exact Or.inr (Or.inr ⟨rfl, Ioo_subset_Icc_self (rowSpots_mem hb)⟩)
  refine ⟨hsolid, ?_⟩
  rw [hturn]
  -- the coupon is fixed
  have hco : ∀ w ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).2,
      ((T ∘ w.1, w.2) : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) = w := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    refine Prod.ext (funext fun q => ?_) rfl
    show T (rowMap g s (Handlebody.handleSquare g q)) = rowMap g s (Handlebody.handleSquare g q)
    refine (hrest _ (Or.inl ?_)).eq_of_nhds
    have hq := q.2.2
    rw [rowMap_of_le g s (p := Handlebody.handleSquare g q) rfl
      (by simp only [Handlebody.handleSquare]; linarith [hq.2])]
    simp only [Handlebody.handleSquare]
    linarith [hq.1, hq.2]
  have hEcoup : ∀ w ∈ E.2, ((S ∘ w.1, w.2) : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) = w := by
    intro w hw
    refine Prod.ext (funext fun q => (columnSpin_eventuallyEq_of_rest hang
      (Or.inl ?_)).eq_of_nhds) rfl
    change w ∈ _ ∪ _ at hw
    rcases hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩
    · simp only [Function.comp_apply, squeeze, level, Bool.false_eq_true, if_false]
      linarith [(fst_mem_coupon f).2 w₀ hw₀ q]
    · exact absurd hw₀ (notMem_empty w₀)
  have h2 : ((rowCubeFigure g row X φ).map (rowMap g s)).map T =
      ((((rowCubeFigure g row X φ).map (rowMap g s)).map T).1,
        ((rowCubeFigure g row X φ).map (rowMap g s)).2) := by
    refine Prod.ext rfl ?_
    exact (image_congr hco).trans (image_id' _)
  have h3 : (E.map S).map col = (((E.map S).map col).1, (E.map col).2) := by
    refine Prod.ext rfl ?_
    show _ '' (_ '' E.2) = _ '' E.2
    rw [image_congr hEcoup, image_id']
  rw [h2, h3]
  refine Prod.ext ?_ ?_
  · show _ '' ((((rowCubeFigure g row X φ).map (rowMap g s)).map T).1) =
      _ '' (columnRest g s row X φ A h).1 ∪ _ '' ((E.map S).map col).1
    rw [← image_union, ← hmap]
    conv_lhs => rw [show (((rowCubeFigure g row X φ).map (rowMap g s)).map T).1 =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (T z.1,
        fderiv ℝ T z.1 z.2.1, fderiv ℝ T z.1 z.2.2.1, z.2.2.2)) ''
        ((rowCubeFigure g row X φ).map (rowMap g s)).1 from rfl, hF, image_union, hrestT]
    rfl
  · exact (congrArg Prod.snd hrow :)

/-- **A moved filling with a turn in a column** is the rest of the graph and the column with a
turn. -/
theorem figure_movedFilling_eq_turnedColumn (hc : IsColumn g A h)
    (L P R : FreeMonoidalCategory (C × Bool))
    (hY : RibbonDiagramB.ends (L.tensor (P.tensor R)) = fillingRow g row X)
    (hA : (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
      fillingLegs g s row X)
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5))
    {ang : ℝ → ℝ} (hang : IsRestingAngle ang) {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hrest : ∀ q : ℝ × ℝ × ℝ, q.2.1 ≤ -(9 / 5) ∨ -(5 / 4) ≤ q.2.1 → T =ᶠ[𝓝 q] id)
    (hout : ∀ z ∈ (columnRest g s row X φ A h).1, T =ᶠ[𝓝 z.1] id)
    (hmid : ∀ b ∈ rowSpots (L.tensor (P.tensor R)), ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      (T ∘ couponColumn A h) =ᶠ[𝓝 (1 / 2, b.1, t)] (couponColumn A h ∘ columnSpin ang))
    (hdiff : ∀ z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1, DifferentiableAt ℝ T z.1)
    (hψT : ∀ z ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).1,
      (ψ ∘ Handlebody.ofSpace g) =ᶠ[𝓝 z.1] (Handlebody.ofSpace g ∘ T))
    (hψc : ∀ w ∈ ((rowCubeFigure g row X φ).map (rowMap g s)).2, ∀ q,
      ψ (Handlebody.ofSpace g (w.1 q)) = Handlebody.ofSpace g (T (w.1 q))) :
    (movedFilling g s row X φ ψ hψ hfix).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
        Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
          ((turnedColumn L P R (φ ≫ (rowObjIso _ hY).hom) ang).map (couponColumn A h)) := by
  obtain ⟨hsolid, e⟩ := image_map_rowFigure_eq_turnedColumn (φ := φ) hc L P R hY hA hP hang
    hrest hout hmid hdiff
  rw [figure_movedFilling_space (T := T)
    (fun z hz => ⟨hdiff z hz, hsolid z hz, hψT z hz⟩) hψc, e]

end FieldTheoryResults.DGGPR

end
