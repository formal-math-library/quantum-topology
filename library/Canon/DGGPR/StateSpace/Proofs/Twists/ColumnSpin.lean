/-
A full turn about the middle part of a column, as a map of space.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapFigures
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedColumn

/-!
# The turn in a column as a map

The block over the middle part of a row lies at the places within `1/8` of `5/8` in the upper half
of the column.  The turn of this block about its axis, continued by the identity, carries the
column with straight ribbons over the coupon to the column with a turn.

## Main definitions

* `FieldTheoryResults.DGGPR.columnSpin`: the map.

## Main results

* `FieldTheoryResults.DGGPR.turnedColumn_eq_map_columnSpin`: the column with a turn is its image.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle)
open DefectTQFT.HandlebodyModel (cylinder_tensor figureMap_map)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- **The turn of the block about the place `5/8`**, by the angle `ang` at the height of the
upper half of the cube, and the identity at the places farther than `1/10`. -/
def columnSpin (ang : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if |p.2.1 - 5 / 8| < 1 / 10 then
    (1 / 2 + (p.1 - 1 / 2) * Real.cos (ang (2 * p.2.2 - 1)) -
        4 * (p.2.1 - 5 / 8) * Real.sin (ang (2 * p.2.2 - 1)),
      5 / 8 + (p.2.1 - 5 / 8) * Real.cos (ang (2 * p.2.2 - 1)) +
        (p.1 - 1 / 2) / 4 * Real.sin (ang (2 * p.2.2 - 1)), p.2.2)
  else p

variable {ang : ℝ → ℝ}

@[simp]
theorem columnSpin_height (p : ℝ × ℝ × ℝ) : (columnSpin ang p).2.2 = p.2.2 := by
  rw [columnSpin]
  split_ifs <;> rfl

/-- Away from the block the turn is the identity. -/
theorem columnSpin_eventuallyEq_of_far {p : ℝ × ℝ × ℝ} (h : 1 / 10 < |p.2.1 - 5 / 8|) :
    columnSpin ang =ᶠ[𝓝 p] id := by
  filter_upwards [(isOpen_lt continuous_const
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1 - 5 / 8|)).mem_nhds h] with q hq
  exact if_neg (not_lt.2 (le_of_lt hq))

/-- Below the upper half of the cube and above the cube the turn is the identity. -/
theorem columnSpin_eventuallyEq_of_rest (hang : IsRestingAngle ang) {p : ℝ × ℝ × ℝ}
    (h : p.2.2 ≤ 1 / 2 ∨ 1 ≤ p.2.2) : columnSpin ang =ᶠ[𝓝 p] id := by
  obtain ⟨-, δ, hδ, hr⟩ := hang
  have key : ∀ q : ℝ × ℝ × ℝ, 2 * q.2.2 - 1 ≤ δ ∨ 1 - δ ≤ 2 * q.2.2 - 1 →
      columnSpin ang q = q := fun q hq => by
    obtain ⟨hc, hs⟩ : Real.cos (ang (2 * q.2.2 - 1)) = 1 ∧ Real.sin (ang (2 * q.2.2 - 1)) = 0 := by
      rcases hq with hq | hq
      · exact ((hr _).1 hq).2
      · exact ((hr _).2 hq).2
    rw [columnSpin]
    split_ifs
    · simp [hc, hs]
    · rfl
  have hh : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  rcases h with h | h
  · filter_upwards [(isOpen_lt hh continuous_const).mem_nhds
      (show p.2.2 < (1 + δ) / 2 by linarith)] with q hq
    exact key q (Or.inl (by linarith [show q.2.2 < (1 + δ) / 2 from hq]))
  · filter_upwards [(isOpen_lt continuous_const hh).mem_nhds
      (show (2 - δ) / 2 < p.2.2 by linarith)] with q hq
    exact key q (Or.inr (by linarith [show (2 - δ) / 2 < q.2.2 from hq]))

/-- The turn is differentiable off the sides of the block. -/
theorem differentiableAt_columnSpin (hang : IsRestingAngle ang) {p : ℝ × ℝ × ℝ}
    (h : |p.2.1 - 5 / 8| < 1 / 10 ∨ 1 / 10 < |p.2.1 - 5 / 8|) :
    DifferentiableAt ℝ (columnSpin ang) p := by
  rcases h with h | h
  · have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ang (2 * p.2.2 - 1) :=
      hang.1.comp ((contDiff_const.mul contDiff_snd.snd).sub contDiff_const)
    have hc := Real.contDiff_cos.comp ht
    have hs := Real.contDiff_sin.comp ht
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 - 1 / 2 := contDiff_fst.sub contDiff_const
    have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 - 5 / 8 :=
      contDiff_snd.fst.sub contDiff_const
    refine (((contDiff_const (c := (1 / 2 : ℝ))).add (ha.mul hc) |>.sub
      ((contDiff_const (c := (4 : ℝ))).mul hb |>.mul hs)).prodMk
      ((((contDiff_const (c := (5 / 8 : ℝ))).add (hb.mul hc)).add
        ((ha.div_const 4).mul hs)).prodMk contDiff_snd.snd)).differentiable
      (by simp) p |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1 - 5 / 8|)
      continuous_const).mem_nhds h] with q hq
    exact if_pos hq
  · exact differentiableAt_id.congr_of_eventuallyEq (columnSpin_eventuallyEq_of_far h)

/-- In the block the turn is that of the block. -/
theorem columnSpin_turnBox {p : ℝ × ℝ × ℝ} (h : |p.2.1 - 1 / 2| < 2 / 5) :
    columnSpin ang (turnBox p) = turnBox (Block.tube (fun t => Block.spin 1 (ang t)) p) := by
  have hy : |(turnBox p).2.1 - 5 / 8| < 1 / 10 := by
    rw [show (turnBox p).2.1 - 5 / 8 = (p.2.1 - 1 / 2) / 4 by simp [turnBox]; ring, abs_div]
    norm_num
    linarith
  rw [columnSpin, if_pos hy]
  simp only [turnBox, show 2 * ((1 + p.2.2) / 2) - 1 = p.2.2 by ring]
  simp only [Block.tube, Block.app, Block.spin]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring

/-- Near the middle of the block the turn keeps the square. -/
theorem columnSpin_mem_unitSquare {b t : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ((columnSpin ang (1 / 2, b, t)).1, (columnSpin ang (1 / 2, b, t)).2.1) ∈ unitSquare := by
  rw [columnSpin]
  simp only [unitSquare, mem_prod, mem_Icc]
  split_ifs with h
  · obtain ⟨ha, hc⟩ := abs_lt.1 h
    have hs := abs_le.1 (Real.abs_sin_le_one (ang (2 * t - 1)))
    have hk := abs_le.1 (Real.abs_cos_le_one (ang (2 * t - 1)))
    dsimp only at ha hc ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · exact ⟨⟨by norm_num, by norm_num⟩, hb.1, hb.2⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Where the turn is the identity it keeps the points of a figure. -/
theorem image_columnSpin_eq_self {T : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)}
    (h : ∀ z ∈ T, columnSpin ang =ᶠ[𝓝 z.1] id) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (columnSpin ang z.1,
      fderiv ℝ (columnSpin ang) z.1 z.2.1, fderiv ℝ (columnSpin ang) z.1 z.2.2.1, z.2.2.2)) '' T =
      T := by
  refine (image_congr fun z hz => ?_).trans (image_id _)
  rw [(h z hz).eq_of_nhds, (h z hz).fderiv_eq, fderiv_id]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The turning layer is the straight one, turned.** -/
theorem fst_turnedLayer_eq (hang : IsRestingAngle ang) (L P R : FreeMonoidalCategory (C × Bool))
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    ((blockLayer L R ((RibbonDiagramB.boundary P).tubeFigure fun t => Block.spin 1 (ang t))).map
        (squeeze true)).1 =
      ((((RibbonDiagramB.boundary (L.tensor (P.tensor R))).cylinder).map (squeeze true)).map
        (columnSpin ang)).1 := by
  have hcst : ∀ m : Block, Differentiable ℝ (Block.tube fun _ => m) := fun m =>
    (Block.contDiff_tube_const m).differentiable (by simp)
  have hsq : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  have hQ : ContDiff ℝ ∞ fun t => Block.spin 1 (ang t) := by
    have hc := Real.contDiff_cos.comp hang.1
    have hs := Real.contDiff_sin.comp hang.1
    exact ((contDiff_const.sub ((contDiff_const.mul (hc.sub hs)).div_const 2)).prodMk
      (contDiff_const.sub ((contDiff_const.mul (hs.add hc)).div_const 2))).prodMk
        (((contDiff_const.mul hc).prodMk (contDiff_const.mul hs)).prodMk
          ((contDiff_const.mul hs).neg.prodMk (contDiff_const.mul hc)))
  have hsquare : ∀ (F : FreeMonoidalCategory (C × Bool))
      (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      z ∈ (RibbonDiagramB.boundary F).cylinder.1 → z.1.2.1 ∈ Ioo (0 : ℝ) 1 := fun F z hz =>
    (fst_mem_cylinder (RibbonDiagramB.isCentred_boundary F) hz).2.1
  have hPs : ∀ z ∈ (RibbonDiagramB.boundary P).cylinder.1, |z.1.2.1 - 1 / 2| ≤ 3 / 10 := by
    rintro _ ⟨a, ha, t, -, x, -, y, -, w, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (mem_boundary_iff P a).1 ha
    obtain ⟨h1, h2⟩ := hP b hb
    exact abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hpts : ∀ F : Figure C, (∀ z ∈ F.1, 1 / 10 < |z.1.2.1 - 5 / 8|) →
      (F.map (columnSpin ang)).1 = F.1 := fun F h =>
    image_columnSpin_eq_self fun z hz => columnSpin_eventuallyEq_of_far (h z hz)
  rw [show RibbonDiagramB.boundary (L.tensor (P.tensor R)) = (RibbonDiagramB.boundary L).tensor
    ((RibbonDiagramB.boundary P).tensor (RibbonDiagramB.boundary R)) from rfl,
    cylinder_tensor, cylinder_tensor, blockLayer, Figure.map_sup, Figure.map_sup, Figure.map_sup,
    Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup]
  simp only [Prod.fst_sup]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · refine (hpts _ ?_).symm
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hsquare L z hz
    show 1 / 10 < |(Block.tube (fun _ => Block.lHalf) z.1).2.1 - 5 / 8|
    simp only [Block.tube, Block.lHalf, Block.app_rect]
    rw [lt_abs]; right; linarith
  · show ((((((RibbonDiagramB.boundary P).cylinder.map
      (Block.tube fun t => Block.spin 1 (ang t))).map (Block.tube fun _ => Block.lHalf)).map
        (Block.tube fun _ => Block.rHalf)).map (squeeze true)).1) = _
    rw [Figure.map_map ((Block.contDiff_tube hQ).differentiable (by simp)) (hcst _),
      Figure.map_map ((hcst _).comp ((Block.contDiff_tube hQ).differentiable (by simp))) (hcst _),
      Figure.map_map ((hcst _).comp ((hcst _).comp
        ((Block.contDiff_tube hQ).differentiable (by simp)))) hsq,
      Figure.map_map (hcst _) (hcst _), Figure.map_map ((hcst _).comp (hcst _)) hsq]
    have e : squeeze true ∘ (Block.tube fun _ => Block.rHalf) ∘
        (Block.tube fun _ => Block.lHalf) = turnBox := turnBox_eq
    rw [show squeeze true ∘ (Block.tube fun _ => Block.rHalf) ∘ (Block.tube fun _ => Block.lHalf) ∘
        (Block.tube fun t => Block.spin 1 (ang t)) =
      turnBox ∘ (Block.tube fun t => Block.spin 1 (ang t)) by rw [← e]; rfl, e, figureMap_map]
    swap
    · intro z hz
      refine ⟨contDiff_turnBox.differentiable (by simp) _,
        differentiableAt_columnSpin hang (Or.inl ?_)⟩
      rw [show (turnBox z.1).2.1 - 5 / 8 = (z.1.2.1 - 1 / 2) / 4 by simp [turnBox]; ring, abs_div]
      norm_num
      linarith [hPs z hz]
    refine congrArg Prod.fst (Figure.map_congr (fun z hz => ?_) (fun w hw => hw.elim))
    have ho : IsOpen {p : ℝ × ℝ × ℝ | |p.2.1 - 1 / 2| < 2 / 5} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds (show |z.1.2.1 - 1 / 2| < 2 / 5 by linarith [hPs z hz])] with p hp
    exact (columnSpin_turnBox hp).symm
  · refine (hpts _ ?_).symm
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hsquare R z hz
    show 1 / 10 < |(Block.tube (fun _ => Block.rHalf)
      (Block.tube (fun _ => Block.rHalf) z.1)).2.1 - 5 / 8|
    simp only [Block.tube, Block.rHalf, Block.app_rect]
    rw [lt_abs]; left; linarith

/-- The turn keeps the ribbons over the coupon in the slab. -/
theorem columnSpin_slab {z : ℝ × ℝ × ℝ}
    (h : z.2.2 ≤ 1 / 2 ∨ 1 ≤ z.2.2 ∨ (z.1 = 1 / 2 ∧ z.2.1 ∈ Icc (0 : ℝ) 1))
    (hang : IsRestingAngle ang) : columnSpin ang z ∈ columnSlab ↔ z ∈ columnSlab := by
  rcases h with h | h | ⟨h1, h2⟩
  · rw [(columnSpin_eventuallyEq_of_rest hang (Or.inl h)).eq_of_nhds]; rfl
  · rw [(columnSpin_eventuallyEq_of_rest hang (Or.inr h)).eq_of_nhds]; rfl
  · have e : z = (1 / 2, z.2.1, z.2.2) := Prod.ext h1 rfl
    have hs := columnSpin_mem_unitSquare (ang := ang) (t := z.2.2) h2
    rw [← e] at hs
    simp only [columnSlab, mem_ofPred_eq, columnSpin_height]
    exact ⟨fun h' => ⟨by rw [h1]; exact ⟨⟨by norm_num, by norm_num⟩, h2⟩, h'.2⟩,
      fun h' => ⟨hs, h'.2⟩⟩

/-- **The column with a turn is the column with straight ribbons, turned.** -/
theorem turnedColumn_eq_map_columnSpin (hang : IsRestingAngle ang)
    (L P R : FreeMonoidalCategory (C × Bool))
    (hP : ∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R))) :
    turnedColumn L P R f ang =
      (columnFigure ((RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).comp
        (RibbonDiagramB.id (L.tensor (P.tensor R))))).map (columnSpin ang) := by
  let K : Figure C := (RibbonDiagramB.coupon _ (L.tensor (P.tensor R)) f).figure.map (squeeze false)
  let M : Figure C := (RibbonDiagramB.boundary (L.tensor (P.tensor R))).cylinder.map (squeeze true)
  let M' : Figure C := (blockLayer L R ((RibbonDiagramB.boundary P).tubeFigure fun t =>
    Block.spin 1 (ang t))).map (squeeze true)
  obtain ⟨hc1, hc2⟩ := fst_mem_coupon f
  have hK : ∀ z ∈ K.1, z.1.2.2 ≤ 1 / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    linarith [hc1 z hz]
  have hK₂ : ∀ w ∈ K.2, ∀ q, (w.1 q).2.2 ≤ 1 / 2 := by
    rintro _ ⟨w, hw, rfl⟩ q
    simp only [Function.comp_apply, squeeze, level, Bool.false_eq_true, if_false]
    linarith [hc2 w hw q]
  have hX : ((RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).cylinder.map (shift (-1))).1 = ∅ := by
    simp [Boundary.cylinder, RibbonDiagramB.boundary, Boundary.empty, Figure.map]
  have hT : ∀ z ∈ ((RibbonDiagramB.boundary (L.tensor (P.tensor R))).cylinder.map (shift 1)).1,
      1 ≤ z.1.2.2 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, -, ht⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary
      (L.tensor (P.tensor R))) hz
    simp only [shift]
    linarith [ht.1]
  have hM : ∀ z ∈ M.1, z.1.1 = 1 / 2 ∧ z.1.2.1 ∈ Icc (0 : ℝ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, -⟩ := fst_mem_cylinder (RibbonDiagramB.isCentred_boundary
      (L.tensor (P.tensor R))) hz
    exact ⟨h1, Ioo_subset_Icc_self h2⟩
  show slabFigure FreeMonoidalCategory.unit (L.tensor (P.tensor R)) (K ⊔ M') =
    (slabFigure FreeMonoidalCategory.unit (L.tensor (P.tensor R)) (K ⊔ M)).map (columnSpin ang)
  refine Prod.ext ?_ ?_
  · simp only [slabFigure, Prod.fst_sup, sup_eq_union, hX, empty_union]
    rw [show M'.1 = (M.map (columnSpin ang)).1 from fst_turnedLayer_eq hang L P R hP]
    conv_lhs => rw [← image_columnSpin_eq_self (ang := ang) (T := K.1) fun z hz =>
        columnSpin_eventuallyEq_of_rest hang (Or.inl (hK z hz)),
      ← image_columnSpin_eq_self (ang := ang)
        (T := ((RibbonDiagramB.boundary (L.tensor (P.tensor R))).cylinder.map (shift 1)).1)
        fun z hz =>
        columnSpin_eventuallyEq_of_rest hang (Or.inr (hT z hz)),
      show (M.map (columnSpin ang)).1 = (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (columnSpin ang z.1, fderiv ℝ (columnSpin ang) z.1 z.2.1,
          fderiv ℝ (columnSpin ang) z.1 z.2.2.1, z.2.2.2)) '' M.1 from rfl,
      ← image_union, ← image_union]
    have hs : ∀ z ∈ K.1 ∪ M.1 ∪
        ((RibbonDiagramB.boundary (L.tensor (P.tensor R))).cylinder.map (shift 1)).1,
        columnSpin ang z.1 ∈ columnSlab ↔ z.1 ∈ columnSlab := fun z hz => by
      refine columnSpin_slab ?_ hang
      rcases hz with (hz | hz) | hz
      exacts [Or.inl (hK z hz), Or.inr (Or.inr (hM z hz)), Or.inr (Or.inl (hT z hz))]
    ext z
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hz⟩
      exact ⟨z₀, ⟨hz₀, (hs z₀ hz₀).1 hz⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hz⟩, rfl⟩
      exact ⟨⟨z₀, hz₀, rfl⟩, (hs z₀ hz₀).2 hz⟩
  · simp only [slabFigure, Prod.snd_sup, sup_eq_union, Figure.map]
    have e1 : M'.2 = ∅ := by
      simp [M', blockLayer, Figure.map, Boundary.cylinder, Boundary.tubeFigure]
    have e2 : M.2 = ∅ := by simp [M, Figure.map, Boundary.cylinder]
    rw [e1, e2, union_empty]
    refine ((image_congr fun w hw => ?_).trans (image_id' _)).symm
    exact Prod.ext (funext fun q =>
      (columnSpin_eventuallyEq_of_rest hang (Or.inl (hK₂ w hw q))).eq_of_nhds) rfl

end FieldTheoryResults.DGGPR

end
