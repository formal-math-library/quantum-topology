/-
The drawing of a closing, in space, as the filling and the part in the outside.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.OffSolid
import Canon.DGGPR.StateSpace.Proofs.Twists.CouponColumn

/-!
# The figures of a closing in space

In the frame of a closing the lines over the row become pieces of the bent lines over the places
of the row, and so do the ribbons of a filling and the lines of the part in the outside.  So the
drawing of a closing shows the filling, the part in the outside, and between them the points of
the surface at the marks.

## Main definitions

* `FieldTheoryResults.DGGPR.bentLine`, `FieldTheoryResults.DGGPR.bentRow`: pieces of bent lines.
* `FieldTheoryResults.DGGPR.climbLevel`: the height at which the bent lines meet the surface.

## Main results

* `FieldTheoryResults.DGGPR.closingFigure_eq`: the drawing of a closing in space.
-/

open scoped ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB DGGPR DGGPR.Spanning DGGPR.StateSpace
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot Foot footColour holeRow cubePlace layerMap segFigure
  endPlace closeMap closeMap_cubePlace closingPlace capCurve holeArches labels_holeRow_mem
  differentiable_layerMap differentiable_closingPlace)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {C : Type u} [Category.{v} C]

/-- **A piece of a bent line** over a place, framed across the middle plane. -/
def bentLine (g : ℕ) (s : Shrink) (c : C × Bool) (y : ℝ) (I : Set ℝ) : Figure C :=
  curveFigureOn I (fun v => closingBend g s (1 / 2, y, v))
    (fun v => fderiv ℝ (closingBend g s) (1 / 2, y, v) (1, 0, 0)) (outward c.2) c.1

/-- **Pieces of the bent lines over the places of a row.** -/
def bentRow (g : ℕ) (s : Shrink) (R : FreeMonoidalCategory (C × Bool)) (I : Set ℝ) : Figure C :=
  ⨆ i, bentLine g s (RibbonDiagramB.rowEnd R i) (cubePlace g (Handlebody.rowPlace _ i)) I

/-- The height at which the bent lines over the row meet the surface. -/
def climbLevel (g : ℕ) : ℝ :=
  (collarHeightAt g 0 + 57 / 10) / 6 + 3 / 40

theorem climbLevel_mem : climbLevel g ∈ Ioo (29 / 120 : ℝ) (9 / 4) := by
  have h1 := collarHeightAt_le_one g 0
  have h2 := collarHeightAt_pos g 0
  unfold climbLevel
  constructor <;> linarith

theorem bentLine_union (c : C × Bool) (y : ℝ) (I J : Set ℝ) :
    bentLine g s c y (I ∪ J) = bentLine g s c y I ⊔ bentLine g s c y J :=
  curveFigureOn_union _ _ _ _ _ _

theorem bentRow_union (R : FreeMonoidalCategory (C × Bool)) (I J : Set ℝ) :
    bentRow g s R (I ∪ J) = bentRow g s R I ⊔ bentRow g s R J := by
  simp only [bentRow, bentLine_union, iSup_sup_eq]

theorem snd_bentRow (R : FreeMonoidalCategory (C × Bool)) (I : Set ℝ) :
    (bentRow g s R I).2 = ∅ := by
  simp [bentRow, bentLine, Prod.snd_iSup]

/-! ### Curves that follow a bent line -/

theorem hasDerivAt_closingBend_line (y v : ℝ) :
    HasDerivAt (fun w => closingBend g s (1 / 2, y, w))
      (fderiv ℝ (closingBend g s) (1 / 2, y, v) (0, 0, 1)) v :=
  (((contDiff_closingBend g s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (f := fun w : ℝ => (((1 : ℝ) / 2), y, w)) v
    ((hasDerivAt_const v _).prodMk ((hasDerivAt_const v _).prodMk (hasDerivAt_id v))))

/-- A map which on a vertical line moves along the line, and near it stretches across the middle
plane, carries the line to a piece of the bent line. -/
theorem map_verticalFigure {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ) (c : C × Bool)
    (y : ℝ) (I : Set ℝ) {h : ℝ → ℝ}
    (hh : ∀ u ∈ I, ∃ h' > 0, HasDerivAt h h' u) (hline : ∀ u, Φ (1 / 2, y, u) =
      closingBend g s (1 / 2, y, h u))
    (hacross : ∀ u ∈ I, ∃ a > (0 : ℝ), ∃ b : ℝ,
      fderiv ℝ Φ (1 / 2, y, u) (1, 0, 0) = fderiv ℝ (closingBend g s) (1 / 2, y, h u) (a, 0, b)) :
    (curveFigureOn I (fun u => ((1 / 2 : ℝ), y, u)) (fun _ => (1, 0, 0)) (outward c.2) c.1).map Φ =
      bentLine g s c y (h '' I) := by
  have hd : Differentiable ℝ fun u : ℝ => ((1 / 2 : ℝ), y, u) :=
    (differentiable_const _).prodMk ((differentiable_const _).prodMk differentiable_id)
  rw [curveFigureOn_map hΦ hd]
  refine curveFigureOn_reparam h _ _ fun u hu => ?_
  obtain ⟨h', hpos, hd'⟩ := hh u hu
  obtain ⟨a, ha, b, hab⟩ := hacross u hu
  have hvel := hasDerivAt_closingBend_line (g := g) (s := s) y (h u)
  refine ⟨hline u, h', hpos, ?_, a, ha, b, ?_⟩
  · rw [hvel.deriv, show (Φ ∘ fun u : ℝ => ((1 / 2 : ℝ), y, u)) =
      (fun w => closingBend g s (1 / 2, y, w)) ∘ h from funext hline]
    exact (hvel.scomp u hd').deriv
  · rw [hvel.deriv, hab, ← map_smul, ← map_smul, ← map_add]
    simp

/-- The height on a vertical line after the stretch. -/
def closingHeight (g : ℕ) (y u : ℝ) : ℝ :=
  stretchLevel u + rowBand g (1 / 2, y, u) * stretchLift u

theorem hasDerivAt_closingHeight (y u : ℝ) :
    ∃ h' > 0, HasDerivAt (closingHeight g y) h' u := by
  refine ⟨_, closingStretch_height_pos g (1 / 2) y u, ?_⟩
  refine (DifferentiableAt.hasDerivAt ?_)
  exact ((contDiff_closingStretch g).snd.snd.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) u

/-- The band is constant across the middle plane over a place of the row or right of the cut. -/
theorem rowBand_eventually_across {q u : ℝ} (hq : q ≤ 1 ∨ 6 / 5 ≤ q) :
    ∀ᶠ x in 𝓝 (1 / 2 : ℝ), rowBand g (x, cubePlace g q, u) =
      rowBand g (1 / 2, cubePlace g q, u) := by
  rcases hq with hq | hq
  · have hc : Continuous fun x : ℝ => (4 * (g : ℝ) + 12) * (x - 1 / 2) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (a := -(1 / 4 : ℝ)) (b := 1 / 4) (by norm_num) (by norm_num))] with x hx
    rw [rowBand_eq_one g ((closeMap_cubePlace g x q u).trans_le hq) (abs_le.2 hx),
      rowBand_eq_one g ((closeMap_cubePlace g _ q u).trans_le hq) (by simp [closeMap])]
  · filter_upwards with x
    rw [rowBand_eq_zero g (Or.inl (hq.trans_eq (closeMap_cubePlace g x q u).symm)),
      rowBand_eq_zero g (Or.inl (hq.trans_eq (closeMap_cubePlace g _ q u).symm))]

variable (g s) in
/-- The frame of a closing, on the heights of the drawing counted from the middle level. -/
def stretchedBend : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  closingBend g s ∘ closingStretch g

theorem contDiff_stretchedBend : ContDiff ℝ ∞ (stretchedBend g s) :=
  (contDiff_closingBend g s).comp (contDiff_closingStretch g)

theorem differentiable_stretchedBend : Differentiable ℝ (stretchedBend g s) :=
  contDiff_stretchedBend.differentiable (by simp)

/-- **A vertical segment over a place in the frame of a closing.** -/
theorem map_segment {ι : Type*} (pt : ι → C × Bool) (x : ι) {q : ℝ} (hq : q ≤ 1 ∨ 6 / 5 ≤ q)
    {a b : ℝ} (hab : a ≤ b) :
    (curveFigureOn (Icc a b) (fun u => ((1 / 2 : ℝ), cubePlace g q, u)) (fun _ => (1, 0, 0))
      (outward (pt x).2) (pt x).1).map (stretchedBend g s) =
      bentLine g s (pt x) (cubePlace g q)
        (Icc (closingHeight g (cubePlace g q) a) (closingHeight g (cubePlace g q) b)) := by
  set y := cubePlace g q
  have hd := hasDerivAt_closingHeight (g := g) y
  rw [map_verticalFigure differentiable_stretchedBend (pt x) y (Icc a b)
    (h := closingHeight g y) (fun u _ => hd u) (fun _ => rfl) fun u _ => ⟨1, one_pos, 0, ?_⟩]
  · congr 1
    have hc : Continuous (closingHeight g y) := continuous_iff_continuousAt.2 fun u => by
      obtain ⟨_, -, h⟩ := hd u
      exact h.continuousAt
    have hm : StrictMono (closingHeight g y) := strictMono_of_deriv_pos fun u => by
      obtain ⟨_, hp, h⟩ := hd u
      rwa [h.deriv]
    exact hc.continuousOn.image_Icc_of_monotoneOn hab (hm.monotone.monotoneOn _)
  · refine fderiv_axis_fst (differentiable_stretchedBend _) ?_
    have e := (((contDiff_closingBend g s).differentiable (by simp)
      (1 / 2, y, closingHeight g y u)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => (t, y, closingHeight g y u)) (1 / 2 : ℝ)
        ((hasDerivAt_id _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))))
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [rowBand_eventually_across (g := g) (u := u) hq] with t ht
    simp only [stretchedBend, closingStretch, closingHeight, y, Function.comp_apply, ht]

theorem closingHeight_of_le_one {q u : ℝ} (hq : q ≤ 1) :
    closingHeight g (cubePlace g q) u = stretchLevel u + stretchLift u := by
  rw [closingHeight, rowBand_eq_one g ((closeMap_cubePlace g _ q u).trans_le hq)
    (by simp [closeMap]), one_mul]

theorem closingHeight_of_ge {q u : ℝ} (hq : 6 / 5 ≤ q) :
    closingHeight g (cubePlace g q) u = stretchLevel u := by
  rw [closingHeight, rowBand_eq_zero g (Or.inl (hq.trans_eq (closeMap_cubePlace g _ q u).symm)),
    zero_mul, add_zero]

variable (R : FreeMonoidalCategory (C × Bool))

/-- The lines from the coupon of a filling to the middle level, in space. -/
theorem map_rowLines_lower :
    (rowLines g R (-(1 / 4)) 0).map (stretchedBend g s) =
      bentRow g s R (Icc (29 / 120) (9 / 4)) := by
  rw [rowLines, Figure.map_iSup]
  refine iSup_congr fun i => ?_
  have hq : Handlebody.rowPlace _ i ≤ 1 := by
    linarith [(Handlebody.rowPlace_mem (RibbonDiagramB.ends R).length i).2]
  rw [lineFigure, segFigure, map_segment (fun _ => RibbonDiagramB.rowEnd R i) (Foot.back, 0)
    (Or.inl hq) (by norm_num), closingHeight_of_le_one hq, closingHeight_of_le_one hq,
    stretchLevel_of_le (by norm_num), stretchLift_of_le le_rfl, stretchLevel_of_le (by norm_num),
    stretchLift_of_ge (by norm_num)]
  norm_num

/-- The lines from the row in the second frame, in space, without the points of the surface. -/
theorem map_rowLines_cofilling :
    Figure.map (cofillingFrame g s)
        (({z ∈ (rowLines g R 0 (1 / 2)).1 | z.1 ∈ openCube}, ∅) : Figure C) =
      bentRow g s R (Ioc (climbLevel g) (9 / 4)) := by
  have hsep : (({z ∈ (rowLines g R 0 (1 / 2)).1 | z.1 ∈ openCube}, (∅ : Set _)) : Figure C) =
      ⨆ i, curveFigureOn (Ioc 0 (1 / 2))
        (fun u => ((1 / 2 : ℝ), cubePlace g (Handlebody.rowPlace _ i), u)) (fun _ => (1, 0, 0))
        (outward (RibbonDiagramB.rowEnd R i).2) (RibbonDiagramB.rowEnd R i).1 := by
    refine Prod.ext ?_ (by simp [Prod.snd_iSup])
    ext z
    simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, t, ht, rest⟩, hcube⟩
      obtain ⟨a, ha, b, hb, e, rfl⟩ := rest
      exact ⟨i, t, ⟨by simpa [openCube] using hcube.2.1, ht.2⟩, a, ha, b, hb, e, rfl⟩
    · rintro ⟨i, t, ht, a, ha, b, hb, e, rfl⟩
      obtain ⟨h1, h2⟩ := (rowPlace_mem_cofillingBottomFace g Shrink.id _ i).1.1.2
      exact ⟨⟨i, t, Ioc_subset_Icc_self ht, a, ha, b, hb, e, rfl⟩,
        ⟨⟨by norm_num, by norm_num⟩, h1, h2⟩, ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  rw [hsep, Figure.map_iSup]
  refine iSup_congr fun i => ?_
  set q := Handlebody.rowPlace (RibbonDiagramB.ends R).length i
  set y := cubePlace g q
  have hq : q ≤ 1 := by
    linarith [(Handlebody.rowPlace_mem (RibbonDiagramB.ends R).length i).2]
  set F := fun u : ℝ => stretchLevel u + rowBand g (1 / 2, y, u) * (footShare u * 2 +
    (1 - footShare u) * (footLift g - (closeMap g (1 / 2, y, u)).2.2 / 3))
  have hline : ∀ τ, cofillingFrame g s (1 / 2, y, τ) =
      closingBend g s (1 / 2, y, F (2 * τ - 1)) := fun τ => by
    simp [cofillingFrame, footSqueeze, doubleHeight, footStretch, F]
  have hd : ∀ τ, HasDerivAt (fun τ : ℝ => F (2 * τ - 1))
      (deriv F (2 * τ - 1) * 2) τ := fun τ => by
    have hF : DifferentiableAt ℝ F (2 * τ - 1) :=
      ((contDiff_footStretch g).snd.snd.comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable (by simp) _
    exact hF.hasDerivAt.comp τ (show HasDerivAt (fun τ : ℝ => 2 * τ - 1) 2 τ by
      simpa using ((hasDerivAt_id τ).const_mul (2 : ℝ)).sub_const 1)
  have hmono : StrictMono F := strictMono_of_deriv_pos (footStretch_height_pos g (1 / 2) y)
  rw [map_verticalFigure ((contDiff_cofillingFrame g s).differentiable (by simp))
    (RibbonDiagramB.rowEnd R i) y (Ioc 0 (1 / 2)) (h := fun τ => F (2 * τ - 1))
    (fun τ _ => ⟨_, mul_pos (footStretch_height_pos g (1 / 2) y _) two_pos, hd τ⟩) hline
    fun τ _ => ⟨footWidth g (2 * τ - 1), footWidth_pos g _,
      -((1 - footShare (2 * τ - 1)) * (4 * g + 12) * footWidth g (2 * τ - 1) / 3), ?_⟩]
  · have hb : ∀ u, rowBand g (1 / 2, y, u) = 1 := fun u =>
      rowBand_eq_one g ((closeMap_cubePlace g _ q u).trans_le hq) (by simp [closeMap])
    have e0 : footShare (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have e1 : footShare 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hm : StrictMono fun τ : ℝ => F (2 * τ - 1) :=
      fun _ _ h => hmono (by linarith)
    congr 1
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      have a := hm hτ.1
      have b := hm.monotone hτ.2
      norm_num [F, hb, e0, e1, footLift, closeMap, climbLevel,
        stretchLevel_of_le (show (0 : ℝ) ≤ 27 / 100 by norm_num)] at a b ⊢
      constructor <;> linarith
    · intro v hv
      obtain ⟨τ, hτ, e⟩ := intermediate_value_Ioc (f := fun τ : ℝ => F (2 * τ - 1))
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (show v ∈ Ioc _ _ by
          norm_num [F, hb, e0, e1, footLift, closeMap, climbLevel,
            stretchLevel_of_le (show (0 : ℝ) ≤ 27 / 100 by norm_num)] at hv ⊢
          constructor <;> linarith)
      exact ⟨τ, hτ, e⟩
  · refine fderiv_axis_fst ((contDiff_cofillingFrame g s).differentiable (by simp) _) ?_
    set u := 2 * τ - 1
    set c := footWidth g u
    set k := (1 - footShare u) * (4 * (g : ℝ) + 12) * c / 3
    have hlin : HasDerivAt
        (fun x : ℝ => (1 / 2 + c * (x - 1 / 2), y, F u - k * (x - 1 / 2)))
        (c, 0, -k) (1 / 2 : ℝ) := by
      have hx : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 (1 / 2 : ℝ) :=
        (hasDerivAt_id _).sub_const _
      exact ((by simpa using (hx.const_mul c).const_add (1 / 2) : HasDerivAt _ c _)).prodMk
        ((hasDerivAt_const _ _).prodMk
          (by simpa using (hx.const_mul k).const_sub (F u) : HasDerivAt _ (-k) _))
    have e := ((contDiff_closingBend g s).differentiable (by simp)
      (1 / 2, y, F u)).hasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ) hlin (by simp)
    refine e.congr_of_eventuallyEq ?_
    have hband := rowBand_eventually_across (g := g) (u := u) (Or.inl hq : q ≤ 1 ∨ _)
    have htend : Tendsto (fun x : ℝ => 1 / 2 + c * (x - 1 / 2)) (𝓝 (1 / 2)) (𝓝 (1 / 2)) := by
      have hc : Continuous fun x : ℝ => 1 / 2 + c * (x - 1 / 2) := by fun_prop
      simpa using hc.tendsto (1 / 2 : ℝ)
    filter_upwards [htend.eventually hband] with x hx
    show closingBend g s _ = closingBend g s _
    congr 1
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [footStretch, footSqueeze, doubleHeight, Function.comp_apply, F, y, u, c, k] at hx ⊢
    rw [hx]
    simp only [closeMap]
    have hb : rowBand g (1 / 2, cubePlace g q, 2 * τ - 1) = 1 :=
      rowBand_eq_one g ((closeMap_cubePlace g _ q _).trans_le hq) (by simp [closeMap])
    rw [hb]
    ring

/-! ### The feet round the holes, the arches and the coupon -/

variable (X Y : ℕ → C)

theorem endAbscissa_holeRow {x : HoleFoot} (hx : x ∈ labels (holeRow (g + 1))) :
    6 / 5 ≤ DefectTQFT.HandlebodyModel.endAbscissa x := by
  obtain ⟨f, j⟩ := x
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  rcases (labels_holeRow_mem.1 hx).1 with rfl | rfl <;>
    simp only [DefectTQFT.HandlebodyModel.endAbscissa] <;> linarith

/-- The straight stretches round the holes in space, between two heights of the drawing. -/
theorem map_holeSegs {a b : ℝ} (hab : a ≤ b) :
    (⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) a b).map (stretchedBend g s) =
      ⨆ x ∈ labels (holeRow (g + 1)), bentLine g s (footColour X Y x) (endPlace g x)
        (Icc (stretchLevel a) (stretchLevel b)) := by
  rw [DefectTQFT.HandlebodyModel.map_iSup_mem]
  refine iSup_congr fun x => iSup_congr fun hx => ?_
  have hq := endAbscissa_holeRow hx
  rw [endPlace, segFigure, map_segment (footColour X Y) x (Or.inr hq) hab,
    closingHeight_of_ge hq, closingHeight_of_ge hq]

theorem map_closingBend_segFigure (x : HoleFoot) (y a b : ℝ) :
    (segFigure (footColour X Y) x y a b).map (closingBend g s) =
      bentLine g s (footColour X Y x) y (Icc a b) :=
  curveFigureOn_map ((contDiff_closingBend g s).differentiable (by simp))
    ((differentiable_const _).prodMk ((differentiable_const _).prodMk differentiable_id)) _ _ _ _

/-- The arches of the loops round the holes, on the heights of the drawing. -/
def loopArches (g : ℕ) (X : ℕ → C) : Figure C :=
  (⨆ j : Fin (g + 1), curveFigure (capCurve g .left j) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    (outward false) (X j)).map (layerMap (1 / 2) (1 / 2))

variable (g s) in
/-- The loops round the holes in space. -/
def bentHoles : Figure C :=
  (⨆ x ∈ labels (holeRow (g + 1)),
      bentLine g s (footColour X Y x) (endPlace g x) (Icc (29 / 120) (1 / 2))) ⊔
    (loopArches g X).map (closingBend g s)

variable (g s) in
/-- The coupon of a filling in space. -/
def bentCoupon {A B : C} (φ : A ⟶ B) : Figure C :=
  (∅, {((closingBend g s ∘ closingPlace g) ∘ unitSquare.domRestrict (Handlebody.handleSquare g),
    Arrow.mk φ)})

/-- The coupon of the lower half in space. -/
theorem map_lowerPlaque {A B : C} (φ : A ⟶ B) :
    Figure.map (stretchedBend g s ∘ layerMap (-1) 1)
      ((∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, cubePlace g (-(6 / 5)), 1 / 4)
        ((3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) (1 / 2)), Arrow.mk φ)}) : Figure C) =
      bentCoupon g s φ := by
  simp only [Figure.map, image_empty, image_singleton, bentCoupon]
  refine congrArg (fun z => ((∅ : Set _), ({(z, Arrow.mk φ)} : Set _))) (funext fun q => ?_)
  have hu : -1 + 1 * (1 / 4 + 1 / 2 * q.1.2) ≤ -(1 / 4 : ℝ) := by linarith [q.2.2.2]
  have e : flatPlaque (1 / 2, cubePlace g (-(6 / 5)), 1 / 4)
      ((3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) (1 / 2) q.1 =
      (1 / 2, cubePlace g (-(6 / 5)) + (3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6)) * q.1.1,
        1 / 4 + 1 / 2 * q.1.2) := by
    simp [flatPlaque]
  simp only [Function.comp_apply, Set.domRestrict, e, stretchedBend, layerMap, closingStretch,
    stretchLift_of_le hu, mul_zero, add_zero,
    stretchLevel_of_le (show -1 + 1 * (1 / 4 + 1 / 2 * q.1.2) ≤ 27 / 100 by linarith)]
  congr 1
  simp only [closingPlace, Handlebody.handleSquare, cubePlace, Handlebody.xinv]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · field_simp
    ring
  · ring

theorem map_loopArches : (loopArches g X).map (stretchedBend g s) =
    (loopArches g X).map (closingBend g s) := by
  refine Figure.map_congr ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨j, t, ht, a, -, b, -, c, rfl⟩ := hz
    set p := layerMap (1 / 2) (1 / 2) (capCurve g .left j t)
    obtain ⟨h1, h2⟩ := DefectTQFT.HandlebodyModel.capTime_mem_Icc .left ht
    have hq : 7 / 5 < (closeMap g p).1 := by
      simp only [p, layerMap, capCurve]
      rw [closeMap_cubePlace]
      have := (abs_le.1 (Handlebody.abs_loopProfile_le
        (DefectTQFT.HandlebodyModel.capTime .left t))).2
      have : (0 : ℝ) ≤ (j : ℕ) := (j : ℕ).cast_nonneg
      simp only [DefectTQFT.HandlebodyModel.capWidth]
      linarith
    have hu : 49 / 100 < p.2.2 := by
      have : 0 ≤ DefectTQFT.HandlebodyModel.capHeight .left t := by
        obtain ⟨s0, s1⟩ := DefectTQFT.HandlebodyModel.capStart_mem .left
        refine mul_nonneg (by simp [DefectTQFT.HandlebodyModel.capRise]; norm_num) (sub_nonneg.2 ?_)
        refine (DefectTQFT.HandlebodyModel.sin_capStart_le .left ?_).1
        simp only [DefectTQFT.HandlebodyModel.capTime]
        constructor <;> nlinarith [s1, ht.1, ht.2]
      simp only [p, layerMap, capCurve]
      linarith
    have ho : IsOpen {r : ℝ × ℝ × ℝ | 7 / 5 < (closeMap g r).1 ∧ 49 / 100 < r.2.2} :=
      (isOpen_lt continuous_const
        (DefectTQFT.HandlebodyModel.contDiff_closeMap g).continuous.fst).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))
    filter_upwards [ho.mem_nhds ⟨hq, hu⟩] with r hr
    have : closingStretch g r = r := by
      simp only [closingStretch, rowBand_eq_zero g (Or.inl (show 6 / 5 ≤ (closeMap g r).1 by
        linarith [hr.1])), zero_mul, add_zero, stretchLevel_of_ge (show 34 / 100 ≤ r.2.2 by
        linarith [hr.2])]
    simp [stretchedBend, this]
  · rintro _ ⟨w, hw, rfl⟩
    simp [Prod.snd_iSup, curveFigure] at hw

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The loops round the holes above the middle level, in space. -/
theorem map_holePart : (holePart g X Y).map (stretchedBend g s) =
    (⨆ x ∈ labels (holeRow (g + 1)),
      bentLine g s (footColour X Y x) (endPlace g x) (Icc (stretchLevel 0) (1 / 2))) ⊔
      (loopArches g X).map (closingBend g s) := by
  have harch : (holeArches g X Y).diagram.figure =
      (⨆ j : Fin (g + 1), curveFigure (capCurve g .left j) (fun _ => (1, 0, 0)) (outward false)
          (X j)) :=
    (DefectTQFT.HandlebodyModel.figure_capData X Y g (k := .left)
      (L := labels (holeRow (g + 1))) (l := []) _ _ _ _ _ _ _).trans (by simp [footColour])
  rw [holePart, Figure.map_sup, map_holeSegs X Y (by norm_num : (0 : ℝ) ≤ 1 / 2),
    stretchLevel_of_ge (u := 1 / 2) (by norm_num), harch, ← loopArches, map_loopArches]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lower half in space. -/
theorem map_lowerHalf {A B : C} (φ : A ⟶ B) :
    (((rowLines g R (3 / 4) 1 ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1) ⊔
      (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, cubePlace g (-(6 / 5)), 1 / 4)
        ((3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) (1 / 2)), Arrow.mk φ)})).map
      (layerMap (-1) 1)).map (stretchedBend g s) =
    bentRow g s R (Icc (29 / 120) (9 / 4)) ⊔
      (⨆ x ∈ labels (holeRow (g + 1)),
        bentLine g s (footColour X Y x) (endPlace g x) (Icc (29 / 120) (stretchLevel 0))) ⊔
      bentCoupon g s φ := by
  have hseg : ∀ x, (segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1).map
      (layerMap (-1) 1) = segFigure (footColour X Y) x (endPlace g x) (-(1 / 4)) 0 := fun x => by
    have e : layerMap (-1) 1 = fun p => (p.1, 0 + 1 * p.2.1, -1 + 1 * p.2.2) := by
      funext p
      simp [layerMap]
    rw [e, DefectTQFT.HandlebodyModel.segFigure_map _ _ _ _ _ _ _ _ one_pos]
    norm_num
  rw [Figure.map_sup, Figure.map_sup, Figure.map_sup, rowLines_map g R _ _ _ one_pos,
    DefectTQFT.HandlebodyModel.map_iSup_mem,
    iSup_congr fun x => iSup_congr fun _ => hseg x, Figure.map_sup,
    Figure.map_map (differentiable_layerMap _ _) differentiable_stretchedBend, map_lowerPlaque]
  norm_num
  rw [map_rowLines_lower,
    map_holeSegs X Y (by norm_num : -(1 / 4 : ℝ) ≤ 0),
    stretchLevel_of_le (u := -(1 / 4)) (by norm_num)]
  norm_num

/-- **A filling in space.** -/
theorem map_rowCubeFigure
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)) :
    (rowCubeFigure g (RibbonDiagramB.ends R) (fun j => X j) φ).map (rowMap g s) =
      bentRow g s R (Ico (29 / 120) (climbLevel g)) ⊔ bentHoles g s X Y ⊔ bentCoupon g s φ := by
  have hA : rowCubeFigure g (RibbonDiagramB.ends R) (fun j => X j) φ =
      (⨆ i : Fin (RibbonDiagramB.ends R).length, curveFigureOn (Ico 0 1)
        (Handlebody.rowStrand g (RibbonDiagramB.ends R).length i) (fun _ => (0, -1, 0))
        (outward ((RibbonDiagramB.ends R).get i).2) ((RibbonDiagramB.ends R).get i).1) ⊔
      (⨆ j : Fin (g + 1), curveFigure (Handlebody.loopStrand g j) (fun _ => (0, -1, 0))
        (outward false) (X j)) ⊔
      (∅, {(unitSquare.domRestrict (Handlebody.handleSquare g), Arrow.mk φ)}) := by
    refine Prod.ext ?_ ?_
    · ext z
      simp only [mem_rowCubeFigure, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union,
        mem_union, mem_iUnion, mem_empty_iff_false, or_false]
      refine or_congr (exists_congr fun i => ?_) (exists_congr fun j => ?_)
      · simp only [curveFigureOn, mem_ofPred_eq,
          (Handlebody.hasDerivAt_rowStrand g (RibbonDiagramB.ends R).length i _).deriv]
      · simp [curveFigure, curveFigureOn, outward]
    · simp only [Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd, iSup_eq_iUnion,
        iUnion_empty]
      simp only [sup_eq_union, union_self, empty_union]
      change range _ = _
      refine (range_unique (ι := Fin 1)).trans ?_
      exact congrArg (fun z => ({(_, z)} : Set _)) (Handlebody.arrow_handleColouring g φ _)
  have hrm : Differentiable ℝ (rowMap g s) := (contDiff_rowMap g s).differentiable (by simp)
  rw [hA, Figure.map_sup, Figure.map_sup]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · rw [bentRow, Figure.map_iSup]
    refine iSup_congr fun i => ?_
    set q := Handlebody.rowPlace (RibbonDiagramB.ends R).length i
    have hq : q ≤ 1 := by linarith [(Handlebody.rowPlace_mem (RibbonDiagramB.ends R).length i).2]
    have hstr : Differentiable ℝ (Handlebody.rowStrand g (RibbonDiagramB.ends R).length i) :=
      fun t =>
      (Handlebody.hasDerivAt_rowStrand g _ i t).differentiableAt
    have himg : rowClimb g '' ((fun t : ℝ => 1 / 6 + 5 / 6 * t) '' Ico 0 1) =
        Ico (29 / 120) (climbLevel g) := by
      have hm : StrictMono (rowClimb g) := fun a b h => by
        have := strictMono_bendTotal g h
        simp only [rowClimb]
        linarith
      have hc : Continuous (rowClimb g) :=
        (((contDiff_bendTotal g).continuous.add continuous_const).div_const _).add continuous_const
      have e0 : rowClimb g (1 / 6) = 29 / 120 := by
        rw [rowClimb, bendTotal_of_le g (by norm_num)]
        norm_num
      have e1 : rowClimb g 1 = climbLevel g := by
        rw [rowClimb, bendTotal_one, climbLevel]
        ring
      have ea : (fun t : ℝ => 1 / 6 + 5 / 6 * t) '' Ico 0 1 = Ico (1 / 6) 1 := by
        rw [show (fun t : ℝ => 1 / 6 + 5 / 6 * t) = fun t => (5 / 6 : ℝ) * t + 1 / 6 by
          funext t; ring, image_affine_Ico (by norm_num)]
        norm_num
      rw [ea, ← e0, ← e1]
      refine Set.Subset.antisymm ?_ (intermediate_value_Ico (by norm_num) hc.continuousOn)
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hm.monotone ht.1, hm ht.2⟩
    rw [curveFigureOn_map hrm hstr, bentLine, ← himg, ← rowMap_curveFigureOn g s hq]
    refine curveFigureOn_reparam (fun t => 1 / 6 + 5 / 6 * t) _ _ fun t _ => ?_
    refine ⟨rfl, 5 / 6, by norm_num, ?_, 1, one_pos, 0, ?_⟩
    · have hγ : DifferentiableAt ℝ (fun u => rowMap g s (Handlebody.xinv g q, 1 / 2, u))
          (1 / 6 + 5 / 6 * t) :=
        (hrm _).comp _ ((differentiableAt_const _).prodMk
          ((differentiableAt_const _).prodMk differentiableAt_id))
      exact (hγ.hasDerivAt.scomp t (show HasDerivAt (fun t : ℝ => 1 / 6 + 5 / 6 * t) (5 / 6) t by
        simpa using ((hasDerivAt_id t).const_mul (5 / 6 : ℝ)).const_add (1 / 6))).deriv
    · rw [one_smul, zero_smul, add_zero]
      rfl
  · rw [bentHoles, Figure.map_iSup]
    have e : ∀ j : Fin (g + 1), (curveFigure (Handlebody.loopStrand g j) (fun _ => (0, -1, 0))
        (outward false) (X j)).map (rowMap g s) =
        ((curveFigure (Handlebody.loopStrand g j) (fun _ => (0, -1, 0)) (outward false) (X j)).map
          (closingPlace g)).map (closingBend g s) := fun j => by
      rw [Figure.map_map (differentiable_closingPlace g)
        ((contDiff_closingBend g s).differentiable (by simp))]
      refine Figure.map_congr ?_ (by simp [curveFigure])
      rintro _ ⟨t, ht, a, -, b, -, c, rfl⟩
      refine rowMap_eventuallyEq_closingBend g s rfl ?_
      simp only [Handlebody.loopStrand, Handlebody.loopHeight]
      linarith [Real.sin_le_one (Real.pi * t)]
    simp only [e, DefectTQFT.HandlebodyModel.loop_figure_footColour X Y g, Figure.map_sup,
      map_closingBend_segFigure, loopArches, Figure.map_iSup, iSup_sup_eq,
      DefectTQFT.HandlebodyModel.iSup_mem_holeRow]
  · simp only [Figure.map, image_empty, image_singleton, bentCoupon]
    refine congrArg (fun z => ((∅ : Set _), ({(z, Arrow.mk φ)} : Set _))) (funext fun q => ?_)
    exact (rowMap_eventuallyEq_closingBend g s rfl (by
      simp only [Set.domRestrict, Handlebody.handleSquare]
      linarith [q.2.2.2])).eq_of_nhds

/-! ### The drawing of a closing -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The bent lines from the coupon to the top of the stretch in three parts. -/
theorem bentRow_split : bentRow g s R (Icc (29 / 120) (9 / 4)) =
    bentRow g s R (Ico (29 / 120) (climbLevel g)) ⊔ bentRow g s R {climbLevel g} ⊔
      bentRow g s R (Ioc (climbLevel g) (9 / 4)) := by
  obtain ⟨h1, h2⟩ := climbLevel_mem (g := g)
  rw [← bentRow_union, ← bentRow_union]
  congr 1
  ext v
  simp only [mem_union, mem_Icc, mem_Ico, mem_singleton_iff, mem_Ioc]
  refine ⟨fun h => ?_, ?_⟩
  · rcases lt_trichotomy v (climbLevel g) with h' | h' | h'
    · exact Or.inl (Or.inl ⟨h.1, h'⟩)
    · exact Or.inl (Or.inr h')
    · exact Or.inr ⟨h', h.2⟩
  · rintro ((h | h) | h)
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [h.1], h.2⟩

/-- **The drawing of a closing in space**: the filling, the points of the surface at the marks,
and the part in the outside. -/
theorem closingFigure_eq
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g (RibbonDiagramB.ends R) fun j => X j)) {P : Figure C}
    {G : Figure C}
    (hG : G = ((rowLines g R (3 / 4) 1 ⊔ ⨆ x ∈ labels (holeRow (g + 1)),
        segFigure (footColour X Y) x (endPlace g x) (3 / 4) 1) ⊔
      (∅, {(unitSquare.domRestrict (flatPlaque (1 / 2, cubePlace g (-(6 / 5)), 1 / 4)
        ((3 * (g : ℝ) + 567 / 100) / (2 * (3 * g + 6))) (1 / 2)), Arrow.mk φ)})).map
        (squeeze false) ⊔ (P ⊔ holePart g X Y).map (squeeze true)) :
    G.map (closingFrame g s) =
      (rowCubeFigure g (RibbonDiagramB.ends R) (fun j => X j) φ).map (rowMap g s) ⊔
        bentRow g s R {climbLevel g} ⊔
          (bentRow g s R (Ioc (climbLevel g) (9 / 4)) ⊔ P.map (stretchedBend g s)) := by
  have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  have hcf : Differentiable ℝ (closingFrame g s) :=
    (contDiff_closingFrame g s).differentiable (by simp)
  have e0 : closingFrame g s ∘ squeeze false = stretchedBend g s ∘ layerMap (-1) 1 := by
    funext p
    simp only [closingFrame, stretchedBend, Function.comp_apply]
    congr 2
    simp only [doubleHeight, squeeze, layerMap, level]
    norm_num
    ring
  have e1 : closingFrame g s ∘ squeeze true = stretchedBend g s := by
    funext p
    simp only [closingFrame, stretchedBend, Function.comp_apply]
    congr 2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [doubleHeight, squeeze, level]
    norm_num
    ring
  rw [hG, Figure.map_sup, Figure.map_map (hsq false) hcf, Figure.map_map (hsq true) hcf, e0, e1,
    ← Figure.map_map (differentiable_layerMap _ _) differentiable_stretchedBend, map_lowerHalf,
    Figure.map_sup, map_holePart, bentRow_split, map_rowCubeFigure R X Y, bentHoles]
  have hjoin : (⨆ x ∈ labels (holeRow (g + 1)),
        bentLine g s (footColour X Y x) (endPlace g x) (Icc (29 / 120) (1 / 2))) =
      (⨆ x ∈ labels (holeRow (g + 1)),
        bentLine g s (footColour X Y x) (endPlace g x) (Icc (29 / 120) (stretchLevel 0))) ⊔
      ⨆ x ∈ labels (holeRow (g + 1)),
        bentLine g s (footColour X Y x) (endPlace g x) (Icc (stretchLevel 0) (1 / 2)) := by
    simp only [← iSup_sup_eq, ← bentLine_union]
    rw [Icc_union_Icc_eq_Icc] <;> rw [stretchLevel_of_le (u := 0) (by norm_num)] <;> norm_num
  rw [hjoin]
  have key : ∀ {α : Type (max u v)} [Lattice α] (a b c h₁ k P' h₂ A : α),
      (((a ⊔ b ⊔ c) ⊔ h₁) ⊔ k) ⊔ (P' ⊔ (h₂ ⊔ A)) =
        ((a ⊔ ((h₁ ⊔ h₂) ⊔ A)) ⊔ k) ⊔ b ⊔ (c ⊔ P') := by
    intros
    ac_rfl
  exact key _ _ _ _ _ _ _ _

end FieldTheoryResults.DGGPR

end
