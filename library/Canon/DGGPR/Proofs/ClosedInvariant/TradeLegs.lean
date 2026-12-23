/-
The legs of the coupon of a trade, by height in the column.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeCoords
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# The legs of the coupon of a trade

The coupon figure of two points over two points in the column: below the square and above it two
ribbons that are graphs over the height, bent between the places `1/4` and `3/4` and the bases of
the square and straight outside the cube.  The map onto the column is inverted.

## Main definitions

* `DGGPR.Spanning.rowPlace`, `DGGPR.Spanning.tradeLegPlace`: the places of a row and of the legs.
* `DGGPR.Spanning.legHeights`: the heights of a leg in the column.
* `DGGPR.Spanning.columnPoint`: the inverse of the coordinates of the column.

## Main results

* `DGGPR.Spanning.columnFigure_coupon_fst`: the ribbons of the coupon figure.
* `DGGPR.Spanning.columnFigure_coupon_eq_off`: off the cube they are two straight strands.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon.Skein (closedBox)

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- The second coordinates of the two points of a row. -/
def rowPlace (j : Fin 2) : ℝ := ![1 / 4, 3 / 4] j

/-- The height at which a leg starts in the parameter of the cube. -/
def legBase (top : Bool) : ℝ := if top then 2 / 3 else 0

/-- The second coordinate of a leg at a height of the column. -/
def tradeLegPlace (top : Bool) (j : Fin 2) (h : ℝ) : ℝ :=
  rowPlace j + RibbonDiagramB.legStep top (3 * (h - legBase top)) * (1 / 4 - rowPlace j / 2)

/-- The heights of a leg, continued to the end of the column. -/
def legHeights (top : Bool) : Set ℝ :=
  if top then Ico (2 / 3) 2 else Ioc (-1) (1 / 3)

theorem rowPlace_mem (j : Fin 2) : rowPlace j ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  fin_cases j <;> norm_num [rowPlace]

theorem tradeLegPlace_of_free {top : Bool} {h : ℝ} (hh : if top then 8 / 9 ≤ h else h ≤ 1 / 9)
    (j : Fin 2) : tradeLegPlace top j h = rowPlace j := by
  rw [tradeLegPlace, RibbonDiagramB.legStep_of_free top, zero_mul, add_zero]
  cases top <;> simp [legBase] at hh ⊢ <;> linarith

theorem tradeLegPlace_of_attached {top : Bool} {h : ℝ} (hh : if top then h ≤ 7 / 9 else 2 / 9 ≤ h)
    (j : Fin 2) : tradeLegPlace top j h = 1 / 4 + rowPlace j / 2 := by
  rw [tradeLegPlace, RibbonDiagramB.legStep_of_attached top]
  · ring
  cases top <;> simp [legBase] at hh ⊢ <;> linarith

theorem tradeLegPlace_low (top : Bool) (h : ℝ) : tradeLegPlace top 0 h ∈ Icc (1 / 4 : ℝ)
    (3 / 8) := by
  have h0 := RibbonDiagramB.legStep_nonneg top (3 * (h - legBase top))
  have h1 := RibbonDiagramB.legStep_le_one top (3 * (h - legBase top))
  have e : rowPlace 0 = 1 / 4 := rfl
  rw [tradeLegPlace, e]
  constructor <;> linarith

theorem tradeLegPlace_high (top : Bool) (h : ℝ) : tradeLegPlace top 1 h ∈ Icc (5 / 8 : ℝ)
    (3 / 4) := by
  have h0 := RibbonDiagramB.legStep_nonneg top (3 * (h - legBase top))
  have h1 := RibbonDiagramB.legStep_le_one top (3 * (h - legBase top))
  have e : rowPlace 1 = 3 / 4 := rfl
  rw [tradeLegPlace, e]
  constructor <;> linarith

theorem tradeLegPlace_mem (top : Bool) (j : Fin 2) (h : ℝ) :
    tradeLegPlace top j h ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  fin_cases j
  · exact ⟨(tradeLegPlace_low top h).1, (tradeLegPlace_low top h).2.trans (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) (tradeLegPlace_high top h).1, (tradeLegPlace_high top h).2⟩

theorem contDiff_tradeLegPlace (top : Bool) (j : Fin 2) : ContDiff ℝ ∞ (tradeLegPlace top j) :=
  contDiff_const.add (((RibbonDiagramB.contDiff_legStep top).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const)

theorem deriv_tradeLegPlace (top : Bool) (j : Fin 2) (h : ℝ) :
    deriv (tradeLegPlace top j) h = 3 * deriv (RibbonDiagramB.legStep top) (3 * (h - legBase top)) *
      (1 / 4 - rowPlace j / 2) := by
  have h1 : HasDerivAt (fun h => 3 * (h - legBase top)) 3 h := by
    simpa using ((hasDerivAt_id h).sub_const (legBase top)).const_mul (3 : ℝ)
  have h2 := ((((RibbonDiagramB.contDiff_legStep top).differentiable (by simp) _).hasDerivAt.comp h
    h1).mul_const (1 / 4 - rowPlace j / 2)).const_add (rowPlace j)
  exact h2.deriv.trans (by ring)

theorem deriv_tradeLegPlace_of_free {top : Bool} {h : ℝ}
    (hh : if top then 8 / 9 < h else h < 1 / 9) (j : Fin 2) : deriv
        (tradeLegPlace top j) h = 0 := by
  rw [deriv_tradeLegPlace, RibbonDiagramB.deriv_legStep_of_not_mem top]
  · simp
  cases top <;> simp [legBase] at hh ⊢
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem leg_eq_tradeLegPlace (top : Bool) (j : Fin 2) (s : ℝ) :
    RibbonDiagramB.leg top (rowPlace j) s =
      (1 / 2, tradeLegPlace top j (legBase top + s / 3), legBase top + s / 3) := by
  rw [RibbonDiagramB.leg_apply, tradeLegPlace, show 3 *
      (legBase top + s / 3 - legBase top) = s by ring]
  rfl

theorem deriv_leg_eq_tradeLegPlace (top : Bool) (j : Fin 2) (s : ℝ) :
    deriv (RibbonDiagramB.leg top (rowPlace j)) s =
      (1 / 3 : ℝ) • ((0 : ℝ), deriv (tradeLegPlace top j) (legBase top + s / 3), (1 : ℝ)) := by
  rw [RibbonDiagramB.deriv_leg, deriv_tradeLegPlace,
    show 3 * (legBase top + s / 3 - legBase top) = s by ring]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_zero, mul_one, true_and, and_true]
  ring

section Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbon points along the leg at a height. -/
def legPoint (top : Bool) (j : Fin 2) (e : C × Bool) (h a b w : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  ((1 / 2, tradeLegPlace top j h, h),
    (0, a * outward e.2 * deriv (tradeLegPlace top j) h, a * outward e.2),
    (b, w * deriv (tradeLegPlace top j) h, w), e.1)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem legPoint_of_free {top : Bool} {h : ℝ} (hh : if top then 8 / 9 < h else h < 1 / 9)
    (j : Fin 2) (e : C × Bool) (a b w : ℝ) :
    legPoint top j e h a b w =
      ((1 / 2, rowPlace j, h), (0, 0, a * outward e.2), (b, 0, w), e.1) := by
  rw [legPoint, deriv_tradeLegPlace_of_free hh, tradeLegPlace_of_free
      (by cases top <;> exact hh.le),
    mul_zero, mul_zero]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the figure of a leg. -/
theorem mem_legFigure_iff {top : Bool} {j : Fin 2} {m : Block} (e : C × Bool)
    (hm : (m.app (1 / 2, 1 / 2)).2 = rowPlace j)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (RibbonDiagramB.legFigure top m e).1 ↔ ∃ h ∈ Icc (legBase top) (legBase top + 1 / 3),
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ, z = legPoint top j e h a b w := by
  simp only [RibbonDiagramB.legFigure, hm, mem_ofPred_eq, deriv_leg_eq_tradeLegPlace,
      leg_eq_tradeLegPlace]
  constructor
  · rintro ⟨s, hs, x, hx, b, hb, c, rfl⟩
    refine ⟨legBase top + s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, x / 3, by positivity,
      b, hb, c / 3, ?_⟩
    simp only [legPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq, mul_zero,
      mul_one, add_zero, zero_add, true_and, and_true]
    ring_nf
    simp
  · rintro ⟨h, hh, a, ha, b, hb, w, rfl⟩
    refine ⟨3 * (h - legBase top), ⟨by linarith [hh.1], by linarith [hh.2]⟩, 3 * a, by positivity,
      b, hb, 3 * w, ?_⟩
    rw [show legBase top + 3 * (h - legBase top) / 3 = h by ring]
    simp only [legPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq, mul_zero,
      mul_one, add_zero, zero_add, true_and, and_true]
    ring_nf
    simp

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem height_mem_of_mem_cylinder {B : Boundary C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ B.cylinder.1) :
    z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨p, -, t, ht, x, -, b, -, c, rfl⟩ := hz
  exact ht

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem height_mem_of_mem_shift {B : Boundary C} {r : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (B.cylinder.map (shift r)).1) :
    z.1.2.2 ∈ Icc r (1 + r) := by
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  have h := height_mem_of_mem_cylinder hz₀
  exact ⟨by simp [shift]; linarith [h.1], by simp [shift]; linarith [h.2]⟩

/-- A point of two straight strands in the slab. -/
theorem mem_columnFigure_id_pair_iff (a a' : C × Bool)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a')))).1 ↔
      ∃ j : Fin 2, ∃ h ∈ Ioo (-1 : ℝ) 2, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
        z = ((1 / 2, rowPlace j, h), (0, 0, x * outward (![a, a'] j).2), (b, 0, w),
          (![a, a'] j).1) := by
  rw [columnFigure_id_pair]
  simp only [mem_union, strandPoints, mem_ofPred_eq, Fin.exists_fin_two, rowPlace,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **The ribbons of the coupon figure**: the legs, straight outside the cube. -/
theorem columnFigure_coupon_fst (a a' : C × Bool)
    (f₀ : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of a')) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of a')))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (columnFigure (RibbonDiagramB.coupon (FreeMonoidalCategory.tensor (.of a) (.of a'))
        (FreeMonoidalCategory.tensor (.of a) (.of a')) f₀)).1 ↔
      ∃ (top : Bool) (j : Fin 2), ∃ h ∈ legHeights top, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
        z = legPoint top j (![a, a'] j) h x b w := by
  set R : FreeMonoidalCategory (C × Bool) :=
    FreeMonoidalCategory.tensor (.of a) (.of a') with hR
  have hm : ∀ j : Fin 2,
      (((![Block.lHalf.comp Block.one, Block.rHalf.comp Block.one]) j).app (1 / 2, 1 / 2)).2 =
        rowPlace j := fun j => by
    fin_cases j <;>
      norm_num [rowPlace, Block.lHalf, Block.rHalf, Block.one, Block.comp, Block.rect,
        Block.app_snd, Block.lin_snd, Block.lin_fst, Block.app_fst]
  have hfig : z ∈ (RibbonDiagramB.coupon R R f₀).figure.1 ↔ ∃ (top : Bool) (j : Fin 2),
      ∃ h ∈ Icc (legBase top) (legBase top + 1 / 3), ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
        z = legPoint top j (![a, a'] j) h x b w := by
    simp only [hR, RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends,
      List.map_cons, List.map_nil, List.singleton_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left,
      Prod.fst_sup, sup_eq_union, mem_union, Bool.exists_bool, Fin.exists_fin_two]
    rw [mem_legFigure_iff (j := 0) (m := Block.lHalf.comp Block.one) a (hm 0),
      mem_legFigure_iff (j := 1) (m := Block.rHalf.comp Block.one) a' (hm 1),
      mem_legFigure_iff (j := 0) (m := Block.lHalf.comp Block.one) a (hm 0),
      mem_legFigure_iff (j := 1) (m := Block.rHalf.comp Block.one) a' (hm 1)]
    simp
  constructor
  · rintro ⟨(hz | hz) | hz, hs⟩
    · have hh := height_mem_of_mem_shift hz
      obtain ⟨j, h, -, x, hx, b, hb, w, rfl⟩ := (mem_columnFigure_id_pair_iff a a').1
        (show z ∈ (columnFigure (RibbonDiagramB.id R)).1 from ⟨.inl (.inl hz), hs⟩)
      have hlt : h < 1 / 9 := by simp at hh; linarith [hh.2]
      refine ⟨false, j, h, ⟨hs.2.1, by linarith⟩, x, hx, b, hb, w, ?_⟩
      rw [legPoint_of_free (top := false) hlt]
    · obtain ⟨top, j, h, hh, x, hx, b, hb, w, rfl⟩ := hfig.1 hz
      refine ⟨top, j, h, ?_, x, hx, b, hb, w, rfl⟩
      cases top <;> simp [legBase, legHeights] at hh ⊢ <;> constructor <;> linarith [hh.1, hh.2]
    · have hh := height_mem_of_mem_shift hz
      obtain ⟨j, h, -, x, hx, b, hb, w, rfl⟩ := (mem_columnFigure_id_pair_iff a a').1
        (show z ∈ (columnFigure (RibbonDiagramB.id R)).1 from ⟨.inr hz, hs⟩)
      have hlt : 8 / 9 < h := by simp at hh; linarith [hh.1]
      refine ⟨true, j, h, ⟨by linarith, hs.2.2⟩, x, hx, b, hb, w, ?_⟩
      rw [legPoint_of_free (top := true) hlt]
  · rintro ⟨top, j, h, hh, x, hx, b, hb, w, hz'⟩
    have hy := tradeLegPlace_mem top j h
    have hs : z.1 ∈ columnSlab := by
      rw [hz']
      refine ⟨⟨⟨by norm_num [legPoint], by norm_num [legPoint]⟩,
        by simp [legPoint]; linarith [hy.1],
        by simp [legPoint]; linarith [hy.2]⟩, ?_⟩
      cases top <;> simp [legPoint, legHeights] at hh ⊢ <;> constructor <;> linarith [hh.1, hh.2]
    refine ⟨?_, hs⟩
    by_cases hin : h ∈ Icc (legBase top) (legBase top + 1 / 3)
    · exact .inl (.inr (hfig.2 ⟨top, j, h, hin, x, hx, b, hb, w, hz'⟩))
    have hfree : if top then 1 < h else h < 0 := by
      cases top <;> simp [legBase, legHeights] at hh hin ⊢
      · exact lt_of_not_ge fun hge => by linarith [hin hge]
      · linarith [hin hh.1]
    rw [legPoint_of_free (by cases top <;> simp at hfree ⊢ <;> linarith)] at hz'
    obtain ⟨hd, -⟩ := (mem_columnFigure_id_pair_iff a a').2
      ⟨j, h, by cases top <;> simp [legHeights] at hh ⊢ <;> constructor <;> linarith [hh.1, hh.2],
        x, hx, b, hb, w, hz'⟩
    rcases hd with (hd | hd) | hd
    · exact .inl (.inl hd)
    · have hh' := height_mem_of_mem_cylinder
        (show z ∈ (RibbonDiagramB.boundary R).cylinder.1 from hd)
      rw [hz'] at hh'
      simp at hh'
      exfalso
      cases top <;> simp at hfree <;> linarith [hh'.1, hh'.2]
    · exact .inr hd

end Figure

section Coords

/-- The inverse of `squash` on the interval between `-1` and `1`. -/
def unsquash (u : ℝ) : ℝ := u / Real.sqrt (1 - u ^ 2)

theorem squash_unsquash {u : ℝ} (hu : |u| < 1) : squash (unsquash u) = u := by
  have h1 : (0 : ℝ) < 1 - u ^ 2 := by nlinarith [(abs_lt.1 hu).1, (abs_lt.1 hu).2]
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.2 h1
  have e : 1 + (u / Real.sqrt (1 - u ^ 2)) ^ 2 = (1 - u ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [squash, unsquash, e, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ hs.ne']

theorem unsquash_squash (u : ℝ) : unsquash (squash u) = u :=
  strictMono_squash.injective (squash_unsquash (abs_squash_lt u))

theorem contDiffAt_unsquash {u : ℝ} (hu : |u| < 1) : ContDiffAt ℝ ∞ unsquash u := by
  have h1 : (0 : ℝ) < 1 - u ^ 2 := by nlinarith [(abs_lt.1 hu).1, (abs_lt.1 hu).2]
  exact contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1.ne')
    (Real.sqrt_pos.2 h1).ne'

theorem sqrt_tenth_pos : (0 : ℝ) < Real.sqrt (1 / 10) := Real.sqrt_pos.2 (by norm_num)

theorem sq_sqrt_tenth : Real.sqrt (1 / 10) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)

/-- The point of space over a point of the column. -/
def columnPoint (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[unsquash ((p.2.1 - 1 / 2) / Real.sqrt (1 / 10)) / 2, unsquash ((p.2.2 - 1 / 2) * (2 / 3)),
    unsquash (2 * p.1 - 1)]

theorem columnCoords_columnPoint {p : ℝ × ℝ × ℝ} (h0 : |p.2.1 - 1 / 2| < Real.sqrt (1 / 10))
    (h1 : p.2.2 ∈ Ioo (-1 : ℝ) 2) (h2 : p.1 ∈ Ioo (0 : ℝ) 1) :
    columnCoords (columnPoint p) = p := by
  have e0 : |(p.2.1 - 1 / 2) / Real.sqrt (1 / 10)| < 1 := by
    rwa [abs_div, abs_of_pos sqrt_tenth_pos, div_lt_one sqrt_tenth_pos]
  have e1 : |(p.2.2 - 1 / 2) * (2 / 3)| < 1 := abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have e2 : |2 * p.1 - 1| < 1 := abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have d0 : (2 : ℝ) * (unsquash ((p.2.1 - 1 / 2) / Real.sqrt (1 / 10)) / 2) =
      unsquash ((p.2.1 - 1 / 2) / Real.sqrt (1 / 10)) := by ring
  simp only [columnCoords, columnPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, d0, squash_unsquash e0, squash_unsquash e1, squash_unsquash e2,
    mul_div_cancel₀ _ sqrt_tenth_pos.ne']
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- The places of the strands are inside the column. -/
theorem abs_sub_half_lt {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    |y - 1 / 2| < Real.sqrt (1 / 10) := by
  refine lt_of_le_of_lt (b := 1 / 4) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) ?_
  exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 (by norm_num)

theorem abs_le_of_squash {u v : ℝ} (hu : |squash u| ≤ squash v) : |u| ≤ v := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  exact abs_le.2 ⟨strictMono_squash.le_iff_le.1 (squash_neg v ▸ h1),
    strictMono_squash.le_iff_le.1 h2⟩

/-- The middle of the column lies over the closed cube. -/
theorem mem_image_closedBox {y h : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hh : h ∈ Icc (0 : ℝ) 1) :
    ((1 / 2 : ℝ), y, h) ∈ columnCoords '' closedBox := by
  set p : ℝ × ℝ × ℝ := ((1 / 2 : ℝ), y, h)
  have hp : columnCoords (columnPoint p) = p := columnCoords_columnPoint (abs_sub_half_lt hy)
    ⟨by linarith [hh.1], by linarith [hh.2]⟩ ⟨by norm_num [p], by norm_num [p]⟩
  refine ⟨_, ?_, hp⟩
  have c0 : |(y - 1 / 2) / Real.sqrt (1 / 10)| < 1 := by
    rw [abs_div, abs_of_pos sqrt_tenth_pos, div_lt_one sqrt_tenth_pos]
    exact abs_sub_half_lt hy
  have hs2 : squash 2 = 2 / Real.sqrt 5 := by norm_num [squash]
  have hs1 : squash 1 = 1 / Real.sqrt 2 := by norm_num [squash]
  have b0 : |unsquash ((y - 1 / 2) / Real.sqrt (1 / 10))| ≤ 2 := by
    refine abs_le_of_squash ?_
    rw [squash_unsquash c0, hs2, abs_div, abs_of_pos sqrt_tenth_pos,
      div_le_div_iff₀ sqrt_tenth_pos (Real.sqrt_pos.2 (by norm_num))]
    have h5 : Real.sqrt 5 ≤ 9 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h10 : (3 / 10 : ℝ) ≤ Real.sqrt (1 / 10) := Real.le_sqrt (by norm_num) (by norm_num) |>.2
      (by norm_num)
    have ha : |y - 1 / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    nlinarith [abs_nonneg (y - 1 / 2), Real.sqrt_nonneg 5]
  have b1 : |unsquash ((h - 1 / 2) * (2 / 3))| ≤ 1 := by
    refine abs_le_of_squash ?_
    have ha : |(h - 1 / 2) * (2 / 3)| ≤ 1 / 3 :=
      abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rw [squash_unsquash (lt_of_le_of_lt ha (by norm_num)), hs1]
    refine ha.trans ((le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 ?_)
    have h2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  intro k
  fin_cases k
  · simp [columnPoint, p, abs_div] at b0 ⊢
    linarith
  · simpa [columnPoint, p] using b1
  · norm_num [columnPoint, p, unsquash]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Off the cube the coupon figure is the straight one.** -/
theorem columnFigure_coupon_eq_off (a a' : C × Bool)
    (f₀ : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of a')) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of a) (.of a')))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∉ columnCoords '' closedBox) :
    z ∈ (columnFigure (RibbonDiagramB.coupon (FreeMonoidalCategory.tensor (.of a) (.of a'))
        (FreeMonoidalCategory.tensor (.of a) (.of a')) f₀)).1 ↔
      z ∈ (columnFigure (RibbonDiagramB.id
        (FreeMonoidalCategory.tensor (.of a) (.of a')) : RibbonDiagramB C _ _)).1 := by
  rw [columnFigure_coupon_fst, mem_columnFigure_id_pair_iff]
  constructor
  · rintro ⟨top, j, h, hh, x, hx, b, hb, w, rfl⟩
    have hout : h ∉ Icc (0 : ℝ) 1 := fun hm => hz (mem_image_closedBox
        (tradeLegPlace_mem top j h) hm)
    have hfree : if top then 1 < h else h < 0 := by
      cases top <;> simp [legHeights] at hh hout ⊢
      · exact lt_of_not_ge fun hge => by linarith [hout hge]
      · exact hout (by linarith)
    refine ⟨j, h, ?_, x, hx, b, hb, w,
      legPoint_of_free (by cases top <;> simp at hfree ⊢ <;> linarith) _ _ _ _ _⟩
    cases top <;> simp [legHeights] at hh ⊢ <;> constructor <;> linarith [hh.1, hh.2]
  · rintro ⟨j, h, hh, x, hx, b, hb, w, rfl⟩
    have hout : h ∉ Icc (0 : ℝ) 1 := fun hm => hz (mem_image_closedBox (rowPlace_mem j) hm)
    rcases lt_or_ge h 0 with h0 | h0
    · refine ⟨false, j, h, ⟨hh.1, by linarith⟩, x, hx, b, hb, w,
        (legPoint_of_free (top := false) (show h < 1 / 9 by linarith) _ _ _ _ _).symm⟩
    · have h1 : 1 < h := lt_of_not_ge fun hge => hout ⟨h0, hge⟩
      refine ⟨true, j, h, ⟨by linarith, hh.2⟩, x, hx, b, hb, w,
        (legPoint_of_free (top := true) (show 8 / 9 < h by linarith) _ _ _ _ _).symm⟩

end Coords

end DGGPR.Spanning

end
