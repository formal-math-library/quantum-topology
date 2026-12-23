/-
The figure of the cube of a coupon, written as bent lines over its rows.
-/
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.Lemmas.RibbonDiagram.ClosureFigure

/-!
# The lines in the cube of a coupon

The legs of a coupon are the vertical lines over its rows, drawn together towards the middle.  The
same holds for a coupon between vertical ribbons, and for two coupons joined by one ribbon.

## Main definitions

* `RibbonDiagramB.couponWidth`, `RibbonDiagramB.couponsWidth`: how far the lines are drawn together.

## Main results

* `RibbonDiagramB.figure_coupon_fst`, `RibbonDiagramB.figure_coupon_between`,
  `RibbonDiagramB.figure_coupons_fst`: the ribbons of the figures.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.Spanning Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Curves that agree near the heights of `S` draw the same ribbons there. -/
theorem rowLines_subset {X : FreeMonoidalCategory (C × Bool)} {γ γ' : ℝ → ℝ → ℝ} {S I : Set ℝ}
    (h : ∀ u ∈ S, u ∈ I ∧ ∀ a, γ a =ᶠ[𝓝 u] γ' a) : rowLines X γ S ⊆ rowLines X γ' I := by
  rintro _ ⟨a, ha, u, hu, x, hx, y, hy, k, rfl⟩
  obtain ⟨h1, h2⟩ := h u hu
  exact ⟨a, ha, u, h1, x, hx, y, hy, k, by
    rw [(h2 a.1.2).self_of_nhds, (h2 a.1.2).deriv_eq]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The retraction onto a half of the cube carries curves over a row to such curves. -/
theorem image_squeeze_rowLines (top : Bool) (X : FreeMonoidalCategory (C × Bool))
    (γ : ℝ → ℝ → ℝ) (S : Set ℝ) :
    (fun z => (squeeze top z.1, fderiv ℝ (squeeze top) z.1 z.2.1,
      fderiv ℝ (squeeze top) z.1 z.2.2.1, z.2.2.2)) '' rowLines X γ S =
      rowLines X (fun a u => γ a (2 * u - level top)) ((fun t => (level top + t) / 2) '' S) := by
  have hd : ∀ (f : ℝ → ℝ) (t : ℝ), deriv (fun u => f (2 * u - level top)) ((level top + t) / 2) =
      2 * deriv f t := fun f t => by
    have h := deriv_comp_mul_left 2 (fun v => f (v - level top)) ((level top + t) / 2)
    rw [h, deriv_comp_sub_const, smul_eq_mul]
    congr 2
    ring
  have hv : ∀ t : ℝ, 2 * ((level top + t) / 2) - level top = t := fun t => by ring
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩
    refine ⟨a, ha, _, mem_image_of_mem _ ht, x / 2, half_pos hx, y, hy, k / 2, ?_⟩
    simp only [hd, hv, fderiv_squeeze, squeezeL_apply, squeeze]
    ext <;> simp <;> ring
  · rintro ⟨a, ha, _, ⟨t, ht, rfl⟩, x, hx, y, hy, k, rfl⟩
    refine ⟨_, ⟨a, ha, t, ht, 2 * x, by positivity, y, hy, 2 * k, rfl⟩, ?_⟩
    simp only [hd, hv, fderiv_squeeze, squeezeL_apply, squeeze]
    ext <;> simp <;> ring

/-- How near to the middle the lines of a coupon's cube are, as a fraction, by the height. -/
def couponWidth (u : ℝ) : ℝ :=
  1 - (smoothStep (1 / 3) (2 / 3) (3 * u) - smoothStep (1 / 3) (2 / 3) (3 * u - 2)) / 2

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of a coupon are the lines of its rows, drawn together. -/
theorem legs_eq_rowLines (top : Bool) (X : FreeMonoidalCategory (C × Bool)) :
    (⨆ z ∈ (places X).zip (ends X), legFigure top z.1 z.2).1 =
      rowLines X (fun a u => 1 / 2 + couponWidth u * (a - 1 / 2))
        (if top then Icc (2 / 3) 1 else Icc 0 (1 / 3)) := by
  have hn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, (fun u => 1 / 2 + couponWidth u * (y - 1 / 2))
      =ᶠ[𝓝 ((if top then 2 / 3 else 0) + s / 3)]
      fun u => (leg top y (3 * u - (if top then 2 else 0))).2.1 := fun s hs y => by
    cases top
    · simp only [Bool.false_eq_true, if_false]
      filter_upwards [Iio_mem_nhds (show 0 + s / 3 < 2 / 3 by linarith [hs.2])] with u hu
      rw [couponWidth, smoothStep_of_le (t := 3 * u - 2) (by norm_num) (by linarith [mem_Iio.1 hu]),
        leg_apply, legStep]
      simp only [Bool.false_eq_true, if_false, sub_zero]
      ring
    · simp only [if_true]
      filter_upwards [Ioi_mem_nhds (show 1 / 3 < 2 / 3 + s / 3 by linarith [hs.1])] with u hu
      rw [couponWidth, smoothStep_of_ge (t := 3 * u) (by norm_num) (by linarith [mem_Ioi.1 hu]),
        leg_apply, legStep]
      simp only [if_true]
      ring
  -- the curve and its velocity
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      leg top y s = (1 / 2, 1 / 2 + couponWidth ((if top then 2 / 3 else 0) + s / 3) * (y - 1 / 2),
        (if top then 2 / 3 else 0) + s / 3) ∧
      deriv (leg top y) s = (1 / 3 : ℝ) • ((0, deriv (fun u => 1 / 2 + couponWidth u * (y - 1 / 2))
        ((if top then 2 / 3 else 0) + s / 3), 1) : ℝ × ℝ × ℝ) := by
    intro s hs y
    have e : 3 * ((if top then 2 / 3 else 0) + s / 3) - (if top then 2 else 0) = s := by
      cases top <;> simp <;> ring
    constructor
    · have h := (hn s hs y).self_of_nhds
      simp only [e] at h
      rw [h]
      rfl
    · have h2 : HasDerivAt (fun u : ℝ => 3 * u - (if top then 2 else 0)) 3
          ((if top then 2 / 3 else 0) + s / 3) := by
        simpa using ((hasDerivAt_id ((if top then 2 / 3 else 0) + s / 3 : ℝ)).const_mul 3).sub_const
          (if top then 2 else 0 : ℝ)
      have h3 : HasDerivAt (fun s => (leg top y s).2.1)
          (deriv (legStep top) s * (1 / 4 - y / 2))
          (3 * ((if top then 2 / 3 else 0) + s / 3) - (if top then 2 else 0)) := by
        rw [e]
        exact (hasDerivAt_leg top y s).snd.fst
      have h4 : HasDerivAt (fun u => (leg top y (3 * u - (if top then 2 else 0))).2.1)
          (deriv (legStep top) s * (1 / 4 - y / 2) * 3) ((if top then 2 / 3 else 0) + s / 3) :=
        HasDerivAt.comp (h₂ := fun s => (leg top y s).2.1) _ h3 h2
      rw [(hn s hs y).deriv_eq, h4.deriv, deriv_leg]
      ext <;> simp
      ring
  have hI : (if top then Icc (2 / 3) 1 else Icc (0 : ℝ) (1 / 3)) =
      (fun s => (if top then 2 / 3 else 0) + s / 3) '' Icc (0 : ℝ) 1 := by
    ext u
    constructor
    · intro hu
      refine ⟨3 * (u - if top then 2 / 3 else 0), ?_, by ring⟩
      cases top
      · simp only [Bool.false_eq_true, if_false, mem_Icc] at hu ⊢
        constructor <;> linarith
      · simp only [if_true, mem_Icc] at hu ⊢
        constructor <;> linarith
    · rintro ⟨s, hs, rfl⟩
      cases top
      · simp only [Bool.false_eq_true, if_false, mem_Icc] at hs ⊢
        constructor <;> linarith
      · simp only [if_true, mem_Icc] at hs ⊢
        constructor <;> linarith
  ext w
  rw [mem_iSup_legFigure_iff, hI]
  constructor
  · rintro ⟨j, s, hs, a, ha, b, hb, c, rfl⟩
    obtain ⟨h1, h2⟩ := key s hs (rowY X j)
    refine ⟨_, (mem_boundary_pts_iff X).2 ⟨j, rfl⟩, _, mem_image_of_mem _ hs, a / 3, by positivity,
      b, hb, c / 3, ?_⟩
    simp only [h1, h2, smul_smul]
    congr 3
    · ring_nf
    · ring_nf
  · rintro ⟨_, ha, _, ⟨s, hs, rfl⟩, x, hx, y, hy, k, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
    obtain ⟨h1, h2⟩ := key s hs (rowY X j)
    refine ⟨j, s, hs, 3 * x, by positivity, y, hy, 3 * k, ?_⟩
    simp only [h1, h2, smul_smul]
    congr 3
    · ring_nf
    · ring_nf

theorem couponWidth_mem (u : ℝ) : couponWidth u ∈ Ioc (0 : ℝ) 1 := by
  have h1 := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num)
    (show 3 * u - 2 ≤ 3 * u by linarith)
  have h2 := smoothStep_nonneg (1 / 3) (2 / 3) (3 * u - 2)
  have h3 := smoothStep_le_one (1 / 3) (2 / 3) (3 * u)
  constructor <;> rw [couponWidth] <;> linarith

theorem contDiff_couponWidth : ContDiff ℝ ∞ couponWidth := by
  have h := contDiff_smoothStep (1 / 3) (2 / 3)
  exact contDiff_const.sub (((h.comp (contDiff_const.mul contDiff_id)).sub
    (h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _)

theorem couponWidth_of_outer {u : ℝ} (hu : u ≤ 1 / 9 ∨ 8 / 9 ≤ u) : couponWidth u = 1 := by
  rcases hu with hu | hu
  · rw [couponWidth, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  · rw [couponWidth, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith)]
    norm_num

theorem couponWidth_of_inner {u : ℝ} (hu : 2 / 9 ≤ u) (hu' : u ≤ 7 / 9) :
    couponWidth u = 1 / 2 := by
  rw [couponWidth, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith)]
  norm_num

/-- An interval of heights retracted to a half of the cube. -/
theorem image_half_Icc (l a b : ℝ) :
    (fun t => (l + t) / 2) '' Icc a b = Icc ((l + a) / 2) ((l + b) / 2) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    constructor <;> linarith [ht.1, ht.2]
  · intro hu
    exact ⟨2 * u - l, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by ring⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rowLines_congr {X : FreeMonoidalCategory (C × Bool)} {γ γ' : ℝ → ℝ → ℝ} {S : Set ℝ}
    (h : ∀ u ∈ S, ∀ a, γ a =ᶠ[𝓝 u] γ' a) : rowLines X γ S = rowLines X γ' S :=
  (rowLines_subset fun u hu => ⟨hu, h u hu⟩).antisymm
    (rowLines_subset fun u hu => ⟨hu, fun a => (h u hu a).symm⟩)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem rowLines_union (X : FreeMonoidalCategory (C × Bool)) (γ : ℝ → ℝ → ℝ) (S T : Set ℝ) :
    rowLines X γ (S ∪ T) = rowLines X γ S ∪ rowLines X γ T := by
  ext z
  constructor
  · rintro ⟨a, ha, u, hu | hu, h⟩
    · exact .inl ⟨a, ha, u, hu, h⟩
    · exact .inr ⟨a, ha, u, hu, h⟩
  · rintro (⟨a, ha, u, hu, h⟩ | ⟨a, ha, u, hu, h⟩)
    · exact ⟨a, ha, u, .inl hu, h⟩
    · exact ⟨a, ha, u, .inr hu, h⟩

/-- The ribbons of the cube of a coupon. -/
theorem figure_coupon_fst (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    (coupon X Y f).figure.1 =
      rowLines X (fun a u => 1 / 2 + couponWidth u * (a - 1 / 2)) (Icc 0 (1 / 3)) ∪
        rowLines Y (fun a u => 1 / 2 + couponWidth u * (a - 1 / 2)) (Icc (2 / 3) 1) := by
  have h1 := legs_eq_rowLines false X
  have h2 := legs_eq_rowLines true Y
  simp only [Bool.false_eq_true, if_false] at h1
  simp only [if_true] at h2
  rw [← h1, ← h2]
  exact union_empty _

/-- The ribbons of the identity of a row are its straight lines. -/
theorem figure_id_fst (X : FreeMonoidalCategory (C × Bool)) :
    (RibbonDiagramB.id X).figure.1 = rowLines X (fun a _ => a) (Icc 0 1) :=
  Set.ext fun _ => mem_rowLines_straight.symm

/-- The ribbons of a stack. -/
theorem figure_comp_fst {X Y Z : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y)
    (F : RibbonDiagramB C Y Z) : (E.comp F).figure.1 =
      (fun z => (squeeze false z.1, fderiv ℝ (squeeze false) z.1 z.2.1,
        fderiv ℝ (squeeze false) z.1 z.2.2.1, z.2.2.2)) '' E.figure.1 ∪
      (fun z => (squeeze true z.1, fderiv ℝ (squeeze true) z.1 z.2.1,
        fderiv ℝ (squeeze true) z.1 z.2.2.1, z.2.2.2)) '' F.figure.1 :=
  rfl

/-- The square of a coupon. -/
theorem figure_coupon_snd (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    (coupon X Y f).figure.2 =
      {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))} := by
  show (⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2).2 ∪
    (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2).2 ∪ _ = _
  rw [iSup_legFigure_snd, iSup_legFigure_snd, union_empty, empty_union]

/-- The coupons of a stack. -/
theorem figure_comp_snd {X Y Z : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y)
    (F : RibbonDiagramB C Y Z) : (E.comp F).figure.2 =
      (fun w => (squeeze false ∘ w.1, w.2)) '' E.figure.2 ∪
        (fun w => (squeeze true ∘ w.1, w.2)) '' F.figure.2 :=
  rfl

/-- The ribbons of a coupon between vertical ribbons. -/
theorem figure_coupon_between (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    ((RibbonDiagramB.id X).comp ((coupon X Y f).comp (RibbonDiagramB.id Y))).figure.1 =
      rowLines X (fun a u => 1 / 2 + couponWidth (4 * u - 2) * (a - 1 / 2)) (Icc 0 (7 / 12)) ∪ ∅ ∪
        rowLines Y (fun a u => 1 / 2 + couponWidth (4 * u - 2) * (a - 1 / 2)) (Icc (2 / 3) 1) := by
  have hout : ∀ u, u < 19 / 36 ∨ 13 / 18 < u → ∀ a : ℝ,
      (fun _ => a) =ᶠ[𝓝 u] fun u => 1 / 2 + couponWidth (4 * u - 2) * (a - 1 / 2) := by
    rintro u (hu | hu) a
    · filter_upwards [Iio_mem_nhds hu] with v hv
      rw [couponWidth_of_outer (.inl (by linarith [mem_Iio.1 hv]))]
      ring
    · filter_upwards [Ioi_mem_nhds hu] with v hv
      rw [couponWidth_of_outer (.inr (by linarith [mem_Ioi.1 hv]))]
      ring
  have e1 := rowLines_congr (X := X) (S := Icc 0 (1 / 2)) fun u hu =>
    hout u (.inl (by linarith [hu.2]))
  have e2 := rowLines_congr (X := Y) (S := Icc (3 / 4) 1) fun u hu =>
    hout u (.inr (by linarith [hu.1]))
  have e3 : ∀ u : ℝ, 2 * (2 * u - 1) = 4 * u - 2 := fun u => by ring
  conv_rhs => rw [union_empty,
    ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 7 / 12 by norm_num),
    ← Icc_union_Icc_eq_Icc (show (2 / 3 : ℝ) ≤ 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) ≤ 1 by norm_num),
    rowLines_union, rowLines_union, ← e1, ← e2]
  rw [figure_comp_fst, figure_comp_fst, figure_id_fst, figure_id_fst, figure_coupon_fst]
  simp only [image_union, image_squeeze_rowLines, image_half_Icc, level, Bool.false_eq_true,
    if_false, if_true, sub_zero, e3, union_assoc]
  norm_num

/-- How near to the middle the lines are in the cube of two coupons joined by a ribbon. -/
def couponsWidth (u : ℝ) : ℝ :=
  1 - (smoothStep (1 / 3) (2 / 3) (6 * u) - smoothStep (1 / 3) (2 / 3) (12 * u - 11)) / 2

theorem couponsWidth_mem (u : ℝ) : couponsWidth u ∈ Ioc (0 : ℝ) 1 := by
  have h2 := smoothStep_nonneg (1 / 3) (2 / 3) (12 * u - 11)
  have h3 := smoothStep_le_one (1 / 3) (2 / 3) (6 * u)
  have h4 := smoothStep_le_one (1 / 3) (2 / 3) (12 * u - 11)
  have h1 : smoothStep (1 / 3) (2 / 3) (12 * u - 11) ≤ smoothStep (1 / 3) (2 / 3) (6 * u) := by
    rcases le_or_gt u 1 with h | h
    · exact monotone_smoothStep (by norm_num) (by linarith)
    · rwa [smoothStep_of_ge (t := 6 * u) (by norm_num) (by linarith)]
  constructor <;> rw [couponsWidth] <;> linarith

theorem contDiff_couponsWidth : ContDiff ℝ ∞ couponsWidth := by
  have h := contDiff_smoothStep (1 / 3) (2 / 3)
  exact contDiff_const.sub (((h.comp (contDiff_const.mul contDiff_id)).sub
    (h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const _)

theorem couponsWidth_of_outer {u : ℝ} (hu : u ≤ 1 / 36 ∨ 1 - 1 / 36 ≤ u) : couponsWidth u = 1 := by
  rcases hu with hu | hu
  · rw [couponsWidth, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  · rw [couponsWidth, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith)]
    norm_num

theorem couponsWidth_of_inner {u : ℝ} (hu : 1 / 9 ≤ u) (hu' : u ≤ 17 / 18) :
    couponsWidth u = 1 / 2 := by
  rw [couponsWidth, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith)]
  norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The line of a row with one entry is not bent. -/
theorem rowLines_of (a : C × Bool) (L : ℝ → ℝ) (S : Set ℝ) :
    rowLines (.of a) (fun a u => 1 / 2 + L u * (a - 1 / 2)) S =
      rowLines (.of a) (fun a _ => a) S := by
  have h : ∀ b ∈ (boundary (.of a)).pts,
      (fun u => 1 / 2 + L u * (b.1.2 - 1 / 2)) = fun _ => b.1.2 := by
    rintro _ rfl
    simp
  ext z
  refine exists_congr fun b => and_congr_right fun hb => exists_congr fun u => ?_
  rw [show (fun a u => 1 / 2 + L u * (a - 1 / 2)) b.1.2 = fun _ => b.1.2 from h b hb]

/-- The ribbons of two coupons joined by one ribbon. -/
theorem figure_coupons_fst (X Y : FreeMonoidalCategory (C × Bool)) (a : C × Bool)
    (f : obj X ⟶ obj (.of a)) (g : obj (.of a) ⟶ obj Y) :
    ((coupon X (.of a) f).comp
      ((RibbonDiagramB.id (.of a)).comp (coupon (.of a) Y g))).figure.1 =
      rowLines X (fun a u => 1 / 2 + couponsWidth u * (a - 1 / 2)) (Icc 0 (1 / 6)) ∪
        rowLines (.of a) (fun a _ => a) (Icc (1 / 3) (5 / 6)) ∪
        rowLines Y (fun a u => 1 / 2 + couponsWidth u * (a - 1 / 2)) (Icc (11 / 12) 1) := by
  have e1 : rowLines X (fun a u => 1 / 2 + couponWidth (2 * u) * (a - 1 / 2)) (Icc 0 (1 / 6)) =
      rowLines X (fun a u => 1 / 2 + couponsWidth u * (a - 1 / 2)) (Icc 0 (1 / 6)) :=
    rowLines_congr fun u hu a => by
      filter_upwards [Iio_mem_nhds (show u < 1 / 3 by linarith [hu.2])] with v hv
      rw [couponWidth, couponsWidth,
        smoothStep_of_le (t := 3 * (2 * v) - 2) (by norm_num) (by linarith [mem_Iio.1 hv]),
        smoothStep_of_le (t := 12 * v - 11) (by norm_num) (by linarith [mem_Iio.1 hv])]
      ring_nf
  have e2 : rowLines Y (fun a u => 1 / 2 + couponWidth (2 * (2 * u - 1) - 1) * (a - 1 / 2))
      (Icc (11 / 12) 1) =
      rowLines Y (fun a u => 1 / 2 + couponsWidth u * (a - 1 / 2)) (Icc (11 / 12) 1) :=
    rowLines_congr fun u hu a => by
      filter_upwards [Ioi_mem_nhds (show 5 / 6 < u by linarith [hu.1])] with v hv
      rw [couponWidth, couponsWidth,
        smoothStep_of_ge (t := 3 * (2 * (2 * v - 1) - 1)) (by norm_num)
          (by linarith [mem_Ioi.1 hv]),
        smoothStep_of_ge (t := 6 * v) (by norm_num) (by linarith [mem_Ioi.1 hv])]
      ring_nf
  conv_rhs => rw [← e1, ← e2,
    ← Icc_union_Icc_eq_Icc (show (1 / 3 : ℝ) ≤ 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) ≤ 5 / 6 by norm_num),
    ← Icc_union_Icc_eq_Icc (show (1 / 3 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num),
    rowLines_union, rowLines_union]
  rw [figure_comp_fst, figure_comp_fst, figure_id_fst, figure_coupon_fst, figure_coupon_fst]
  simp only [image_union, image_squeeze_rowLines, image_half_Icc, level, Bool.false_eq_true,
    if_false, if_true, sub_zero]
  rw [rowLines_of a fun u => couponWidth (2 * u),
    rowLines_of a fun u => couponWidth (2 * (2 * u - 1) - 1)]
  simp only [union_assoc]
  norm_num

end RibbonDiagramB

end
