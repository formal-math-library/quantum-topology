/-
The value of the turn of two feet at a gap.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapFigures

/-!
# The value of the turn of two feet

In the column round the coupon the filling with the coupon `φ` followed by the turn of two feet
and the filling with the coupon `φ`, turned at their gap, show drawings with one value. So the two
fillings have one vector.

## Main results

* `DefectTQFT.HandlebodyModel.fillingVector_gapTurn`: the vector of the turned filling.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.openSolid Handlebody.loopStrand Handlebody.loopPlace
  Handlebody.loopProfile Handlebody.loopHeight Handlebody.handleSquare)
open DefectTQFT.RT (IsRestingAngle drawingColumn)

noncomputable section

universe w v u

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ} {C : Type u} {X : Fin (g + 1) → C} {j : Fin g}

/-! ### The feet in space -/

/-- Low down a loop is one of its two straight feet. -/
theorem loop_low (i : Fin (g + 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : 6 * Handlebody.loopHeight s - 3 < -1) :
    ∃ e : Bool, ∃ m > (0 : ℝ),
      cubeToSpace g (Handlebody.loopStrand g i s) =
          (footAbscissa (2 * i + e.toNat), 6 * Handlebody.loopHeight s - 3, 0) ∧
        deriv (cubeToSpace g ∘ Handlebody.loopStrand g i) s = (0, -outward e * m, 0) ∧
        footLabel X (2 * i + e.toNat) = (X i, e) := by
  have hπ := Real.pi_pos
  have hsin : Real.sin (Real.pi * s) < 1 / 4 := by
    rw [Handlebody.loopHeight] at hy; linarith
  obtain ⟨hl, hr⟩ := footLabel_two_mul X i
  have hd : ∀ (a : ℝ) (U : Set ℝ), IsOpen U → s ∈ U →
      (∀ t ∈ U, Handlebody.loopPlace g i t = a) →
      cubeToSpace g (Handlebody.loopStrand g i s) =
          (a, 6 * Handlebody.loopHeight s - 3, 0) ∧
        deriv (cubeToSpace g ∘ Handlebody.loopStrand g i) s =
          (0, 6 * (69 / 100 * (Real.pi * Real.cos (Real.pi * s))), 0) := fun a U hU hsU ha => by
    refine ⟨by rw [Handlebody.loopStrand, cubeToSpace_xinv, ha s hsU], ?_⟩
    have h := (hasDerivAt_const s a).prodMk
      ((((StateSpace.Handlebody.hasDerivAt_loopHeight s).const_mul 6).sub_const 3).prodMk
        (hasDerivAt_const s (0 : ℝ)))
    show deriv (fun t => cubeToSpace g (Handlebody.loopStrand g i t)) s = _
    refine (h.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hsU) fun t ht => ?_)).deriv
    rw [Handlebody.loopStrand, cubeToSpace_xinv, ha t ht]
  rcases le_total s (1 / 2) with h | h
  · have h8 : s < 1 / 8 := by
      have h2 : 2 / Real.pi * (Real.pi * s) ≤ Real.sin (Real.pi * s) :=
        Real.mul_le_sin (by nlinarith [hs.1]) (by nlinarith)
      rw [show 2 / Real.pi * (Real.pi * s) = 2 * s by field_simp] at h2
      linarith
    obtain ⟨h1, h2⟩ := hd (footAbscissa (2 * i)) (Iio (1 / 8)) isOpen_Iio h8 fun t ht => by
      rw [Handlebody.loopPlace, StateSpace.Handlebody.loopProfile_of_le (le_of_lt ht),
        footAbscissa_two_mul]
      ring
    have hc : 0 < Real.cos (Real.pi * s) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs.1], by nlinarith⟩
    exact ⟨false, _, mul_pos (by norm_num : (0 : ℝ) < 6) (mul_pos (by norm_num : (0 : ℝ) < 69 / 100)
      (mul_pos hπ hc)), by simpa using h1, by rw [h2]; simp [outward], by simpa using hl⟩
  · have h8 : 7 / 8 < s := by
      have h2 : 2 / Real.pi * (Real.pi * (1 - s)) ≤ Real.sin (Real.pi * (1 - s)) :=
        Real.mul_le_sin (by nlinarith [hs.2]) (by nlinarith)
      rw [show 2 / Real.pi * (Real.pi * (1 - s)) = 2 * (1 - s) by field_simp,
        show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.sin_pi_sub] at h2
      linarith
    obtain ⟨h1, h2⟩ := hd (footAbscissa (2 * i + 1)) (Ioi (7 / 8)) isOpen_Ioi h8 fun t ht => by
      rw [Handlebody.loopPlace, StateSpace.Handlebody.loopProfile_of_ge (le_of_lt ht),
        footAbscissa_two_mul_add_one]
      ring
    have hc : Real.cos (Real.pi * s) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith [hs.2])
    refine ⟨true, -(6 * (69 / 100 * (Real.pi * Real.cos (Real.pi * s)))), ?_, h1,
      by rw [h2]; simp [outward], hr⟩
    nlinarith [mul_neg_of_pos_of_neg hπ hc]

theorem continuous_loopOrdinate : Continuous fun s => 6 * Handlebody.loopHeight s - 3 := by
  unfold Handlebody.loopHeight
  fun_prop

/-- The height of the column over the top of the coupon. -/
def couponTop : ℝ :=
  gapHeight (-2)

theorem gapHeight_bottom :
    gapLevel (gapHeight (-(21 / 10))) = -(21 / 10) ∧ 0 < gapHeight (-(21 / 10)) := by
  obtain ⟨e, -⟩ := gapLevel_height (y := -(21 / 10)) ⟨by norm_num, by norm_num⟩
  refine ⟨e, strictMono_gapLevel.lt_iff_lt.1 ?_⟩
  rw [e, gapLevel_zero]
  norm_num

theorem couponTop_spec :
    gapLevel couponTop = -2 ∧ gapHeight (-(21 / 10)) < couponTop ∧ couponTop < 1 / 2 := by
  obtain ⟨e, -⟩ := gapLevel_height (y := -2) ⟨by norm_num, by norm_num⟩
  refine ⟨e, strictMono_gapLevel.lt_iff_lt.1 ?_, strictMono_gapLevel.lt_iff_lt.1 ?_⟩
  · rw [couponTop, e, gapHeight_bottom.1]
    norm_num
  · rw [couponTop, e, gapLevel_half]
    norm_num

theorem gapChart_mem_slab (j : Fin g) {x y : ℝ}
    (hx : x ∈ Icc (-(13 / 10) : ℝ) (3 * g + 4471 / 1000))
    (hy : y ∈ Ioo (-(2109 / 1000) : ℝ) (-(1246 / 1000))) :
    ((x, y, 0) : ℝ × ℝ × ℝ) ∈ gapChart g j '' columnSlab := by
  obtain ⟨e1, hb⟩ := gapAbscissa_place j hx
  obtain ⟨e2, hh⟩ := gapLevel_height ⟨hy.1.le, hy.2.le⟩
  refine ⟨(1 / 2, gapPreimage g j x, gapHeight y), ?_, by simp [gapChart, e1, e2]⟩
  simp only [columnSlab, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioo]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, hb.1, hb.2⟩,
    strictMono_gapLevel.lt_iff_lt.1 ?_, strictMono_gapLevel.lt_iff_lt.1 ?_⟩
  · rw [gapLevel_neg_one, e2]; exact hy.1
  · rw [gapLevel_two, e2]; exact hy.2

/-! ### The graph and the column -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {φ : 𝟙_ C ⟶ rowObj (footRow g X)}

variable (φ j) in
/-- The ribbons of the graph outside the column. -/
def gapRest : Figure C :=
  ({z ∈ (graphFigure g X φ).1 | z.1 ∉ gapChart g j '' columnSlab}, ∅)

variable (X j) in
/-- The straight ribbons in the column. -/
def gapStraight : Figure C :=
  (footSegments X j (Ico couponTop 2), ∅)

/-- **The filling is straight in the column.** -/
theorem graphFigure_eq_gap :
    (graphFigure g X φ).1 = (gapRest j φ).1 ∪ ((gapStraight X j).map (gapChart g j)).1 := by
  obtain ⟨ht, ht0, -⟩ := couponTop_spec
  refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
  · by_cases hin : z.1 ∈ gapChart g j '' columnSlab
    swap
    · exact Or.inl ⟨hz, hin⟩
    refine Or.inr ?_
    obtain ⟨i, s, hs, a, ha, b, hb, c, rfl⟩ := mem_graphFigure.1 hz
    obtain ⟨⟨p1, p2, t⟩, hp, e⟩ := hin
    have ey : gapLevel t = 6 * Handlebody.loopHeight s - 3 := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e
      rwa [Handlebody.loopStrand, cubeToSpace_xinv] at this
    have ht2 : gapLevel t < -(1246 / 1000) := gapLevel_two ▸ strictMono_gapLevel hp.2.2
    obtain ⟨e', m, hm, hL, hd, hlab⟩ := loop_low (X := X) i hs (by linarith)
    set n := 2 * (i : ℕ) + e'.toNat with hn'
    have hn : n < 2 * (g + 1) := by
      have := i.2; have := Bool.toNat_le e'; omega
    have hy : -2 ≤ gapLevel t := by
      rw [ey, Handlebody.loopHeight]
      linarith [(StateSpace.Handlebody.sin_pi_mul_mem hs).1]
    have hd' := (deriv_gapLevel_pos t).ne'
    refine ⟨_, ⟨n, hn, t, ⟨strictMono_gapLevel.le_iff_le.1 (ht ▸ hy), hp.2.2⟩,
      a * m / deriv gapLevel t, div_pos (mul_pos ha hm) (deriv_gapLevel_pos t), b, hb,
      -(c * outward e' * m) / deriv gapLevel t, rfl⟩, ?_⟩
    simp only [fderiv_gapChart, hd, hL, hlab, gapChart, (gapFoot_spec j hn).1, ← ey]
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)) <;> simp <;> field_simp
  · rintro (⟨hz, -⟩ | ⟨_, ⟨n, hn, t, ⟨ht1, ht2⟩, x, hx, y, hy, w, rfl⟩, rfl⟩)
    · exact hz
    have hlo : -2 ≤ gapLevel t := ht ▸ strictMono_gapLevel.monotone ht1
    have hhi : gapLevel t < -(1246 / 1000) := gapLevel_two ▸ strictMono_gapLevel ht2
    obtain ⟨i, e, rfl⟩ : ∃ (i : Fin (g + 1)) (e : Bool), n = 2 * (i : ℕ) + e.toNat := by
      refine ⟨⟨n / 2, by omega⟩, decide (n % 2 = 1), ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
    have hmid : -(1246 / 1000) < 6 * Handlebody.loopHeight (1 / 2) - 3 := by
      rw [Handlebody.loopHeight, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    have hend : ∀ s : ℝ, Real.sin (Real.pi * s) = 0 →
        6 * Handlebody.loopHeight s - 3 = -2 := fun s hs => by
      rw [Handlebody.loopHeight, hs]; norm_num
    obtain ⟨s, hs, hse, hbr⟩ : ∃ s ∈ Icc (0 : ℝ) 1, 6 * Handlebody.loopHeight s - 3 = gapLevel t ∧
        if e then 1 / 2 < s else s < 1 / 2 := by
      cases e
      · obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          continuous_loopOrdinate.continuousOn
          (show gapLevel t ∈ Icc _ _ from ⟨(hend 0 (by simp)).le.trans hlo, by linarith⟩)
        refine ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hse, lt_of_le_of_ne hs.2 ?_⟩
        rintro rfl
        linarith
      · obtain ⟨s, hs, hse⟩ := intermediate_value_Icc' (show (1 / 2 : ℝ) ≤ 1 by norm_num)
          continuous_loopOrdinate.continuousOn
          (show gapLevel t ∈ Icc _ _ from ⟨(hend 1 (by simp)).le.trans hlo, by linarith⟩)
        refine ⟨s, ⟨by linarith [hs.1], hs.2⟩, hse, lt_of_le_of_ne hs.1 ?_⟩
        rintro rfl
        linarith
    obtain ⟨e', m, hm, hL, hd, hlab⟩ := loop_low (X := X) i hs (by linarith)
    obtain rfl : e = e' := by
      have hx := congrArg Prod.fst hL
      rw [Handlebody.loopStrand, cubeToSpace_xinv] at hx
      cases e <;> cases e' <;>
        simp only [Bool.false_eq_true, if_false, if_true, Bool.toNat_false, Bool.toNat_true,
          add_zero, footAbscissa_two_mul, footAbscissa_two_mul_add_one, Handlebody.loopPlace,
          reduceCtorEq] at hbr hx ⊢
      · linarith [StateSpace.Handlebody.loopProfile_pos hs.1 hbr]
      · linarith [StateSpace.Handlebody.loopProfile_neg hbr hs.2]
    refine mem_graphFigure.2 ⟨i, s, hs, x * deriv gapLevel t / m,
      div_pos (mul_pos hx (deriv_gapLevel_pos t)) hm, y, hy,
      -(w * deriv gapLevel t * outward e) / m, ?_⟩
    simp only [fderiv_gapChart, hd, hL, hlab, gapChart, (gapFoot_spec j hn).1, ← hse]
    have := RibbonGraphB.outward_mul_self e
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)) <;> simp <;>
      first
        | (field_simp; done)
        | (field_simp; linear_combination -(w * deriv gapLevel t) * this)

/-- The turn is the identity near the graph outside the column. -/
theorem gapTurn_eventuallyEq {q : ℝ × ℝ × ℝ} (hq : q ∈ graphPoints g)
    (h : q ∉ gapChart g j '' columnSlab) : gapTurn j =ᶠ[𝓝 q] id := by
  have hy : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  by_cases h1 : q.2.1 < -(17 / 10)
  · filter_upwards [(isOpen_lt hy continuous_const).mem_nhds h1] with p hp
    refine gapTurn_of_turns (n := 0) ?_
    rw [turnAngle, smoothStep_of_le (by norm_num) (le_of_lt hp)]
    simp
  by_cases h2 : -(13 / 10) < q.2.1
  · filter_upwards [(isOpen_lt continuous_const hy).mem_nhds h2] with p hp
    refine gapTurn_of_turns (n := 1) ?_
    rw [turnAngle, smoothStep_of_ge (by norm_num) (le_of_lt hp)]
    simp
  push Not at h1 h2
  obtain ⟨hz, h3 | h3 | h3 | ⟨-, h3⟩⟩ := graphPoints_gap j hq
  · linarith
  · linarith
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - gapMiddle j|)).mem_nhds h3] with p hp
    exact if_neg fun hc => absurd hc (by linarith [show 3 / 2 < |p.1 - gapMiddle j| from hp])
  · refine absurd ?_ h
    obtain ⟨ha, hb⟩ := abs_lt.1 (h3 h2)
    have e : q = (q.1, q.2.1, 0) := Prod.ext rfl (Prod.ext rfl hz)
    rw [e]
    exact gapChart_mem_slab j
      ⟨by linarith [gapMiddle_pos (j : ℕ)], by linarith [gapMiddle_le j]⟩
      ⟨by linarith, by linarith⟩

/-- The turn moves the graph inside the handlebody. -/
theorem mapsTo_gapTurn (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    MapsTo (gapTurn j) (graphPoints g) (Handlebody.openSolid g) := fun q hq => by
  by_cases h : q ∈ gapChart g j '' columnSlab
  swap
  · rw [(gapTurn_eventuallyEq hq h).eq_of_nhds]
    exact graphPoints_subset_openSolid X φ hq
  obtain ⟨⟨a, b, t⟩, hp, rfl⟩ := h
  obtain rfl : a = 1 / 2 := by
    have := (graphPoints_gap j hq).1
    simpa [gapChart, layer_pos.ne', sub_eq_zero] using this
  rw [gapTurn_gapChart j (by norm_num)]
  refine gapChart_mem_openSolid j ?_
  obtain ⟨⟨-, hb, hb'⟩, ht⟩ := hp
  simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc, gapSpin]
  dsimp only at hb hb' ht ⊢
  split_ifs with hc
  · obtain ⟨h1, h2⟩ := abs_lt.1 hc
    have hs := abs_le.1 (Real.abs_sin_le_one (gapPhase t))
    have hk := abs_le.1 (Real.abs_cos_le_one (gapPhase t))
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ht.1.le, ht.2.le⟩ <;> simp <;> nlinarith
  · exact ⟨⟨⟨by norm_num, by norm_num⟩, hb, hb'⟩, ht.1.le, ht.2.le⟩

/-- The turn fixes the coupon. -/
theorem gapTurn_coupon {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (graphFigure g X φ).2) (q : unitSquare) : gapTurn j (w.1 q) = w.1 q := by
  obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw
  refine gapTurn_of_turns (n := 0) ?_
  show turnAngle _ _ (6 * (3 / 20 + (q : ℝ × ℝ).2 / 60) - 3) = _
  rw [turnAngle, smoothStep_of_le (by norm_num) (by linarith [q.2.2.2])]
  simp

/-- **The turned filling shows the turned straight ribbons in the column.** -/
theorem fst_graphFigure_map_gapTurn
    (hd : ∀ q ∈ graphPoints g, q ∈ Handlebody.openSolid g → DifferentiableAt ℝ (gapTurn j) q) :
    ((graphFigure g X φ).map (gapTurn j)).1 =
      (gapRest j φ).1 ∪ (((gapStraight X j).map gapSpin).map (gapChart g j)).1 := by
  have hrest : ((gapRest j φ).map (gapTurn j)).1 = (gapRest j φ).1 := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    have e := gapTurn_eventuallyEq (graphFigure_mem.1 z hz.1).1 hz.2
    rw [e.eq_of_nhds, e.fderiv_eq, fderiv_id]
    rfl
  have hσ := fun p => (contDiff_gapChart g j).differentiable (by simp) p
  have hcol : ((gapStraight X j).map (gapChart g j)).map (gapTurn j) =
      ((gapStraight X j).map gapSpin).map (gapChart g j) := by
    rw [figureMap_map, figureMap_map]
    · refine Figure.map_congr (fun z hz => ?_) fun w hw => hw.elim
      obtain ⟨n, -, t, -, x, -, y, -, w, rfl⟩ := hz
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => |p.1 - 1 / 2|)
        continuous_const).mem_nhds (show |((1 / 2 : ℝ), gapFoot g j n, t).1 - 1 / 2| < 1 / 20 by
          norm_num)] with p hp
      exact gapTurn_gapChart j hp
    · rintro _ ⟨n, hn, t, -, x, -, y, -, w, rfl⟩
      refine ⟨differentiableAt_gapSpin ?_, hσ _⟩
      rcases gapFoot_cases j hn with h | h
      · exact Or.inl (by rw [h]; norm_num)
      · exact Or.inr h
    · intro z hz
      have hsub : ((gapStraight X j).map (gapChart g j)).1 ⊆ (graphFigure g X φ).1 := by
        rw [graphFigure_eq_gap (j := j)]
        exact subset_union_right
      obtain ⟨h1, h2⟩ := graphFigure_mem.1 _ (hsub ⟨z, hz, rfl⟩)
      exact ⟨hσ _, hd _ h1 h2⟩
  show _ '' (graphFigure g X φ).1 = _
  rw [graphFigure_eq_gap (j := j), image_union]
  exact congrArg₂ _ hrest (congrArg Prod.fst hcol)

/-! ### The coupons -/

/-- The place in the column of the left end of the coupon. -/
def windowStart (g j : ℕ) : ℝ :=
  gapPreimage g j (-(6 / 5))

/-- The width in the column of the coupon. -/
def windowWidth (g j : ℕ) : ℝ :=
  gapPreimage g j (3 * g + 447 / 100) - windowStart g j

theorem window_spec (j : Fin g) :
    gapAbscissa g j (windowStart g j) = -(6 / 5) ∧
      gapAbscissa g j (windowStart g j + windowWidth g j) = 3 * g + 447 / 100 ∧
      0 < windowWidth g j ∧ 0 < windowStart g j ∧ windowStart g j + windowWidth g j < 1 := by
  have hg := Nat.cast_nonneg (α := ℝ) g
  obtain ⟨e1, -⟩ := gapAbscissa_place j (x := -(6 / 5)) ⟨by norm_num, by linarith⟩
  obtain ⟨e2, -⟩ := gapAbscissa_place j (x := 3 * g + 447 / 100) ⟨by linarith, by linarith⟩
  have e3 : windowStart g j + windowWidth g j = gapPreimage g j (3 * g + 447 / 100) := by
    rw [windowWidth]; ring
  rw [e3]
  refine ⟨e1, e2, ?_, ?_, ?_⟩
  · rw [windowWidth, sub_pos, ← (strictMono_gapAbscissa j).lt_iff_lt, windowStart, e1, e2]
    linarith
  · rw [windowStart, ← (strictMono_gapAbscissa j).lt_iff_lt, e1, gapAbscissa_zero]
    norm_num
  · rw [← (strictMono_gapAbscissa j).lt_iff_lt, e2, gapAbscissa_one]
    linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem gapFoot_mem_window (X : Fin (g + 1) → C) (j : Fin g) :
    ∀ b ∈ (gapBoundary X j).pts, b.1.2 ∈
      Ioo (windowStart g j) (windowStart g j + windowWidth g j) := by
  intro b hb
  rw [pts_gapBoundary] at hb
  obtain ⟨n, hn, rfl⟩ := hb
  obtain ⟨e1, e2, -⟩ := window_spec j
  obtain ⟨h1, h2⟩ := footAbscissa_mem hn
  constructor <;> refine (strictMono_gapAbscissa j).lt_iff_lt.1 ?_ <;>
    simp only [e1, e2, (gapFoot_spec j hn).1] <;> assumption

/-- The square of the coupon in space and the one in the column are one coupon. -/
theorem isSameCoupon_window (j : Fin g) :
    IsSameCoupon (fun q : unitSquare => gapChart g j (squeeze false
        (flatPlaque (1 / 2, windowStart g j, 2 * gapHeight (-(21 / 10))) (windowWidth g j)
          (2 * (couponTop - gapHeight (-(21 / 10)))) q)))
      (fun q : unitSquare => cubeToSpace g (Handlebody.handleSquare g q)) := by
  obtain ⟨e1, e2, hw, -, -⟩ := window_spec j
  obtain ⟨ht1, ht2, -⟩ := couponTop_spec
  obtain ⟨ht0, -⟩ := gapHeight_bottom
  have hW : (0 : ℝ) < 3 * g + 567 / 100 := by positivity
  set f₁ : ℝ → ℝ := fun u =>
    (gapAbscissa g j (windowStart g j + windowWidth g j * u) + 6 / 5) / (3 * g + 567 / 100)
    with hf₁
  set f₂ : ℝ → ℝ := fun u =>
    10 * (gapLevel (gapHeight (-(21 / 10)) + (couponTop - gapHeight (-(21 / 10))) * u) + 21 / 10)
    with hf₂
  have m1 : StrictMono f₁ := fun a b h => by
    refine div_lt_div_of_pos_right ?_ hW
    gcongr
    exact strictMono_gapAbscissa j (by gcongr)
  have m2 : StrictMono f₂ := fun a b h => by
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    gcongr
    exact strictMono_gapLevel (add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.2 ht2)) _)
  have a0 : f₁ 0 = 0 := by simp [hf₁, e1]
  have a1 : f₁ 1 = 1 := by
    simp only [hf₁, mul_one, e2]
    field_simp
    ring
  have b0 : f₂ 0 = 0 := by simp [hf₂, ht0]
  have b1 : f₂ 1 = 1 := by
    simp only [hf₂, mul_one, add_sub_cancel, ht1]
    norm_num
  have c1 : Continuous f₁ := by
    have := (contDiff_gapAbscissa g j).continuous
    fun_prop
  have c2 : Continuous f₂ := by
    have := contDiff_gapLevel.continuous
    fun_prop
  have hmem : ∀ q : unitSquare, ((f₁ (q : ℝ × ℝ).1, f₂ (q : ℝ × ℝ).2) : ℝ × ℝ) ∈ unitSquare :=
    fun q => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
    exact ⟨⟨a0 ▸ m1.monotone h1, a1 ▸ m1.monotone h2⟩, b0 ▸ m2.monotone h3, b1 ▸ m2.monotone h4⟩
  let ρ : unitSquare → unitSquare := fun q => ⟨_, hmem q⟩
  have hbij : Function.Bijective ρ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (m1.injective h1) (m2.injective h2))
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      obtain ⟨u, hu, eu⟩ := intermediate_value_Icc zero_le_one c1.continuousOn
        (show (q : ℝ × ℝ).1 ∈ Icc (f₁ 0) (f₁ 1) by rw [a0, a1]; exact ⟨h1, h2⟩)
      obtain ⟨v, hv, ev⟩ := intermediate_value_Icc zero_le_one c2.continuousOn
        (show (q : ℝ × ℝ).2 ∈ Icc (f₂ 0) (f₂ 1) by rw [b0, b1]; exact ⟨h3, h4⟩)
      exact ⟨⟨(u, v), hu, hv⟩, Subtype.ext (Prod.ext eu ev)⟩
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hρc : Continuous ρ := by fun_prop
  let R : unitSquare ≃ₜ unitSquare :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ hbij) hρc
  refine IsSameCoupon.symm ⟨R, fun q => ?_, fun q => ⟨?_, ?_⟩, fun p q _ _ h => m1.monotone h⟩
  · show gapChart g j _ = cubeToSpace g (Handlebody.handleSquare g (ρ q : ℝ × ℝ))
    rw [Handlebody.handleSquare, cubeToSpace_xinv]
    simp only [gapChart, squeeze, flatPlaque, level, ρ, hf₁, hf₂, Bool.false_eq_true, if_false]
    refine Prod.ext ?_ (Prod.ext ?_ (by simp))
    · show _ = -(6 / 5) + _
      rw [div_mul_cancel₀ _ hW.ne']
      ring
    · show _ = (_ : ℝ)
      ring_nf
  · show f₂ (q : ℝ × ℝ).2 = 0 ↔ _
    rw [← b0, m2.injective.eq_iff, b0]
  · show f₂ (q : ℝ × ℝ).2 = 1 ↔ _
    rw [← b1, m2.injective.eq_iff, b1]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Figures with the same ribbons and the same coupons have one image. -/
theorem figureImage_congr_coupon {β : ℝ × ℝ × ℝ → (StateSpace.Handlebody.bordism g).carrier}
    {F F' : Figure C} (h₁ : F.1 = F'.1)
    (h₂ : ∀ w ∈ F.2, ∃ w' ∈ F'.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (h₃ : ∀ w ∈ F'.2, ∃ w' ∈ F.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    Figure.image (𝓡∂ (2 + 1)) β F = Figure.image (𝓡∂ (2 + 1)) β F' := by
  refine Prod.ext (by show _ '' F.1 = _ '' F'.1; rw [h₁]) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨w₀, hw₀, e, hs⟩
    obtain ⟨w', hw', e', hs'⟩ := h₂ w₀ hw₀
    exact ⟨w', hw', e.trans e', (hs'.symm.comp_left β).trans hs⟩
  · rintro ⟨w₀, hw₀, e, hs⟩
    obtain ⟨w', hw', e', hs'⟩ := h₃ w₀ hw₀
    exact ⟨w', hw', e.trans e', (hs'.symm.comp_left β).trans hs⟩

/-- The squares of a stack of a coupon and a layer are upright. -/
theorem plaque_upright {A B : Boundary C} (H : Diagram A B) {a w t h : ℝ} (hh : 0 < h)
    (hH : ∀ x ∈ H.figure.2, ∀ q : unitSquare,
      x.1 q = squeeze false (flatPlaque (1 / 2, a, t) w h q)) :
    ∀ c, ∀ q ∈ unitSquare, (H.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (H.plaque c) q (0, 1) = (0, 0, s) := by
  intro c q hq
  have he : EqOn (H.plaque c) (fun q => squeeze false (flatPlaque (1 / 2, a, t) w h q))
      unitSquare := fun p hp => hH _ ⟨c, rfl⟩ ⟨p, hp⟩
  refine ⟨(congrArg Prod.fst (he hq)).trans rfl, h / 2, half_pos hh, ?_⟩
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have hd : HasFDerivAt (fun q => squeeze false (flatPlaque (1 / 2, a, t) w h q))
      (((0 : (ℝ × ℝ) →L[ℝ] ℝ)).prod ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((h / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    have h1 := hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) q
    have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul w).const_add a
    have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (h / 2)).const_add (t / 2)
    exact (h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq (Eventually.of_forall fun p => by
      simp [squeeze, flatPlaque, level]; ring)
  rw [← ((H.plaque_contDiff c).differentiable (by simp) q).fderivWithin hu,
    fderivWithin_congr he (he hq), hd.differentiableAt.fderivWithin hu, hd.fderiv]
  simp

/-! ### The value -/

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The value of the turn of two feet.** -/
theorem fillingVector_gapTurn (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Φ : HandlebodyDiffeo g)
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    (j : Fin g) (h : IsTurnNearGraph g (gapTurn j) Φ)
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) :
    fillingVector Z.map Z.unit (turnedFilling Φ hΦ X φ) =
      fillingVector Z.map Z.unit
        (handleFilling g X (φ ≫ rowTurn θ (footRow g X) (2 * (j : ℕ) + 1) 2)) := by
  set B := gapBoundary X j with hBdef
  have hB : B.IsCentred := isCentred_gapBoundary X j
  set e := evalObj_gapBoundary X j
  let cp : (𝟙_ C ⟶ rowObj (footRow g X)) → ((Boundary.empty : Boundary C).evalObj ⟶ B.evalObj) :=
    fun ψ => eqToHom Boundary.evalObj_empty ≫ ψ ≫ eqToHom e.symm
  obtain ⟨-, -, hw, ha, haw⟩ := window_spec j
  obtain ⟨-, hlt, htop⟩ := couponTop_spec
  obtain ⟨-, ht0⟩ := gapHeight_bottom
  set t := 2 * gapHeight (-(21 / 10)) with htdef
  set τ := 2 * (couponTop - gapHeight (-(21 / 10))) with hτdef
  have ht : 0 < t := by rw [htdef]; linarith
  have hτ : 0 < τ := by rw [hτdef]; linarith
  have hth : t + τ < 1 := by rw [htdef, hτdef]; linarith
  have hsum : (t + τ) / 2 = couponTop := by rw [htdef, hτdef]; ring
  obtain ⟨ψ₀, hψ, hψ0, hψ1, hlayer⟩ := fst_map_turnLayer (X := X) (j := j)
  obtain ⟨U, hUlayer, hUcoup, hUval⟩ : ∃ U : Diagram B B,
      (U.figure.map (squeeze true)).1 = ((B.cylinder.map (squeeze true)).map gapSpin).1 ∧
        U.figure.2 = ∅ ∧
          U.presentedVal hθ.1.2 hB hB =
            eqToHom e ≫ rowTurn θ (footRow g X) (2 * (j : ℕ) + 1) 2 ≫ eqToHom e.symm := by
    obtain ⟨U, hUfig, hUval⟩ := exists_turnLayer k hθ.1.2
      (A := labelBoundary (footLabel X) (fun n => 2 * gapFoot g j n) (List.range (2 * j + 1))
        (fun n hn => by
          have h' := List.mem_range.1 hn
          have hn' : n < 2 * (g + 1) := by have := j.2; omega
          exact ⟨by linarith [(gapFoot_spec j hn').2.1], by linarith [gapFoot_lt_half j h']⟩)
        ((pairwise_gapFoot j List.pairwise_lt_range fun n hn => by
          have := List.mem_range.1 hn; have := j.2; omega).imp fun h => by linarith))
      (D := labelBoundary (footLabel X) (fun n => 4 * gapFoot g j n - 3) (gapRight g j)
        (fun n hn => by
          obtain ⟨h1, h2⟩ := mem_gapRight hn
          exact ⟨by linarith [gapFoot_gt_three_quarters j h1 h2],
            by linarith [(gapFoot_spec j h2).2.2]⟩)
        ((pairwise_gapFoot j List.pairwise_lt_range' fun _ hn => (mem_gapRight hn).2).imp
          fun h => by linarith))
      isCentred_labelBoundary isCentred_labelBoundary
      ![footLabel X (2 * j + 1), footLabel X (2 * j + 2)] hψ hψ0 hψ1
    refine ⟨U, (congrArg (fun F : Figure C => (F.map (squeeze true)).1) hUfig).trans (hlayer rfl),
      ?_, ?_⟩
    · exact (congrArg Prod.snd hUfig).trans
        (by simp [Boundary.cylinder, Boundary.tubeFigure, Figure.map])
    · have hseg := footRow_segments X j
      refine hUval.trans (turn_middle ?_ ?_ ?_ e)
      · exact map_ptObj_labelBoundary.trans (congrArg (List.map endColour) hseg.1.symm)
      · exact map_ptObj_labelBoundary.trans (congrArg (List.map endColour) hseg.2.1.symm)
      · exact map_ptObj_labelBoundary.trans (congrArg (List.map endColour) hseg.2.2.symm)
  obtain ⟨E, hE⟩ := B.exists_isVertical
  set φ' := φ ≫ rowTurn θ (footRow g X) (2 * (j : ℕ) + 1) 2 with hφ'
  set W₀ := windowCoupon hB (cp φ') hw hτ ha haw ht hth (gapFoot_mem_window X j)
  set W₁ := windowCoupon hB (cp φ) hw hτ ha haw ht hth (gapFoot_mem_window X j)
  obtain ⟨H₀, hH₀⟩ := W₀.exists_isStack E
  obtain ⟨H₁, hH₁⟩ := W₁.exists_isStack U
  -- the ribbons in the column
  have col₀ : (drawingColumn Boundary.empty B H₀.figure).1 = (gapStraight X j).1 := by
    refine (fst_drawingColumn_gap hw hτ ha haw ht hth (gapFoot_mem_window X j) _ hH₀ (S := id)
      (fun F _ _ _ => by rw [Figure.map_id]) (fun n hn s _ => ⟨rfl, ?_⟩) ?_).trans ?_
    · obtain ⟨h0, h1⟩ := (gapFoot_spec j hn).2
      exact ⟨⟨by norm_num, by norm_num⟩, h0.le, h1.le⟩
    · rw [Figure.map_id, hE]
    · rw [Figure.map_id, hsum]
      rfl
  have col₁ : (drawingColumn Boundary.empty B H₁.figure).1 = ((gapStraight X j).map gapSpin).1 := by
    refine (fst_drawingColumn_gap hw hτ ha haw ht hth (gapFoot_mem_window X j) _ hH₁ (S := gapSpin)
      (fun F I hF hI => map_gapSpin_of_heights hF hI)
      (fun n hn s _ => gapSpin_foot hn s) ?_).trans ?_
    · exact hUlayer
    · rw [hsum]
      rfl
  -- the coupon in the column
  have hcoup : ∀ (ψ : 𝟙_ C ⟶ rowObj (footRow g X)) (V : Diagram B B)
      (H : Diagram Boundary.empty B),
      (windowCoupon hB (cp ψ) hw hτ ha haw ht hth (gapFoot_mem_window X j)).IsStack V H →
      V.figure.2 = ∅ → ∀ w, w ∈ H.figure.2 ↔ w = (fun q : unitSquare => squeeze false
        (flatPlaque (1 / 2, windowStart g j, t) (windowWidth g j) τ q), Arrow.mk ψ) := by
    intro ψ V H hH hV w
    have harr : Arrow.mk ((windowCoupon hB (cp ψ) hw hτ ha haw ht hth
        (gapFoot_mem_window X j)).colouring.coupon (0 : Fin 1)) = Arrow.mk ψ := by
      have key : ∀ {X Y X' Y' X'' Y'' : C} (f : X ⟶ Y) (e₁ : X' = X'') (e₂ : X'' = X) (e₃ : Y = Y'')
          (e₄ : Y'' = Y'), Arrow.mk (eqToHom e₁ ≫ (eqToHom e₂ ≫ f ≫ eqToHom e₃) ≫ eqToHom e₄) =
            Arrow.mk f := by
        rintro X Y _ _ _ _ f rfl rfl rfl rfl
        simp
      exact key ψ _ _ _ _
    have hV' : (V.figure.map (squeeze true)).2 = ∅ := image_eq_empty.2 hV
    refine (Set.ext_iff.1 (hH.2.trans (congrArg₂ (· ∪ ·) rfl hV')) w).trans ?_
    simp only [Figure.map, union_empty, Diagram.figure, Diagram.couponFigure,
      mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Prod.ext rfl harr
    · rintro rfl
      exact ⟨_, ⟨(0 : Fin 1), rfl⟩, Prod.ext rfl harr⟩
  have hgraph : ∀ (ψ : 𝟙_ C ⟶ rowObj (footRow g X)) w,
      w ∈ (graphFigure g X ψ).2 ↔
        w = (fun q : unitSquare => cubeToSpace g (Handlebody.handleSquare g q), Arrow.mk ψ) := by
    intro ψ w
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact Prod.ext rfl (StateSpace.Handlebody.arrow_handleColouring g ψ c)
    · rintro rfl
      exact ⟨_, ⟨(0 : Fin 1), rfl⟩,
        Prod.ext rfl (StateSpace.Handlebody.arrow_handleColouring g ψ _)⟩
  -- the two fillings
  have hrest : (gapRest j φ').1 = (gapRest j φ).1 := by
    show {z ∈ (graphFigure g X φ').1 | _} = {z ∈ (graphFigure g X φ).1 | _}
    congr 1
  have hstack : ∀ (ψ : 𝟙_ C ⟶ rowObj (footRow g X)) (V : Diagram B B)
      (H : Diagram Boundary.empty B) (G : Figure C),
      (windowCoupon hB (cp ψ) hw hτ ha haw ht hth (gapFoot_mem_window X j)).IsStack V H →
      V.figure.2 = ∅ →
      G.1 = (gapRest j φ).1 ∪ ((drawingColumn Boundary.empty B H.figure).map (gapChart g j)).1 →
      (∀ w, w ∈ G.2 ↔
        w = (fun q : unitSquare => cubeToSpace g (Handlebody.handleSquare g q), Arrow.mk ψ)) →
      Figure.image (𝓡∂ (2 + 1)) (StateSpace.Handlebody.ofSpace g) G =
        Figure.image (𝓡∂ (2 + 1)) (StateSpace.Handlebody.ofSpace g)
          (gapRest j φ ⊔ (drawingColumn Boundary.empty B H.figure).map (gapChart g j)) := by
    intro ψ V H G hH hV hG hG2
    refine figureImage_congr_coupon (by rw [hG]; rfl) (fun w hw => ?_) fun w hw => ?_
    · obtain rfl := (hG2 w).1 hw
      exact ⟨_, Or.inr ⟨_, (hcoup ψ V H hH hV _).2 rfl, rfl⟩, rfl, (isSameCoupon_window j).symm⟩
    · rcases hw with hw | ⟨w₀, hw₀, rfl⟩
      · exact hw.elim
      obtain rfl := (hcoup ψ V H hH hV _).1 hw₀
      exact ⟨_, (hG2 _).2 rfl, rfl, isSameCoupon_window j⟩
  have hev := isCentredEvaluation_presentedVal hθ.1.2
  have key := sum_smul_fillingVector_spaceColumn (g := g) Z hθ hD
    Boundary.isCentred_empty hB ![H₀, H₁]
    (Fin.forall_fin_two.2 ⟨plaque_upright H₀ hτ fun w hw q => by
        rw [(hcoup φ' E H₀ hH₀ (by rw [hE]; rfl) w).1 hw],
      plaque_upright H₁ hτ fun w hw q => by rw [(hcoup φ U H₁ hH₁ hUcoup w).1 hw]⟩)
    ![1, -1] ?_ ((contDiff_gapChart g j).continuous.isOpen_preimage _
      (StateSpace.Handlebody.isOpen_openSolid g)) (gapChart_mem_openSolid j)
    (contDiff_gapChart g j).contDiffOn (injective_gapChart j).injOn
    (fun p _ => preservesAt_gapChart j p) (fun p hp => hp)
    (R := gapRest j φ) (fun z hz => ⟨(graphFigure_mem.1 z hz.1).2, hz.2⟩)
    (fun w hw => hw.elim)
    ![handleFilling g X φ', turnedFilling Φ hΦ X φ]
    (Fin.forall_fin_two.2 ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩)
  · rw [Fin.sum_univ_two] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul] at key
    exact (add_neg_eq_zero.1 key).symm
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
      hH₀.presentedVal_eq hθ.1.2 Boundary.isCentred_empty hB hB,
      hH₁.presentedVal_eq hθ.1.2 Boundary.isCentred_empty hB hB,
      W₀, W₁, presentedVal_windowCoupon, hev.vertical hB hE, hUval]
    simp [cp, hφ']
  · refine (figure_handleFilling_space X φ').trans (hstack φ' E H₀ _ hH₀ (by rw [hE]; rfl) ?_
      (hgraph φ'))
    rw [graphFigure_eq_gap (j := j), hrest]
    simp only [Figure.map, col₀]
  · refine (figure_turnedFilling_space Φ hΦ h (mapsTo_gapTurn φ) X φ).trans
      (hstack φ U H₁ _ hH₁ hUcoup ?_ fun w => ?_)
    · rw [fst_graphFigure_map_gapTurn fun q hq hs => differentiableAt_of_isTurnNearGraph h hq hs]
      simp only [Figure.map, col₁]
    · show w ∈ (fun w => (gapTurn j ∘ w.1, w.2)) '' (graphFigure g X φ).2 ↔ _
      have hfix : ∀ w ∈ (graphFigure g X φ).2,
          ((gapTurn j ∘ w.1, w.2) : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) = w :=
        fun w hw => Prod.ext (funext (gapTurn_coupon (j := j) hw)) rfl
      rw [image_congr hfix, image_id']
      exact hgraph φ w

end DefectTQFT.HandlebodyModel

end
