/-
The value of the turn of one loop over a hole.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.PointTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.SpaceFigures
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopNearGraph

/-!
# The value of the turn of a loop

In a column of space round the top of the loop over a hole the filling shows a straight ribbon,
and the filling turned there shows a ribbon with one full turn.  So the vector of the turned
filling is the vector of the filling times the twist of the colour of the loop.

## Main definitions

* `DefectTQFT.HandlebodyModel.topChart`: the column round the top of a loop.

## Main results

* `DefectTQFT.HandlebodyModel.fillingVector_topTurn`: the vector of the turned filling.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.openSolid Handlebody.loopStrand Handlebody.loopPlace
  Handlebody.loopProfile Handlebody.loopHeight)
open DefectTQFT.RT (centrePoint turnColumn pointTurn IsRestingAngle)

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

/-! ### The chart -/

/-- The abscissa of a height of the column: the column runs down along the loop. -/
def topAbscissa (j : ℕ) (h : ℝ) : ℝ :=
  holeMiddle j - (h - 1 / 2) / 4

/-- The column round the top of the loop over the hole `j`. -/
def topChart (j : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (topAbscissa j p.2.2, topOrdinate j (topAbscissa j p.2.2) + (p.2.1 - 1 / 2) / 4,
    layer * (p.1 - 1 / 2))

/-- The part of space on which the column is read. -/
def topChartDomain : Set (ℝ × ℝ × ℝ) :=
  Ioo (-(1 / 20)) (21 / 20) ×ˢ (Ioo (-(1 / 20)) (21 / 20) ×ˢ Ioo (-(21 / 20)) (41 / 20))

theorem isOpen_topChartDomain : IsOpen topChartDomain :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem column_subset_topChartDomain : column ⊆ topChartDomain := fun p hp => by
  simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc] at hp
  simp only [topChartDomain, mem_prod, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2,
    hp.2.1, hp.2.2]

theorem abs_topAbscissa_lt (j : ℕ) {h : ℝ} (h' : h ∈ Ioo (-(21 / 20) : ℝ) (41 / 20)) :
    |topAbscissa j h - holeMiddle j| < 2 / 5 := by
  rw [topAbscissa, abs_lt]
  constructor <;> linarith [h'.1, h'.2]

theorem contDiffOn_topChart (j : ℕ) : ContDiffOn ℝ ∞ (topChart j) topChartDomain := fun p hp => by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => topAbscissa j p.2.2 := by
    unfold topAbscissa
    fun_prop
  exact (ha.contDiffAt.prodMk ((((contDiffAt_topOrdinate (lt_trans (abs_topAbscissa_lt j hp.2.2)
    (by norm_num))).comp p ha.contDiffAt).add ((contDiff_snd.fst.contDiffAt.sub
      contDiffAt_const).div_const _)).prodMk
    (contDiffAt_const.mul (contDiff_fst.contDiffAt.sub contDiffAt_const)))).contDiffWithinAt

theorem injective_topChart (j : ℕ) : Function.Injective (topChart j) := fun p q h => by
  simp only [topChart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1] at h2
  refine Prod.ext ?_ (Prod.ext (by linarith) (by simp only [topAbscissa] at h1; linarith))
  linarith [mul_left_cancel₀ layer_pos.ne' h3]

/-- The derivative of the column. -/
theorem fderiv_topChart {j : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ topChartDomain) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (topChart j) p v = (-(v.2.2 / 4),
      -(v.2.2 / 4) * deriv (topOrdinate j) (topAbscissa j p.2.2) + v.2.1 / 4, layer * v.1) := by
  have hk := ((contDiffAt_topOrdinate (lt_trans (abs_topAbscissa_lt j hp.2.2)
    (by norm_num : (2 : ℝ) / 5 < 1 / 2))).differentiableAt (by simp)).hasDerivAt
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => topAbscissa j p.2.2)
      ((-(1 / 4) : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
    have h := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub_const (1 / 2 : ℝ)).const_mul
        (-(1 / 4) : ℝ)).const_add (holeMiddle j)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [topAbscissa]; ring)
  have h2 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub_const (1 / 2 : ℝ)).const_mul (1 / 4 : ℝ)
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).const_mul layer
  have h := h1.prodMk (((hk.comp_hasFDerivAt p h1).add h2).prodMk h3)
  rw [(h.congr_of_eventuallyEq (f₁ := topChart j) (Eventually.of_forall fun q => by
    simp [topChart]; ring)).fderiv]
  simp
  refine ⟨by ring, by ring⟩

theorem preservesAt_topChart {j : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ topChartDomain) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (topChart j) p := by
  refine preservesAt_space_of_det3_pos ?_
  simp only [fderiv_topChart hp, det3]
  simp
  nlinarith [layer_pos]

theorem topChart_mem_openSolid (j : Fin (g + 1)) :
    MapsTo (topChart j) topChartDomain (Handlebody.openSolid g) := fun p hp => by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc⟩ := hp
  have e : topChart j p = topPlace j
      (topAbscissa j p.2.2, ⟨(p.2.1 - 1 / 2) / 4, (p.1 - 1 / 2) / 4⟩) := by
    simp only [topChart, topPlace, turnRatio]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    field_simp
  show Canon.StandardCollar.level (g + 1) / 2 < Canon.HandlebodyProfile.rounded _ _
  rw [e, Canon.HandlebodyProfile.rounded, Canon.HandlebodyProfile.profile_eq_edge fun k =>
    (half_lt_factor_topPlace j (abs_topAbscissa_lt j hc) (abs_lt.2 ⟨by dsimp only; linarith,
      by dsimp only; linarith⟩) k).le]
  have h2 : Skein.ofCoords3 (topPlace (j : ℕ)
      (topAbscissa j p.2.2, (⟨(p.2.1 - 1 / 2) / 4, (p.1 - 1 / 2) / 4⟩ : ℂ))) 2 =
      (p.1 - 1 / 2) / 4 / turnRatio := by
    simp [topPlace, Skein.ofCoords3_apply]
  rw [h2, sq_div_turnRatio]
  have h3 : 4 * ((p.1 - 1 / 2) / 4) ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 Canon.HandlebodyProfile.edge_pos.le,
    middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]

theorem topChart_ordinate_pos {j : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    0 < (topChart j p).2.1 := by
  obtain ⟨-, ⟨hb, -⟩, hc, -⟩ := column_subset_topChartDomain hp
  have := (topOrdinate_mem (abs_topAbscissa_lt j (column_subset_topChartDomain hp).2.2)).1
  show 0 < topOrdinate j _ + (p.2.1 - 1 / 2) / 4
  linarith

theorem centre_mem_columnSlab {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ columnSlab := by
  simp only [columnSlab, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
  exact ⟨by norm_num, ht⟩

theorem topChart_centre (j : ℕ) (t : ℝ) :
    topChart j (1 / 2, 1 / 2, t) =
      (topAbscissa j t, topOrdinate j (topAbscissa j t), 0) := by
  simp [topChart]

/-- The curve above the middle of the hole in the plane of the holes. -/
theorem mem_columnSlab_of_top (j : ℕ) {x : ℝ} (h : |x - holeMiddle j| < 3 / 10) :
    ((x, topOrdinate j x, 0) : ℝ × ℝ × ℝ) ∈ topChart j '' columnSlab := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  refine ⟨(1 / 2, 1 / 2, 1 / 2 - 4 * (x - holeMiddle j)),
    centre_mem_columnSlab ⟨by linarith, by linarith⟩, ?_⟩
  have e : topAbscissa j (1 / 2 - 4 * (x - holeMiddle j)) = x := by simp [topAbscissa]; ring
  rw [topChart_centre, e]

/-! ### The loop in the column -/

/-- Near the middle of a hole the loops are the one over the hole, a half ellipse. -/
theorem loop_top {i j : Fin (g + 1)} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : |Handlebody.loopPlace g i s - holeMiddle j| < 2 / 5) :
    i = j ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      Handlebody.loopPlace g i s = holeMiddle j - 29 / 20 * Real.cos (Real.pi * s) ∧
      cubeToSpace g (Handlebody.loopStrand g i s) = (Handlebody.loopPlace g i s,
        topOrdinate j (Handlebody.loopPlace g i s), 0) := by
  obtain ⟨hp1, hp2⟩ := abs_le.1 (StateSpace.Handlebody.abs_loopProfile_le s)
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  simp only [Handlebody.loopPlace, holeMiddle] at h1 h2 ⊢
  obtain rfl : i = j := by
    refine Fin.ext (le_antisymm ?_ ?_) <;> by_contra hne <;> rw [not_le] at hne
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hne
      linarith
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hne
      linarith
  have hc := loopProfile_eq_cos hs (abs_lt.2 ⟨by linarith, by linarith⟩)
  refine ⟨rfl, ⟨?_, ?_⟩, by rw [hc], ?_⟩
  · refine lt_of_le_of_ne hs.1 fun e => ?_
    subst e
    rw [StateSpace.Handlebody.loopProfile_of_le (by norm_num)] at h1
    linarith
  · refine lt_of_le_of_ne hs.2 fun e => ?_
    subst e
    rw [StateSpace.Handlebody.loopProfile_of_ge (by norm_num)] at h2
    linarith
  rw [Handlebody.loopStrand, cubeToSpace_xinv, topOrdinate, holeMiddle,
    Handlebody.loopPlace, hc, Handlebody.loopHeight]
  have e : (3 * (((i : ℕ) : ℝ) + 1) - 29 / 20 * Real.cos (Real.pi * s) -
      3 * (((i : ℕ) : ℝ) + 1)) / (29 / 20) = -Real.cos (Real.pi * s) := by ring
  rw [e, neg_sq, ← Real.sin_sq, Real.sqrt_sq
    (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, Real.pi_pos])
      (by nlinarith [hs.2, Real.pi_pos]))]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = (_ : ℝ)
  ring

/-- The velocity of the loop near the middle of its hole. -/
theorem deriv_loop_top {j : Fin (g + 1)} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : |Handlebody.loopPlace g j s - holeMiddle j| < 2 / 5) :
    ∃ m > (0 : ℝ), deriv (cubeToSpace g ∘ Handlebody.loopStrand g j) s =
      (m, m * deriv (topOrdinate j) (Handlebody.loopPlace g j s), 0) := by
  obtain ⟨-, hs', hp, -⟩ := loop_top hs h
  have hcont : Continuous (Handlebody.loopPlace g j) := by
    have := StateSpace.Handlebody.contDiff_loopProfile.continuous
    unfold Handlebody.loopPlace
    fun_prop
  have hev : ∀ᶠ t in 𝓝 s, t ∈ Icc (0 : ℝ) 1 ∧
      |Handlebody.loopPlace g j t - holeMiddle j| < 2 / 5 :=
    Filter.Eventually.and (Icc_mem_nhds hs'.1 hs'.2)
      ((isOpen_lt (by fun_prop : Continuous fun t => |Handlebody.loopPlace g j t - holeMiddle j|)
        continuous_const).mem_nhds h)
  have hX : HasDerivAt (Handlebody.loopPlace g j)
      (29 / 20 * (Real.pi * Real.sin (Real.pi * s))) s := by
    have h1 : HasDerivAt (fun t : ℝ => holeMiddle j - 29 / 20 * Real.cos (Real.pi * t))
        (29 / 20 * (Real.pi * Real.sin (Real.pi * s))) s :=
      (((((hasDerivAt_id s).const_mul Real.pi).cos).const_mul (29 / 20 : ℝ)).const_sub
        (holeMiddle j)).congr_deriv (by simp; ring)
    exact h1.congr_of_eventuallyEq (hev.mono fun t ht => (loop_top ht.1 ht.2).2.2.1)
  have hk : HasDerivAt (topOrdinate j) (deriv (topOrdinate j) (Handlebody.loopPlace g j s))
      (Handlebody.loopPlace g j s) :=
    ((contDiffAt_topOrdinate (lt_trans h (by norm_num))).differentiableAt (by simp)).hasDerivAt
  refine ⟨29 / 20 * (Real.pi * Real.sin (Real.pi * s)),
    mul_pos (by norm_num) (mul_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hs'.1) (by nlinarith [hs'.2, Real.pi_pos]))), ?_⟩
  show deriv (fun t => cubeToSpace g (Handlebody.loopStrand g j t)) s = _
  rw [((hX.prodMk ((hk.comp s hX).prodMk (hasDerivAt_const s (0 : ℝ)))).congr_of_eventuallyEq
    (hev.mono fun t ht => (loop_top ht.1 ht.2).2.2.2)).deriv, mul_comm (deriv (topOrdinate j) _)]

/-- The angle of the turn, read along the column. -/
def topPhase (j : ℕ) (t : ℝ) : ℝ :=
  2 * Real.pi - turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) (topAbscissa j t)

theorem topPhase_of_le {j : ℕ} {t : ℝ} (h : t ≤ 1 / 10) : topPhase j t = 0 := by
  rw [topPhase, turnAngle, smoothStep_of_ge (by linarith) (by simp only [topAbscissa]; linarith)]
  ring

theorem topPhase_of_ge {j : ℕ} {t : ℝ} (h : 9 / 10 ≤ t) : topPhase j t = 2 * Real.pi := by
  rw [topPhase, turnAngle, smoothStep_of_le (by linarith) (by simp only [topAbscissa]; linarith)]
  ring

theorem isRestingAngle_topPhase (j : ℕ) : IsRestingAngle (topPhase j) := by
  refine ⟨contDiff_const.sub (contDiff_const.mul ((contDiff_smoothStep _ _).comp
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)))), 1 / 10, by norm_num,
    fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [topPhase_of_le ht, topPhase_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    simp
  · rw [topPhase_of_ge (by linarith), topPhase_of_ge (by norm_num : (9 / 10 : ℝ) ≤ 1)]
    simp

/-! ### The turn along the loop -/

/-- The turn on the lines across the plane through the curve above the hole. -/
theorem topTurn_line {j : ℕ} {x : ℝ} (z : ℝ) :
    topTurn j (x, topOrdinate j x, z) = (x, topOrdinate j x -
      turnRatio * z * Real.sin (turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) x),
      z * Real.cos (turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) x)) := by
  by_cases h : |x - holeMiddle j| < 1 / 5
  · rw [topTurn, if_pos ⟨h, by norm_num⟩]
    simp
  · obtain ⟨n, hn⟩ := topAngle_int_of_far (j := j) (q := (x, 0))
      (le_trans (by norm_num) (not_lt.1 h))
    rw [topAngle_eq] at hn
    dsimp only at hn
    have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _
    rw [topTurn_of_turns hn, hn, hs, Real.cos_int_mul_two_pi]
    simp

/-- The derivative of the turn along the column. -/
theorem fderiv_topTurn_chart {j : ℕ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2)
    (hd : DifferentiableAt ℝ (topTurn j) (topChart j (1 / 2, 1 / 2, t))) (a c : ℝ) :
    fderiv ℝ (topTurn j) (topChart j (1 / 2, 1 / 2, t))
        (fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (a, 0, c)) =
      fderiv ℝ (topChart j) (1 / 2, 1 / 2, t)
        (a * Real.cos (topPhase j t), a * Real.sin (topPhase j t), c) := by
  have hp := column_subset_topChartDomain (columnSlab_subset_column (centre_mem_columnSlab ht))
  have ha := abs_topAbscissa_lt j hp.2.2
  rw [topChart_centre] at hd ⊢
  set x := topAbscissa j t with hx
  set T := fderiv ℝ (topTurn j) (x, topOrdinate j x, 0)
  set A := turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) x with hA
  have h1 : T (1, deriv (topOrdinate j) x, 0) = (1, deriv (topOrdinate j) x, 0) := by
    have hk := ((contDiffAt_topOrdinate (lt_trans ha (by norm_num : (2 : ℝ) / 5 < 1 / 2))
      ).differentiableAt (by simp)).hasDerivAt
    have hl : HasDerivAt (fun x => ((x, topOrdinate j x, 0) : ℝ × ℝ × ℝ))
        (1, deriv (topOrdinate j) x, 0) x :=
      (hasDerivAt_id x).prodMk (hk.prodMk (hasDerivAt_const x 0))
    exact (hd.hasFDerivAt.comp_hasDerivAt x hl).unique
      (hl.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [topTurn_line]))
  have h2 : T (0, 0, 1) = (0, -(turnRatio * Real.sin A), Real.cos A) := by
    have hl : HasDerivAt (fun z : ℝ => ((x, topOrdinate j x, z) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
      (hasDerivAt_const 0 _).prodMk ((hasDerivAt_const 0 _).prodMk (hasDerivAt_id 0))
    have hr : HasDerivAt (fun z : ℝ => ((x, topOrdinate j x - turnRatio * z * Real.sin A,
        z * Real.cos A) : ℝ × ℝ × ℝ)) (0, -(turnRatio * Real.sin A), Real.cos A) 0 :=
      (hasDerivAt_const 0 _).prodMk
        ((((((hasDerivAt_id (0 : ℝ)).const_mul turnRatio).mul_const (Real.sin A)).const_sub
          (topOrdinate j x)).congr_deriv (by ring)).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos A)).congr_deriv (by ring)))
    exact (hd.hasFDerivAt.comp_hasDerivAt 0 hl).unique
      (hr.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [topTurn_line, hA]))
  have e : fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (a, 0, c) =
      (-(c / 4)) • ((1, deriv (topOrdinate j) x, 0) : ℝ × ℝ × ℝ) +
        (layer * a) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    rw [fderiv_topChart hp]
    simp [hx]
  rw [e, map_add, map_smul, map_smul, h1, h2, fderiv_topChart hp]
  have hc : Real.cos (topPhase j t) = Real.cos A := by rw [topPhase, Real.cos_two_pi_sub]
  have hs : Real.sin (topPhase j t) = -Real.sin A := by rw [topPhase, Real.sin_two_pi_sub]
  have hL := layer_pos.ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hc, hs, turnRatio, ← hx]
  · field_simp
  · ring

/-! ### The figures -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (footRow g X)}

variable (φ) in
/-- The graph outside the column. -/
def topRest (j : Fin (g + 1)) : Figure C :=
  ({z ∈ (graphFigure g X φ).1 | z.1 ∉ topChart j '' columnSlab}, (graphFigure g X φ).2)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_turnColumn_map (j : ℕ) (Y : C) (ψ : ℝ → ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((turnColumn Y ψ).map (topChart j)).1 ↔ ∃ t ∈ Ioo (-1 : ℝ) 2, ∃ x > (0 : ℝ),
      ∃ y > (0 : ℝ), ∃ w : ℝ, z = (topChart j (1 / 2, 1 / 2, t),
        fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (0, 0, x),
        fderiv ℝ (topChart j) (1 / 2, 1 / 2, t)
          (y * Real.cos (ψ t), y * Real.sin (ψ t), w), Y) := by
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, rfl⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩

/-- **The filling is straight in the column.** -/
theorem graphFigure_eq_top (j : Fin (g + 1)) :
    graphFigure g X φ =
      topRest φ j ⊔ (turnColumn (X j) fun _ => 0).map (topChart j) := by
  refine Prod.ext (Set.ext fun z => ?_) (by simp [topRest, turnColumn, Figure.map])
  simp only [topRest, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq, mem_turnColumn_map,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  constructor
  · intro hz
    refine or_iff_not_imp_left.2 fun hn => ?_
    have hin : z.1 ∈ topChart j '' columnSlab := by
      by_contra h
      exact hn ⟨hz, h⟩
    obtain ⟨i, s, hs, a, ha, b, hb, c, rfl⟩ := mem_graphFigure.1 hz
    obtain ⟨⟨p1, p2, t⟩, hp, e⟩ := hin
    have e1 : topAbscissa j t = Handlebody.loopPlace g i s := by
      have := congrArg Prod.fst e
      rwa [Handlebody.loopStrand, cubeToSpace_xinv] at this
    have hlt := abs_topAbscissa_lt j (column_subset_topChartDomain
      (columnSlab_subset_column hp)).2.2
    rw [e1] at hlt
    obtain ⟨rfl, -, -, hL⟩ := loop_top hs hlt
    obtain ⟨m, hm, hd⟩ := deriv_loop_top hs hlt
    have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ topChartDomain :=
      column_subset_topChartDomain (columnSlab_subset_column (centre_mem_columnSlab hp.2))
    refine ⟨t, hp.2, 4 * (a * m), by positivity, b, hb, -(4 * (c * m)), ?_⟩
    simp only [fderiv_topChart hq, hd, hL, topChart_centre, e1]
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext
      (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)) <;> simp <;> ring
  · rintro (⟨hz, -⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩)
    · exact hz
    have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ topChartDomain :=
      column_subset_topChartDomain (columnSlab_subset_column (centre_mem_columnSlab ht))
    have hlt := abs_topAbscissa_lt j hq.2.2
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    have hcont : Continuous (Handlebody.loopPlace g j) := by
      have := StateSpace.Handlebody.contDiff_loopProfile.continuous
      unfold Handlebody.loopPlace
      fun_prop
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show topAbscissa j t ∈ Icc (Handlebody.loopPlace g j 0) (Handlebody.loopPlace g j 1) by
        simp only [holeMiddle] at h1 h2
        simp only [Handlebody.loopPlace, mem_Icc,
          StateSpace.Handlebody.loopProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
          StateSpace.Handlebody.loopProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
        constructor <;> linarith)
    rw [← hse] at hlt
    obtain ⟨-, -, -, hL⟩ := loop_top hs hlt
    obtain ⟨m, hm, hd⟩ := deriv_loop_top hs hlt
    refine mem_graphFigure.2 ⟨j, s, hs, x / 4 / m, by positivity, y, hy, -(w / 4 / m), ?_⟩
    simp only [fderiv_topChart hq, hd, hL, topChart_centre, ← hse]
    refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext
      (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)) <;> simp <;> field_simp

/-- The turn is the identity near the graph outside the column. -/
theorem topTurn_eventuallyEq {j : Fin (g + 1)} {q : ℝ × ℝ × ℝ} (hq : q ∈ graphPoints g)
    (h : q ∉ topChart j '' columnSlab) : topTurn j =ᶠ[𝓝 q] id := by
  obtain ⟨hz, h' | h' | ⟨h1, h2⟩⟩ := graphPoints_top j hq
  · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1)
      continuous_const).mem_nhds h'] with p hp
    rw [topTurn, if_neg fun hc => ?_]
    · rfl
    · have := (topOrdinate_mem (hc.1.trans (by norm_num))).1
      linarith [(abs_lt.1 hc.2).1, show p.2.1 < -(1 / 2) from hp]
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - holeMiddle j|)).mem_nhds h']
      with p hp
    obtain ⟨n, hn⟩ := topAngle_int_of_far (j := j) (q := (p.1, 0))
      (le_trans (by norm_num) (le_of_lt hp))
    rw [topAngle_eq] at hn
    exact topTurn_of_turns hn
  · refine absurd ?_ h
    have e : q = (q.1, topOrdinate j q.1, 0) := Prod.ext rfl (Prod.ext h2 hz)
    rw [e]
    exact mem_columnSlab_of_top j (h1.trans (by norm_num))

/-- The turn fixes the graph. -/
theorem topTurn_graphPoints (j : Fin (g + 1)) {q : ℝ × ℝ × ℝ} (hq : q ∈ graphPoints g) :
    topTurn j q = q := by
  by_cases h : q ∈ topChart j '' columnSlab
  · obtain ⟨hz, -⟩ := graphPoints_top j hq
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨_, hpl, he⟩ := hq
    rcases hpl with hpl | hpl
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hpl
      have hlt := abs_topAbscissa_lt j (column_subset_topChartDomain
        (columnSlab_subset_column hp)).2.2
      have e1 := congrArg Prod.fst he
      rw [Handlebody.loopStrand, cubeToSpace_xinv] at e1
      change Handlebody.loopPlace g i s = topAbscissa j p.2.2 at e1
      rw [← e1] at hlt
      obtain ⟨-, -, -, hL⟩ := loop_top hs hlt
      rw [← he, hL, topTurn_line]
      simp
    · obtain ⟨u, hu, rfl⟩ := hpl
      have := topChart_ordinate_pos (j := (j : ℕ)) (columnSlab_subset_column hp)
      rw [← he, StateSpace.Handlebody.handleSquare, cubeToSpace_xinv] at this
      have h2 : u.2 ≤ 1 := hu.2.2
      dsimp only at this
      linarith
  · exact (topTurn_eventuallyEq hq h).eq_of_nhds

/-- **The turned filling shows a full turn in the column.** -/
theorem graphFigure_map_topTurn (j : Fin (g + 1))
    (hd : ∀ q ∈ graphPoints g, q ∈ Handlebody.openSolid g → DifferentiableAt ℝ (topTurn j) q) :
    (graphFigure g X φ).map (topTurn j) =
      topRest φ j ⊔ (turnColumn (X j) (topPhase j)).map (topChart j) := by
  have hrest : ∀ z ∈ (topRest φ j).1, ((topTurn j) z.1, fderiv ℝ (topTurn j) z.1 z.2.1,
      fderiv ℝ (topTurn j) z.1 z.2.2.1, z.2.2.2) = z := fun z hz => by
    have e := topTurn_eventuallyEq (graphFigure_mem.1 z hz.1).1 hz.2
    rw [e.eq_of_nhds, e.fderiv_eq, fderiv_id]
    rfl
  have hcol : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x > (0 : ℝ), ∀ y > (0 : ℝ), ∀ w : ℝ,
      ((topTurn j (topChart j (1 / 2, 1 / 2, t)),
        fderiv ℝ (topTurn j) (topChart j (1 / 2, 1 / 2, t))
          (fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (0, 0, x)),
        fderiv ℝ (topTurn j) (topChart j (1 / 2, 1 / 2, t))
          (fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (y, 0, w)), X j) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      (topChart j (1 / 2, 1 / 2, t), fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (0, 0, x),
        fderiv ℝ (topChart j) (1 / 2, 1 / 2, t)
          (y * Real.cos (topPhase j t), y * Real.sin (topPhase j t), w), X j) := by
    intro t ht x hx y hy w
    have hmem : ((topChart j (1 / 2, 1 / 2, t),
        fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (0, 0, x),
        fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (y, 0, w), X j) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ (graphFigure g X φ).1 := by
      rw [graphFigure_eq_top j]
      exact Or.inr ((mem_turnColumn_map _ _ _ _).2 ⟨t, ht, x, hx, y, hy, w, by simp⟩)
    obtain ⟨hg1, hg2⟩ := graphFigure_mem.1 _ hmem
    rw [fderiv_topTurn_chart ht (hd _ hg1 hg2), fderiv_topTurn_chart ht (hd _ hg1 hg2),
      topTurn_graphPoints j hg1]
    simp
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      rw [graphFigure_eq_top j] at hz₀
      rcases hz₀ with hz₀ | hz₀
      · refine Or.inl ?_
        show _ ∈ (topRest φ j).1
        simp only [hrest z₀ hz₀]
        exact hz₀
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_turnColumn_map _ _ _ _).1 hz₀
        simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
        exact Or.inr ((mem_turnColumn_map _ _ _ _).2
          ⟨t, ht, x, hx, y, hy, w, hcol t ht x hx y hy w⟩)
    · rintro (hz | hz)
      · exact ⟨z, hz.1, hrest z hz⟩
      · obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_turnColumn_map _ _ _ _).1 hz
        refine ⟨(topChart j (1 / 2, 1 / 2, t), fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (0, 0, x),
          fderiv ℝ (topChart j) (1 / 2, 1 / 2, t) (y, 0, w), X j), ?_, hcol t ht x hx y hy w⟩
        rw [graphFigure_eq_top j]
        exact Or.inr ((mem_turnColumn_map _ _ _ _).2 ⟨t, ht, x, hx, y, hy, w, by simp⟩)
  · have hfix : ∀ w ∈ (graphFigure g X φ).2, (topTurn j ∘ w.1, w.2) = w := fun w hw =>
      Prod.ext (funext fun q => topTurn_graphPoints j (graphFigure_mem.2 w hw q).1) rfl
    show (fun w => (topTurn j ∘ w.1, w.2)) '' (graphFigure g X φ).2 = _
    rw [image_congr (g := id) hfix, image_id]
    simp [topRest, turnColumn, Figure.map]

/-! ### The value -/

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The value of the turn of one loop.** -/
theorem fillingVector_topTurn (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Φ : HandlebodyDiffeo g)
    (hΦ : (StateSpace.Handlebody.bordism g).orientation.Preserves
      (StateSpace.Handlebody.bordism g).orientation Φ)
    (j : Fin (g + 1)) (h : IsTurnNearGraph g (topTurn j) Φ)
    (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)) {a : k}
    (ha : θ.hom.app (X j) = a • 𝟙 (X j)) :
    fillingVector Z.map Z.unit (turnedFilling Φ hΦ X φ) =
      a • fillingVector Z.map Z.unit (handleFilling g X φ) := by
  have h0 := RT.isRestingAngle_zero
  have h1 := isRestingAngle_topPhase j
  obtain ⟨E₀, hE₀⟩ := (pointTurn (X j) h0).exists_diagram (centrePoint (X j)) (centrePoint (X j))
    (RT.pts_boundary_pointTurn (X j) h0).1 (RT.pts_boundary_pointTurn (X j) h0).2
  obtain ⟨E₁, hE₁⟩ := (pointTurn (X j) h1).exists_diagram (centrePoint (X j)) (centrePoint (X j))
    (RT.pts_boundary_pointTurn (X j) h1).1 (RT.pts_boundary_pointTurn (X j) h1).2
  have hθX : θ.hom.app (centrePoint (X j)).evalObj = a • 𝟙 (centrePoint (X j)).evalObj := by
    have key : ∀ Y : C, Y = X j → θ.hom.app Y = a • 𝟙 Y := by rintro _ rfl; exact ha
    exact key _ (Boundary.evalObj_of_pts_eq_singleton
      (a := ((1 / 2, 1 / 2), (1, 0), X j, true)) rfl rfl)
  have hnone : ∀ (E : Diagram (centrePoint (X j)) (centrePoint (X j))), E.figure.2 = ∅ →
      ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).1 = 1 / 2 ∧
        ∃ s : ℝ, 0 < s ∧ fderiv ℝ (E.plaque c) q (0, 1) = (0, 0, s) := fun E hE c => by
    exact (Fin.cast (E.coupons_eq_zero_of_figure hE) c).elim0
  have key := sum_smul_fillingVector_spaceColumn (g := g) Z hθ hD
    (RT.isCentred_centrePoint (X j)) (RT.isCentred_centrePoint (X j)) ![E₀, E₁]
    (Fin.forall_fin_two.2 ⟨hnone E₀ (by rw [hE₀]; rfl), hnone E₁ (by rw [hE₁]; rfl)⟩)
    ![a, -1] ?_ isOpen_topChartDomain column_subset_topChartDomain (contDiffOn_topChart j)
    (injective_topChart j).injOn (fun p hp => preservesAt_topChart hp) (topChart_mem_openSolid j)
    (R := topRest φ j) (fun z hz => ⟨(graphFigure_mem.1 z hz.1).2, hz.2⟩)
    (fun w hw q => ⟨(graphFigure_mem.2 w hw q).2, fun ⟨p, hp, e⟩ => by
      have := topChart_ordinate_pos (j := (j : ℕ)) hp
      rw [e] at this
      linarith [graphFigure_coupon_ordinate hw q]⟩)
    ![handleFilling g X φ, turnedFilling Φ hΦ X φ]
    (Fin.forall_fin_two.2 ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩)
  · rw [Fin.sum_univ_two] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul] at key
    exact (add_neg_eq_zero.1 key).symm
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RT.presentedVal_pointTurn_rest hθ.1.2 (X j) h0 hE₀ (fun _ => rfl),
      RT.presentedVal_pointTurn hθ.1.2 (X j) h1 hE₁ (topPhase_of_le (by norm_num))
        (topPhase_of_ge (by norm_num)), hθX]
    simp
  · refine (figure_handleFilling_space X φ).trans (congrArg _ ?_)
    show _ = topRest φ j ⊔ (RT.drawingColumn _ _ E₀.figure).map (topChart j)
    rw [RT.drawingColumn_pointTurn (X j) h0 hE₀]
    exact graphFigure_eq_top j
  · refine (figure_turnedFilling_space Φ hΦ h (fun q hq => ?_) X φ).trans (congrArg _ ?_)
    · rw [topTurn_graphPoints j hq]
      exact graphPoints_subset_openSolid X φ hq
    show _ = topRest φ j ⊔ (RT.drawingColumn _ _ E₁.figure).map (topChart j)
    rw [RT.drawingColumn_pointTurn (X j) h1 hE₁]
    exact graphFigure_map_topTurn j fun q hq hs => differentiableAt_of_isTurnNearGraph h hq hs

end DefectTQFT.HandlebodyModel

end
