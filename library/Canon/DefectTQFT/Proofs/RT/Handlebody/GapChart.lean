/-
The column of space round the coupon and the feet of the loops.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapNearGraph
import Canon.DefectTQFT.Proofs.RT.Handlebody.SpaceFigures

/-!
# The column round the coupon

The coupon and all feet of the loops up to above the turn of two neighbouring feet lie in one
column of space. The column is stretched sideways so that the two feet are in its third quarter,
where it is undistorted, and upwards so that the coupon is in the lower and the turn in the upper
half of its middle cube.

## Main definitions

* `DefectTQFT.HandlebodyModel.gapChart`: the column.
* `DefectTQFT.HandlebodyModel.gapSpin`: the turn of the two feet, read in the column.

## Main results

* `DefectTQFT.HandlebodyModel.gapTurn_gapChart`: near the plane of the holes it is the turn.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DGGPR.StateSpace (Handlebody.openSolid)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

/-- The abscissa of the foot `n` of the loops, left to right. -/
def footAbscissa (n : ℕ) : ℝ :=
  31 / 20 + 3 / 2 * (n : ℝ) + 7 / 5 * ((n % 2 : ℕ) : ℝ)

theorem footAbscissa_lt {a b : ℕ} (h : a < b) : footAbscissa a < footAbscissa b := by
  have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have h2 : ((a % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt a two_pos)
  have h3 : (0 : ℝ) ≤ ((b % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [footAbscissa]
  linarith

theorem footAbscissa_two_mul (i : ℕ) : footAbscissa (2 * i) = 3 * ((i : ℝ) + 1) - 29 / 20 := by
  simp [footAbscissa]
  ring

theorem footAbscissa_two_mul_add_one (i : ℕ) :
    footAbscissa (2 * i + 1) = 3 * ((i : ℝ) + 1) + 29 / 20 := by
  simp [footAbscissa, Nat.add_mod]
  ring

theorem footAbscissa_mem {g n : ℕ} (hn : n < 2 * (g + 1)) :
    footAbscissa n ∈ Ioo (-(6 / 5) : ℝ) (3 * g + 447 / 100) := by
  have h0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · simp only [footAbscissa]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · refine lt_of_le_of_lt ?_ (show (3 : ℝ) * g + 89 / 20 < 3 * g + 447 / 100 by linarith)
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (show n < (2 * g + 1) + 1 by omega)) with rfl | h
    · rw [footAbscissa_two_mul_add_one]
      linarith
    · refine ((footAbscissa_lt h).trans_le ?_).le
      rw [footAbscissa_two_mul_add_one]
      linarith

/-! ### The two coordinates -/

/-- The abscissa along the second coordinate of the column for the gap after the hole `j`. -/
def gapAbscissa (g j : ℕ) (b : ℝ) : ℝ :=
  gapMiddle j + (b - 5 / 8) -
    (gapMiddle j + 27 / 40) * (1 - smoothStep 0 (1 / 2) b) +
      (3 * g + 4096 / 1000 - gapMiddle j) * smoothStep (3 / 4) 1 b

theorem gapAbscissa_of_mem {j : ℕ} {b : ℝ} (hb : b ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    gapAbscissa g j b = gapMiddle j + (b - 5 / 8) := by
  rw [gapAbscissa, smoothStep_of_ge (by norm_num) hb.1, smoothStep_of_le (by norm_num) hb.2]
  ring

theorem gapMiddle_le (j : Fin g) : gapMiddle j ≤ 3 * g + 3 / 2 := by
  have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  simp only [gapMiddle]
  linarith

theorem gapMiddle_pos (j : ℕ) : 0 < gapMiddle j := by
  unfold gapMiddle
  positivity

theorem gapAbscissa_zero (j : ℕ) : gapAbscissa g j 0 = -(13 / 10) := by
  rw [gapAbscissa, smoothStep_of_le (by norm_num) le_rfl, smoothStep_of_le (by norm_num)
    (by norm_num)]
  ring

theorem gapAbscissa_one (j : ℕ) : gapAbscissa g j 1 = 3 * g + 4471 / 1000 := by
  rw [gapAbscissa, smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num)
    le_rfl]
  ring

theorem contDiff_gapAbscissa (g j : ℕ) : ContDiff ℝ ∞ (gapAbscissa g j) := by
  have := contDiff_smoothStep 0 (1 / 2)
  have := contDiff_smoothStep (3 / 4) 1
  unfold gapAbscissa
  fun_prop

theorem deriv_gapAbscissa_pos (j : Fin g) (b : ℝ) : 0 < deriv (gapAbscissa g j) b := by
  have h1 := ((contDiff_smoothStep 0 (1 / 2)).differentiable (by simp) b).hasDerivAt
  have h2 := ((contDiff_smoothStep (3 / 4) 1).differentiable (by simp) b).hasDerivAt
  have h := (((((hasDerivAt_id b).sub_const (5 / 8 : ℝ)).const_add (gapMiddle j)).sub
    ((h1.const_sub 1).const_mul (gapMiddle j + 27 / 40))).add
      (h2.const_mul (3 * (g : ℝ) + 4096 / 1000 - gapMiddle j)))
  rw [show deriv (gapAbscissa g j) b = _ from h.deriv]
  have := mul_nonneg (show (0 : ℝ) ≤ gapMiddle j + 27 / 40 by linarith [gapMiddle_pos (j : ℕ)])
    (deriv_smoothStep_nonneg (show (0 : ℝ) < 1 / 2 by norm_num) b)
  have := mul_nonneg (show (0 : ℝ) ≤ 3 * (g : ℝ) + 4096 / 1000 - gapMiddle j by
    linarith [gapMiddle_le j]) (deriv_smoothStep_nonneg (show (3 / 4 : ℝ) < 1 by norm_num) b)
  linarith

theorem strictMono_gapAbscissa (j : Fin g) : StrictMono (gapAbscissa g j) :=
  strictMono_of_deriv_pos (deriv_gapAbscissa_pos j)

/-- The place in the column over an abscissa. -/
def gapPreimage (g j : ℕ) (x : ℝ) : ℝ :=
  Function.invFun (gapAbscissa g j) x

theorem gapPreimage_abscissa (j : Fin g) (b : ℝ) : gapPreimage g j (gapAbscissa g j b) = b :=
  Function.leftInverse_invFun (strictMono_gapAbscissa j).injective b

theorem gapAbscissa_place (j : Fin g) {x : ℝ}
    (hx : x ∈ Icc (-(13 / 10) : ℝ) (3 * g + 4471 / 1000)) :
    gapAbscissa g j (gapPreimage g j x) = x ∧ gapPreimage g j x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨b, hb, rfl⟩ := intermediate_value_Icc zero_le_one
    (contDiff_gapAbscissa g j).continuous.continuousOn
    (show x ∈ Icc (gapAbscissa g j 0) (gapAbscissa g j 1) by
      rwa [gapAbscissa_zero, gapAbscissa_one])
  rw [gapPreimage_abscissa]
  exact ⟨rfl, hb⟩

/-- The ordinate along the height of the column. -/
def gapLevel (h : ℝ) : ℝ :=
  -(2105 / 1000) + h / 250 + 1 / 4 * smoothStep (1 / 8) (3 / 8) h +
    601 / 1000 * smoothStep (5 / 8) (7 / 8) h

theorem contDiff_gapLevel : ContDiff ℝ ∞ gapLevel := by
  have := contDiff_smoothStep (1 / 8) (3 / 8)
  have := contDiff_smoothStep (5 / 8) (7 / 8)
  unfold gapLevel
  fun_prop

theorem deriv_gapLevel_pos (h : ℝ) : 0 < deriv gapLevel h := by
  have h1 := ((contDiff_smoothStep (1 / 8) (3 / 8)).differentiable (by simp) h).hasDerivAt
  have h2 := ((contDiff_smoothStep (5 / 8) (7 / 8)).differentiable (by simp) h).hasDerivAt
  have hd := ((((hasDerivAt_id h).div_const (250 : ℝ)).const_add (-(2105 / 1000) : ℝ)).add
    (h1.const_mul (1 / 4 : ℝ))).add (h2.const_mul (601 / 1000 : ℝ))
  rw [show deriv gapLevel h = _ from hd.deriv]
  linarith [deriv_smoothStep_nonneg (show (1 / 8 : ℝ) < 3 / 8 by norm_num) h,
    deriv_smoothStep_nonneg (show (5 / 8 : ℝ) < 7 / 8 by norm_num) h]

theorem strictMono_gapLevel : StrictMono gapLevel :=
  strictMono_of_deriv_pos deriv_gapLevel_pos

theorem gapLevel_neg_one : gapLevel (-1) = -(2109 / 1000) := by
  rw [gapLevel, smoothStep_of_le (by norm_num) (by norm_num), smoothStep_of_le (by norm_num)
    (by norm_num)]
  norm_num

theorem gapLevel_zero : gapLevel 0 = -(2105 / 1000) := by
  rw [gapLevel, smoothStep_of_le (by norm_num) (by norm_num), smoothStep_of_le (by norm_num)
    (by norm_num)]
  norm_num

theorem gapLevel_half : gapLevel (1 / 2) = -(1853 / 1000) := by
  rw [gapLevel, smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_le (by norm_num)
    (by norm_num)]
  norm_num

theorem gapLevel_five_eighths : gapLevel (5 / 8) = -(18525 / 10000) := by
  rw [gapLevel, smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_le (by norm_num)
    (by norm_num)]
  norm_num

theorem gapLevel_seven_eighths : gapLevel (7 / 8) = -(12505 / 10000) := by
  rw [gapLevel, smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num)
    (by norm_num)]
  norm_num

theorem gapLevel_two : gapLevel 2 = -(1246 / 1000) := by
  rw [gapLevel, smoothStep_of_ge (by norm_num) (by norm_num), smoothStep_of_ge (by norm_num)
    (by norm_num)]
  norm_num

/-- The height in the column over an ordinate. -/
def gapHeight (y : ℝ) : ℝ :=
  Function.invFun gapLevel y

theorem gapLevel_height {y : ℝ} (hy : y ∈ Icc (-(2109 / 1000) : ℝ) (-(1246 / 1000))) :
    gapLevel (gapHeight y) = y ∧ gapHeight y ∈ Icc (-1 : ℝ) 2 := by
  obtain ⟨h, hh, rfl⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 2 by norm_num)
    contDiff_gapLevel.continuous.continuousOn
    (show y ∈ Icc (gapLevel (-1)) (gapLevel 2) by rwa [gapLevel_neg_one, gapLevel_two])
  rw [gapHeight, Function.leftInverse_invFun strictMono_gapLevel.injective h]
  exact ⟨rfl, hh⟩

/-! ### The chart -/

/-- The column round the coupon and the feet for the gap after the hole `j`. -/
def gapChart (g j : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (gapAbscissa g j p.2.1, gapLevel p.2.2, layer * (p.1 - 1 / 2))

theorem contDiff_gapChart (g j : ℕ) : ContDiff ℝ ∞ (gapChart g j) :=
  ((contDiff_gapAbscissa g j).comp contDiff_snd.fst).prodMk
    ((contDiff_gapLevel.comp contDiff_snd.snd).prodMk
      (contDiff_const.mul (contDiff_fst.sub contDiff_const)))

theorem injective_gapChart (j : Fin g) : Function.Injective (gapChart g j) := fun p q h => by
  simp only [gapChart, Prod.mk.injEq] at h
  refine Prod.ext ?_ (Prod.ext ((strictMono_gapAbscissa j).injective h.1)
    (strictMono_gapLevel.injective h.2.1))
  linarith [mul_left_cancel₀ layer_pos.ne' h.2.2]

/-- The derivative of the column. -/
theorem fderiv_gapChart (g j : ℕ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (gapChart g j) p v = (v.2.1 * deriv (gapAbscissa g j) p.2.1,
      v.2.2 * deriv gapLevel p.2.2, layer * v.1) := by
  have h1 := ((contDiff_gapAbscissa g j).differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt
    p ((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have h2 := (contDiff_gapLevel.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt
    p ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  have h3 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).const_mul layer
  rw [show fderiv ℝ (gapChart g j) p = _ from (h1.prodMk (h2.prodMk h3)).fderiv]
  simp
  exact ⟨mul_comm _ _, mul_comm _ _⟩

theorem preservesAt_gapChart (j : Fin g) (p : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (gapChart g j) p := by
  refine preservesAt_space_of_det3_pos ?_
  simp only [fderiv_gapChart, det3]
  simp
  exact mul_pos layer_pos (mul_pos (deriv_gapAbscissa_pos j _) (deriv_gapLevel_pos _))

/-- The column lies inside the handlebody. -/
theorem gapChart_mem_openSolid (j : Fin g) :
    MapsTo (gapChart g j) column (Handlebody.openSolid g) := fun p hp => by
  simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc] at hp
  obtain ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, hc, hc'⟩ := hp
  have hx := (strictMono_gapAbscissa j).monotone hb
  have hx' := (strictMono_gapAbscissa j).monotone hb'
  have hy := strictMono_gapLevel.monotone hc
  have hy' := strictMono_gapLevel.monotone hc'
  rw [gapAbscissa_zero] at hx
  rw [gapAbscissa_one] at hx'
  rw [gapLevel_neg_one] at hy
  rw [gapLevel_two] at hy'
  show Canon.StandardCollar.level (g + 1) / 2 < Canon.HandlebodyProfile.rounded _ _
  rw [Canon.HandlebodyProfile.rounded, Canon.HandlebodyProfile.profile_eq_edge fun k => ?_]
  · have h2 : Skein.ofCoords3 (gapChart g j p) 2 = layer * (p.1 - 1 / 2) := by
      simp [gapChart, Skein.ofCoords3_apply]
    rw [h2, mul_pow, show layer ^ 2 = Canon.HandlebodyProfile.edge / 4 by
      rw [layer, div_pow, Real.sq_sqrt Canon.HandlebodyProfile.edge_pos.le]; norm_num]
    have h3 : (p.1 - 1 / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 Canon.HandlebodyProfile.edge_pos.le,
      middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos]
  have hg := Nat.cast_nonneg (α := ℝ) g
  have hy2 : (1246 / 1000 : ℝ) ^ 2 ≤ gapLevel p.2.2 ^ 2 ∧
      gapLevel p.2.2 ^ 2 ≤ (2109 / 1000 : ℝ) ^ 2 :=
    ⟨by nlinarith, by nlinarith⟩
  cases k with
  | none =>
    simp [Canon.HandlebodyProfile.factor, gapChart, Skein.ofCoords3_apply]
    have h2 : gapAbscissa g j p.2.1 ^ 2 ≤ (3 * (g : ℝ) + 4471 / 1000) ^ 2 :=
      sq_le_sq' (by linarith) hx'
    nlinarith
  | some i =>
    simp [Canon.HandlebodyProfile.factor, gapChart, Skein.ofCoords3_apply]
    nlinarith [sq_nonneg (gapAbscissa g j p.2.1 - 3 * (((i : ℕ) : ℝ) + 1))]

/-! ### The turn in the column -/

/-- The angle of the turn at a height of the column. -/
def gapPhase (h : ℝ) : ℝ :=
  turnAngle (-(17 / 10)) (-(13 / 10)) (gapLevel h)

theorem gapPhase_of_le {h : ℝ} (hh : h ≤ 5 / 8) : gapPhase h = 0 := by
  rw [gapPhase, turnAngle, smoothStep_of_le (by norm_num)
    ((strictMono_gapLevel.monotone hh).trans (by rw [gapLevel_five_eighths]; norm_num))]
  ring

theorem gapPhase_of_ge {h : ℝ} (hh : 7 / 8 ≤ h) : gapPhase h = 2 * Real.pi := by
  rw [gapPhase, turnAngle, smoothStep_of_ge (by norm_num)
    (le_trans (by rw [gapLevel_seven_eighths]; norm_num) (strictMono_gapLevel.monotone hh))]
  ring

theorem contDiff_gapPhase : ContDiff ℝ ∞ gapPhase :=
  contDiff_const.mul ((contDiff_smoothStep _ _).comp contDiff_gapLevel)

/-- The turn of the two feet, read in the column. -/
def gapSpin (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if |p.2.1 - 5 / 8| < 1 / 10 then
    (1 / 2 + (p.1 - 1 / 2) * Real.cos (gapPhase p.2.2) -
        4 * (p.2.1 - 5 / 8) * Real.sin (gapPhase p.2.2),
      5 / 8 + (p.2.1 - 5 / 8) * Real.cos (gapPhase p.2.2) +
        (p.1 - 1 / 2) / 4 * Real.sin (gapPhase p.2.2), p.2.2)
  else p

theorem gapSpin_eq_id {p : ℝ × ℝ × ℝ}
    (h : 1 / 10 < |p.2.1 - 5 / 8| ∨ p.2.2 < 5 / 8 ∨ 7 / 8 < p.2.2) :
    gapSpin =ᶠ[𝓝 p] id := by
  have hb : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1 - 5 / 8| := by fun_prop
  have hh : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  have key : ∀ q : ℝ × ℝ × ℝ, Real.cos (gapPhase q.2.2) = 1 → Real.sin (gapPhase q.2.2) = 0 →
      gapSpin q = id q := fun q hc hs => by
    rw [gapSpin]
    split_ifs
    · simp [hc, hs]
    · rfl
  rcases h with h | h | h
  · filter_upwards [(isOpen_lt continuous_const hb).mem_nhds h] with q hq
    exact if_neg (not_lt.2 (le_of_lt hq))
  · filter_upwards [(isOpen_lt hh continuous_const).mem_nhds h] with q hq
    exact key q (by simp [gapPhase_of_le (le_of_lt hq)]) (by simp [gapPhase_of_le (le_of_lt hq)])
  · filter_upwards [(isOpen_lt continuous_const hh).mem_nhds h] with q hq
    exact key q (by simp [gapPhase_of_ge (le_of_lt hq)]) (by simp [gapPhase_of_ge (le_of_lt hq)])

/-- **Near the plane of the holes the turn of the column is the turn of space.** -/
theorem gapTurn_gapChart (j : Fin g) {p : ℝ × ℝ × ℝ} (hp : |p.1 - 1 / 2| < 1 / 20) :
    gapTurn j (gapChart g j p) = gapChart g j (gapSpin p) := by
  have e1 : gapAbscissa g j (21 / 40) = gapMiddle j - 1 / 10 := by
    rw [gapAbscissa_of_mem ⟨by norm_num, by norm_num⟩]; ring
  have e2 : gapAbscissa g j (29 / 40) = gapMiddle j + 1 / 10 := by
    rw [gapAbscissa_of_mem ⟨by norm_num, by norm_num⟩]; ring
  by_cases hb : |p.2.1 - 5 / 8| < 1 / 10
  · obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    have hx : gapAbscissa g j p.2.1 = gapMiddle j + (p.2.1 - 5 / 8) :=
      gapAbscissa_of_mem ⟨by linarith, by linarith⟩
    obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
    have hu : |(p.2.1 - 5 / 8) * Real.cos (gapPhase p.2.2) +
        (p.1 - 1 / 2) / 4 * Real.sin (gapPhase p.2.2)| ≤ 1 / 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |(p.1 - 1 / 2) / 4| ≤ 1 / 80 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (p.2.1 - 5 / 8), abs_nonneg ((p.1 - 1 / 2) / 4),
        Real.abs_cos_le_one (gapPhase p.2.2), Real.abs_sin_le_one (gapPhase p.2.2)]
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    rw [gapSpin, if_pos hb]
    simp only [gapChart]
    rw [gapTurn, if_pos (by simpa [hx] using hb)]
    have hx' : gapAbscissa g j (5 / 8 + (p.2.1 - 5 / 8) * Real.cos (gapPhase p.2.2) +
        (p.1 - 1 / 2) / 4 * Real.sin (gapPhase p.2.2)) = gapMiddle j +
          ((p.2.1 - 5 / 8) * Real.cos (gapPhase p.2.2) +
            (p.1 - 1 / 2) / 4 * Real.sin (gapPhase p.2.2)) := by
      rw [gapAbscissa_of_mem ⟨by linarith, by linarith⟩]; ring
    have hL := layer_pos.ne'
    rw [hx', hx]
    simp only [gapPhase, turnRatio]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only
      field_simp
      ring
    · simp only
      field_simp
      ring
  · rw [gapSpin, if_neg hb, gapTurn, if_neg fun h => hb ?_]
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    simp only [gapChart] at h1 h2
    rw [abs_lt]
    constructor
    · have := (strictMono_gapAbscissa j).lt_iff_lt (a := 21 / 40) (b := p.2.1)
      linarith [this.1 (by rw [e1]; linarith)]
    · have := (strictMono_gapAbscissa j).lt_iff_lt (a := p.2.1) (b := 29 / 40)
      linarith [this.1 (by rw [e2]; linarith)]

end DefectTQFT.HandlebodyModel

end
