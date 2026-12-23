/-
The way along a loop from its left foot up over the top.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapFigures
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopNearGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# From the left foot of a loop over its top

Along a loop, from its left foot to short beyond the top, the sum of abscissa and ordinate grows,
so that part of the loop is a graph over this sum.

## Main definitions

* `FieldTheoryResults.DGGPR.pathPoint`: the loop over a hole, in space.
* `FieldTheoryResults.DGGPR.pathLevel`: the sum of its coordinates.

## Main results

* `FieldTheoryResults.DGGPR.exists_footAxis`: the abscissa over the sum, with a ratio and an angle.
-/

open scoped ContDiff Topology
open Set Filter Function RibbonGraphB
open DGGPR.StateSpace (Handlebody.loopPlace Handlebody.loopProfile Handlebody.loopHeight
  Handlebody.loopStrand)
open DefectTQFT.HandlebodyModel (holeMiddle turnRatio turnRatio_pos turnAngle footAbscissa
  footAbscissa_two_mul cubeToSpace cubeToSpace_xinv)

noncomputable section

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (j : Fin (g + 1))

/-- The loop over the hole `j` in space. -/
def pathPoint (t : ℝ) : ℝ × ℝ × ℝ :=
  (Handlebody.loopPlace g j t, -2 + 207 / 50 * Real.sin (Real.pi * t), 0)

/-- The sum of abscissa and ordinate along the loop. -/
def pathLevel (t : ℝ) : ℝ :=
  Handlebody.loopPlace g j t + (-2 + 207 / 50 * Real.sin (Real.pi * t))

variable {g} {j}

theorem pathPoint_eq_cubeToSpace (t : ℝ) :
    pathPoint g j t = cubeToSpace g (Handlebody.loopStrand g j t) := by
  rw [Handlebody.loopStrand, cubeToSpace_xinv, pathPoint, Handlebody.loopHeight]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show _ = (_ : ℝ)
  ring

theorem contDiff_loopPlace : ContDiff ℝ ∞ (Handlebody.loopPlace g j) := by
  have := DGGPR.StateSpace.Handlebody.contDiff_loopProfile
  unfold Handlebody.loopPlace
  fun_prop

theorem contDiff_pathLevel : ContDiff ℝ ∞ (pathLevel g j) := by
  have := contDiff_loopPlace (g := g) (j := j)
  unfold pathLevel
  fun_prop

theorem contDiff_pathPoint : ContDiff ℝ ∞ (pathPoint g j) := by
  have := contDiff_loopPlace (g := g) (j := j)
  unfold pathPoint
  fun_prop

/-- Short of the right foot the profile falls. -/
theorem deriv_loopProfile_nonpos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (3 / 4)) :
    deriv Handlebody.loopProfile t ≤ 0 ∧
      (1 / 4 < t → deriv Handlebody.loopProfile t = -(Real.pi * Real.sin (Real.pi * t))) := by
  set S := smoothStep (1 / 8 : ℝ) (1 / 4)
  have hS := ((contDiff_smoothStep (1 / 8) (1 / 4)).differentiable (by simp) t).hasDerivAt
  have hc : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u))
      (-(Real.pi * Real.sin (Real.pi * t))) t :=
    (((hasDerivAt_id t).const_mul Real.pi).cos).congr_deriv (by simp; ring)
  have hP : HasDerivAt (fun u => Real.cos (Real.pi * u) + (1 - S u) * (1 - Real.cos (Real.pi * u)))
      (-(Real.pi * Real.sin (Real.pi * t)) + (-deriv S t * (1 - Real.cos (Real.pi * t)) +
        (1 - S t) * -(-(Real.pi * Real.sin (Real.pi * t))))) t :=
    hc.add ((hS.const_sub 1).mul (hc.const_sub 1))
  have hev : Handlebody.loopProfile =ᶠ[𝓝 t] fun u =>
      Real.cos (Real.pi * u) + (1 - S u) * (1 - Real.cos (Real.pi * u)) := by
    filter_upwards [Iio_mem_nhds ht.2] with u hu
    rw [Handlebody.loopProfile, smoothStep_of_le (a := 3 / 4) (by norm_num) (le_of_lt hu)]
    simp only [S]
    ring
  rw [hev.deriv_eq, hP.deriv]
  have hs : 0 ≤ Real.sin (Real.pi * t) :=
    (DGGPR.StateSpace.Handlebody.sin_pi_mul_mem ⟨ht.1, by linarith [ht.2]⟩).1
  refine ⟨?_, fun h => ?_⟩
  · have h1 : 0 ≤ deriv S t * (1 - Real.cos (Real.pi * t)) :=
      mul_nonneg (deriv_smoothStep_nonneg (by norm_num) t)
        (by linarith [Real.cos_le_one (Real.pi * t)])
    have h2 : 0 ≤ S t * (Real.pi * Real.sin (Real.pi * t)) :=
      mul_nonneg (smoothStep_nonneg _ _ _) (mul_nonneg Real.pi_pos.le hs)
    linarith
  · have e : S =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact smoothStep_of_ge (by norm_num) (le_of_lt hu)
    rw [e.deriv_eq, e.eq_of_nhds, deriv_const]
    ring

theorem deriv_loopPlace (t : ℝ) :
    deriv (Handlebody.loopPlace g j) t = -(29 / 20 * deriv Handlebody.loopProfile t) :=
  (((DGGPR.StateSpace.Handlebody.contDiff_loopProfile.differentiable (by simp) t
    ).hasDerivAt.const_mul
    (29 / 20 : ℝ)).const_sub (3 * (((j : ℕ) : ℝ) + 1))).deriv

/-- The abscissa grows, strictly beyond the left foot. -/
theorem deriv_loopPlace_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (3 / 4)) :
    0 ≤ deriv (Handlebody.loopPlace g j) t ∧
      (1 / 4 < t → 0 < deriv (Handlebody.loopPlace g j) t) := by
  have e := deriv_loopPlace (g := g) (j := j) t
  obtain ⟨h1, h2⟩ := deriv_loopProfile_nonpos ht
  refine ⟨by rw [e]; linarith, fun h => ?_⟩
  rw [e, h2 h]
  have : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [ht.2, Real.pi_pos])
  nlinarith [mul_pos Real.pi_pos this]

theorem hasDerivAt_pathLevel (t : ℝ) : HasDerivAt (pathLevel g j)
    (deriv (Handlebody.loopPlace g j) t + 207 / 50 * (Real.pi * Real.cos (Real.pi * t))) t :=
  (((contDiff_loopPlace.differentiable (by simp) t).hasDerivAt).add
    (((((hasDerivAt_id t).const_mul Real.pi).sin).const_mul (207 / 50 : ℝ)).const_add (-2 : ℝ))
      ).congr_deriv (by simp; ring)

/-- From the left foot to short beyond the top the level grows. -/
theorem deriv_pathLevel_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 5)) :
    0 < deriv (pathLevel g j) t := by
  rw [(hasDerivAt_pathLevel t).deriv]
  have hI : t ∈ Ico (0 : ℝ) (3 / 4) := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨h1, -⟩ := deriv_loopPlace_nonneg (g := g) (j := j) hI
  have hπ := Real.pi_pos
  rcases lt_or_ge t (1 / 2 : ℝ) with h | h
  · have : 0 < Real.cos (Real.pi * t) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith⟩
    nlinarith [mul_pos hπ this]
  · rw [deriv_loopPlace, (deriv_loopProfile_nonpos hI).2 (by linarith)]
    set x := Real.pi * (t - 1 / 2) with hx
    have e : Real.pi * t = x + Real.pi / 2 := by rw [hx]; ring
    rw [e, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hx0 : 0 ≤ x := mul_nonneg hπ.le (by linarith)
    have hx1 : x ≤ 63 / 200 := by nlinarith [Real.pi_lt_d2, ht.2]
    have hs : Real.sin x ≤ x := Real.sin_le hx0
    have hc : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have : 207 / 50 * Real.sin x < 29 / 20 * Real.cos x := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left this hπ]

theorem strictMonoOn_pathLevel : StrictMonoOn (pathLevel g j) (Icc (0 : ℝ) (3 / 5)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_pathLevel.continuous.continuousOn fun _ ht =>
    deriv_pathLevel_pos (interior_subset ht)

theorem monotoneOn_loopPlace : MonotoneOn (Handlebody.loopPlace g j) (Icc (0 : ℝ) (3 / 5)) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) contDiff_loopPlace.continuous.continuousOn
    (contDiff_loopPlace.differentiable (by simp)).differentiableOn fun t ht =>
      (deriv_loopPlace_nonneg ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩).1

theorem loopPlace_mid {t : ℝ} (h : 1 / 4 ≤ t) (h' : t ≤ 3 / 4) :
    Handlebody.loopPlace g j t = holeMiddle j - 29 / 20 * Real.cos (Real.pi * t) := by
  rw [Handlebody.loopPlace, DGGPR.StateSpace.Handlebody.loopProfile_mid h h', holeMiddle]

/-- The abscissae short of and beyond the middle of the hole. -/
theorem loopPlace_top_values :
    Handlebody.loopPlace g j (23 / 50) ≤ holeMiddle j - 29 / 250 ∧
      holeMiddle j + 29 / 250 ≤ Handlebody.loopPlace g j (27 / 50) := by
  rw [loopPlace_mid (by norm_num) (by norm_num), loopPlace_mid (by norm_num) (by norm_num)]
  have h : 2 / 25 ≤ Real.sin (Real.pi / 25) := le_trans (le_of_eq (by field_simp))
    (Real.mul_le_sin (by positivity) (by linarith [Real.pi_pos]))
  rw [show Real.pi * (23 / 50) = Real.pi / 2 - Real.pi / 25 by ring,
    show Real.pi * (27 / 50) = Real.pi / 25 + Real.pi / 2 by ring,
    Real.cos_pi_div_two_sub, Real.cos_add_pi_div_two]
  constructor <;> linarith

/-- Beside the middle of the hole the loop is before or after its top part. -/
theorem abs_loopPlace_sub_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 5))
    (h : t ∉ Ioo (23 / 50 : ℝ) (27 / 50)) :
    29 / 250 ≤ |Handlebody.loopPlace g j t - holeMiddle j| := by
  obtain ⟨h1, h2⟩ := loopPlace_top_values (g := g) (j := j)
  simp only [mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h
  · have := monotoneOn_loopPlace (g := g) (j := j) ht ⟨by norm_num, by norm_num⟩ h
    exact le_abs.2 (Or.inr (by linarith))
  · have := monotoneOn_loopPlace (g := g) (j := j) ⟨by norm_num, by norm_num⟩ ht h
    exact le_abs.2 (Or.inl (by linarith))

/-- A loop near its start is at its left foot. -/
theorem loopPlace_of_le {t : ℝ} (h : t ≤ 1 / 8) :
    Handlebody.loopPlace g j t = footAbscissa (2 * (j : ℕ)) := by
  rw [Handlebody.loopPlace, DGGPR.StateSpace.Handlebody.loopProfile_of_le h, footAbscissa_two_mul]
  ring

/-- Above the foot the ordinate is above `-13/10`, and the level further above the foot. -/
theorem pathLevel_sub_foot {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (3 / 5)) :
    -(13 / 10) < -2 + 207 / 50 * Real.sin (Real.pi * t) ∧
      -(13 / 10) < pathLevel g j t - footAbscissa (2 * (j : ℕ)) := by
  have hπ := Real.pi_pos
  have hs : 1 / 4 ≤ Real.sin (Real.pi * t) := by
    rcases le_total t (1 / 2 : ℝ) with h | h
    · refine le_trans ?_ (Real.mul_le_sin (mul_nonneg hπ.le (by linarith [ht.1])) (by nlinarith))
      rw [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp]
      linarith [ht.1]
    · rw [show Real.pi * t = Real.pi * (t - 1 / 2) + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
      have : (Real.pi * (t - 1 / 2)) ^ 2 ≤ (2 / 5) ^ 2 := sq_le_sq'
        (by nlinarith) (by nlinarith [Real.pi_lt_d2, ht.2])
      linarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * (t - 1 / 2))]
  refine ⟨by linarith, ?_⟩
  rw [pathLevel, footAbscissa_two_mul]
  linarith [(DGGPR.StateSpace.Handlebody.loopPlace_mem g j t).1]

variable (g j) in
/-- The levels of the part of the loop from the coupon to short beyond the top. -/
def footSpan : Set ℝ :=
  Icc (pathLevel g j (3 / 200)) (pathLevel g j (29 / 50))

/-- The levels of the used times, and of no others. -/
theorem pathLevel_mem_footSpan_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 5)) :
    pathLevel g j t ∈ footSpan g j ↔ t ∈ Icc (3 / 200 : ℝ) (29 / 50) := by
  have h := strictMonoOn_pathLevel (g := g) (j := j)
  rw [footSpan, mem_Icc, mem_Icc, h.le_iff_le ⟨by norm_num, by norm_num⟩ ht,
    h.le_iff_le ht ⟨by norm_num, by norm_num⟩]

theorem exists_time_of_mem_footSpan {u : ℝ} (hu : u ∈ footSpan g j) :
    ∃ t ∈ Icc (3 / 200 : ℝ) (29 / 50), pathLevel g j t = u :=
  intermediate_value_Icc (by norm_num) contDiff_pathLevel.continuous.continuousOn hu

/-- **The abscissa over the level, with a ratio and an angle.** Over the used part the abscissa
is that of the loop; at the foot the ratio is that of the turns and at the top it matches the
slope; the angle is the turn at the foot less the turn at the top and vanishes outside. -/
theorem exists_footAxis : ∃ X ρ α : ℝ → ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ ρ ∧ (∀ u, 0 < ρ u) ∧
    ContDiff ℝ ∞ α ∧ (∀ u ∉ footSpan g j, α u = 0) ∧
    ∀ t ∈ Icc (3 / 200 : ℝ) (29 / 50),
      X (pathLevel g j t) = Handlebody.loopPlace g j t ∧
      deriv X (pathLevel g j t) * deriv (pathLevel g j) t = deriv (Handlebody.loopPlace g j) t ∧
      (t ∈ Icc (23 / 50 : ℝ) (27 / 50) →
        ρ (pathLevel g j t) = turnRatio * deriv X (pathLevel g j t)) ∧
      (t ≤ 1 / 8 → ρ (pathLevel g j t) = turnRatio) ∧
      α (pathLevel g j t) = turnAngle (-(17 / 10)) (-(13 / 10))
          (pathLevel g j t - footAbscissa (2 * (j : ℕ))) -
        turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10)
          (Handlebody.loopPlace g j t) := by
  set U := pathLevel g j with hU
  have hA := strictMonoOn_pathLevel (g := g) (j := j)
  set I := Icc (0 : ℝ) (3 / 5)
  set T := invFunOn U I
  set x := Handlebody.loopPlace g j
  set m := footAbscissa (2 * (j : ℕ))
  have hT : ∀ t ∈ I, T (U t) = t := fun t ht => hA.injOn.leftInvOn_invFunOn ht
  have hTs : ∀ t ∈ Ioo (0 : ℝ) (3 / 5), ContDiffAt ℝ ∞ (fun u => x (T u)) (U t) := by
    intro t ht
    have hd : HasFDerivAt U ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv U t)
        (deriv_pathLevel_pos (Ioo_subset_Icc_self ht)).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t :=
      ((contDiff_pathLevel.differentiable (by simp) t).hasDerivAt).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext_ring (by simp [hU]))
    have hU' : ContDiffAt ℝ ∞ U t := contDiff_pathLevel.contDiffAt
    refine ((contDiff_loopPlace (g := g) (j := j)).contDiffAt.comp (U t)
      (hU'.to_localInverse hd (by simp))).congr_of_eventuallyEq ?_
    have hs := hU'.hasStrictFDerivAt' hd (by simp)
    have hin : ∀ᶠ u in 𝓝 (U t), hs.localInverse U _ t u ∈ I := by
      have hc := (hU'.to_localInverse hd (by simp)).continuousAt
      have h0 : hU'.localInverse hd (by simp) (U t) = t := hU'.localInverse_apply_image hd (by simp)
      rw [ContinuousAt, h0] at hc
      exact hc (Icc_mem_nhds ht.1 ht.2)
    filter_upwards [hin, hs.eventually_right_inverse] with u hu hr
    show x (T u) = x _
    conv_lhs => rw [← hr, hT _ hu]
    rfl
  -- the levels
  have lev : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 3 / 5 → U a < U b := fun a b h0 h h1 =>
    hA ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ h
  have mI : ∀ a : ℝ, 0 ≤ a → a ≤ 3 / 5 → a ∈ I := fun a h h' => ⟨h, h'⟩
  set a₁ := U (1 / 200)
  set a₂ := U (3 / 200)
  set b₂ := U (29 / 50)
  set b₁ := U (59 / 100)
  set c₀ := U (2 / 5)
  set c₁ := U (23 / 50)
  set d₁ := U (27 / 50)
  set d₀ := U (14 / 25)
  have ha : a₁ < a₂ := lev _ _ (by norm_num) (by norm_num) (by norm_num)
  have hb : b₂ < b₁ := lev _ _ (by norm_num) (by norm_num) (by norm_num)
  have hc : c₀ < c₁ := lev _ _ (by norm_num) (by norm_num) (by norm_num)
  have hd : d₁ < d₀ := lev _ _ (by norm_num) (by norm_num) (by norm_num)
  have hdb : d₁ < b₂ := lev _ _ (by norm_num) (by norm_num) (by norm_num)
  set σ : ℝ → ℝ := fun u => smoothStep a₁ a₂ u * (1 - smoothStep b₂ b₁ u) with hσ
  set X : ℝ → ℝ := fun u => σ u * x (T u)
  have hXs : ContDiff ℝ ∞ X := by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    by_cases h : u ∈ Ioo (U 0) (U (3 / 5))
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 3 / 5)
        contDiff_pathLevel.continuous.continuousOn h
      exact ((contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
        ).contDiffAt.mul (hTs t ht)
    · have ha' : U 0 < a₁ := lev _ _ le_rfl (by norm_num) (by norm_num)
      have hb' : b₁ < U (3 / 5) := lev _ _ (by norm_num) (by norm_num) le_rfl
      simp only [mem_Ioo, not_and_or, not_lt] at h
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      rcases h with h | h
      · filter_upwards [Iio_mem_nhds (h.trans_lt ha')] with v hv
        simp [X, hσ, smoothStep_of_le ha (le_of_lt hv)]
      · filter_upwards [Ioi_mem_nhds (hb'.trans_le h)] with v hv
        simp [X, hσ, smoothStep_of_ge hb (le_of_lt hv)]
  have hXe : ∀ t ∈ Icc (3 / 200 : ℝ) (29 / 50), X (U t) = x t := fun t ht => by
    obtain ⟨h1, h2⟩ := (pathLevel_mem_footSpan_iff (g := g) (j := j)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 ht
    simp only [X, hσ, smoothStep_of_ge ha (show a₂ ≤ U t from h1),
      smoothStep_of_le hb (show U t ≤ b₂ from h2), hT t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring
  have hXd : ∀ t ∈ Icc (3 / 200 : ℝ) (29 / 50),
      deriv X (U t) * deriv U t = deriv x t := by
    intro t ht
    have hc : Continuous fun s => deriv X (U s) * deriv U s :=
      ((hXs.continuous_deriv (by simp)).comp contDiff_pathLevel.continuous).mul
        (contDiff_pathLevel.continuous_deriv (by simp))
    have key : EqOn (fun s => deriv X (U s) * deriv U s) (deriv x)
        (Ioo (3 / 200 : ℝ) (29 / 50)) := by
      intro s hs
      refine (((hXs.differentiable (by simp) (U s)).hasDerivAt.comp s
        (contDiff_pathLevel.differentiable (by simp) s).hasDerivAt).congr_of_eventuallyEq
          ?_).deriv.symm
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact (hXe r (Ioo_subset_Icc_self hr)).symm
    have := key.closure hc (contDiff_loopPlace.continuous_deriv (by simp))
    exact this (by rw [closure_Ioo (by norm_num)]; exact ht)
  have hw : ∀ u, c₀ < u → u < d₀ → 0 < deriv X u := fun u h1 h2 => by
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (by norm_num : (2 / 5 : ℝ) ≤ 14 / 25)
      contDiff_pathLevel.continuous.continuousOn ⟨h1, h2⟩
    have hx := (deriv_loopPlace_nonneg (g := g) (j := j) (t := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 (by linarith [ht.1])
    have hn := deriv_pathLevel_pos (g := g) (j := j) (t := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← hXd t ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hx
    exact pos_of_mul_pos_left hx hn.le
  set τ : ℝ → ℝ := fun u => smoothStep c₀ c₁ u * (1 - smoothStep d₁ d₀ u) with hτ
  set κ : ℝ → ℝ := fun u => smoothStep a₂ (m - 17 / 10) u * (1 - smoothStep d₁ b₂ u) with hκ
  set r : ℝ → ℝ := fun u => turnAngle (-(17 / 10)) (-(13 / 10)) (u - m) -
    turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) (X u) with hr
  have hf : a₂ < m - 17 / 10 := by
    have hs : Real.sin (Real.pi * (3 / 200)) ≤ 48 / 1000 := by
      linarith [Real.sin_le (show 0 ≤ Real.pi * (3 / 200) by positivity), Real.pi_lt_d2]
    show x (3 / 200) + _ < _
    rw [show x (3 / 200) = m from loopPlace_of_le (by norm_num)]
    linarith
  refine ⟨X, fun u => turnRatio * ((1 - τ u) + τ u * deriv X u), fun u => κ u * r u, hXs,
    contDiff_const.mul ((contDiff_const.sub ((contDiff_smoothStep _ _).mul
      (contDiff_const.sub (contDiff_smoothStep _ _)))).add (((contDiff_smoothStep _ _).mul
      (contDiff_const.sub (contDiff_smoothStep _ _))).mul
        (contDiff_infty_iff_deriv.1 hXs).2)), fun u => mul_pos turnRatio_pos ?_,
    ((contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))).mul
      ((contDiff_const.mul ((contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const))).sub
        (contDiff_const.mul ((contDiff_smoothStep _ _).comp hXs))),
    fun u hu => ?_, fun t ht => ⟨hXe t ht, hXd t ht, fun h => ?_, fun h => ?_, ?_⟩⟩
  · by_cases h0 : τ u = 0
    · simp [h0]
    have h1 : c₀ < u := by
      by_contra h
      exact h0 (by simp [hτ, smoothStep_of_le hc (not_lt.1 h)])
    have h2 : u < d₀ := by
      by_contra h
      exact h0 (by simp [hτ, smoothStep_of_ge hd (not_lt.1 h)])
    have p0 : 0 ≤ τ u := mul_nonneg (smoothStep_nonneg _ _ _)
      (by linarith [smoothStep_le_one d₁ d₀ u])
    have p1 : τ u ≤ 1 := mul_le_one₀ (smoothStep_le_one _ _ _)
      (by linarith [smoothStep_le_one d₁ d₀ u]) (by linarith [smoothStep_nonneg d₁ d₀ u])
    nlinarith [mul_pos (lt_of_le_of_ne p0 (Ne.symm h0)) (hw u h1 h2)]
  · simp only [footSpan, mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · simp [hκ, smoothStep_of_le hf hu.le]
    · simp [hκ, smoothStep_of_ge hdb hu.le]
  · have hI : t ∈ I := ⟨by linarith [h.1], by linarith [h.2]⟩
    have h1 : c₁ ≤ U t := hA.monotoneOn (mI _ (by norm_num) (by norm_num)) hI h.1
    have h2 : U t ≤ d₁ := hA.monotoneOn hI (mI _ (by norm_num) (by norm_num)) h.2
    simp [hτ, smoothStep_of_ge hc h1, smoothStep_of_le hd h2]
  · have h1 : U t ≤ c₀ := hA.monotoneOn (mI _ (by linarith [ht.1]) (by linarith))
      (mI _ (by norm_num) (by norm_num)) (by linarith)
    simp [hτ, smoothStep_of_le hc h1]
  · have hI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show κ (U t) * r (U t) = _
    rw [show r (U t) = turnAngle (-(17 / 10)) (-(13 / 10)) (U t - m) -
      turnAngle (holeMiddle j - 1 / 10) (holeMiddle j + 1 / 10) (x t) by
        simp only [hr, hXe t ht]]
    obtain ⟨v1, v2⟩ := loopPlace_top_values (g := g) (j := j)
    rcases lt_or_ge (U t) (m - 17 / 10) with h | h
    · have ht8 : t < 1 / 8 := by
        by_contra h8
        linarith [(pathLevel_sub_foot (g := g) (j := j) ⟨not_lt.1 h8, hI.2⟩).2]
      have hx : x t ≤ holeMiddle j - 1 / 10 := by
        linarith [monotoneOn_loopPlace (g := g) (j := j) hI (mI _ (by norm_num) (by norm_num))
          (by linarith : t ≤ 23 / 50)]
      simp only [turnAngle, smoothStep_of_le
        (by linarith : holeMiddle j - 1 / 10 < holeMiddle j + 1 / 10) hx,
        smoothStep_of_le (by norm_num : (-(17 / 10) : ℝ) < -(13 / 10))
          (show U t - m ≤ -(17 / 10) by linarith)]
      ring
    rcases lt_or_ge (27 / 50 : ℝ) t with h' | h'
    · have hx : holeMiddle j + 1 / 10 ≤ x t := by
        linarith [monotoneOn_loopPlace (g := g) (j := j) (mI _ (by norm_num) (by norm_num)) hI
          h'.le]
      simp only [turnAngle, smoothStep_of_ge
        (by linarith : holeMiddle j - 1 / 10 < holeMiddle j + 1 / 10) hx,
        smoothStep_of_ge (by norm_num : (-(17 / 10) : ℝ) < -(13 / 10))
          (show -(13 / 10) ≤ U t - m from
            (pathLevel_sub_foot (g := g) (j := j) ⟨by linarith, hI.2⟩).2.le)]
      ring
    have h2 : U t ≤ d₁ := hA.monotoneOn hI (mI _ (by norm_num) (by norm_num)) h'
    simp only [hκ, smoothStep_of_ge hf h, smoothStep_of_le hdb h2]
    ring

end FieldTheoryResults.DGGPR

end
