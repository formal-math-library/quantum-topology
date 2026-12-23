/-
The points at which the ribbons of the pillow are horizontal.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowFigure
import Canon.Lemmas.Analysis.SmoothTransitionConcave

/-!
# The turns of the pillow

Only the loop has horizontal points in the drawing of the pillow: one above the upper coupon and
one below the lower one.  The height has a nondegenerate extremum at each: where the slope of the
loop vanishes the smooth step is past its middle and bends down.

## Main results

* `DefectTQFT.Pillow.strand_horizontal`: where a ribbon is horizontal.
* `DefectTQFT.Pillow.strand_horizontal_unique`: there is one such point on each side.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

open Flatten
open DualModel hiding height

/-! ### The bent height -/

theorem hasDerivAt_footWeight (m : ℝ) :
    HasDerivAt footWeight (deriv Real.smoothTransition (200 * m - 1) * 200) m :=
  (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp m
    (((hasDerivAt_id m).const_mul (200 : ℝ)).sub_const 1)).congr_deriv (by simp)

theorem deriv_footWeight_nonneg (m : ℝ) : 0 ≤ deriv footWeight m :=
  monotone_footWeight.deriv_nonneg

theorem deriv_footWeight_of_ge {m : ℝ} (h : 1 / 100 ≤ m) : deriv footWeight m = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u =>
    (footWeight_mem u).2.trans (footWeight_eq_one h).ge)

/-- The height of a bent leg with the share `c` of the linear height. -/
def bentHeight (c m : ℝ) : ℝ :=
  m + footWeight m * (c * (1 - 4 * m))

theorem deriv_bentHeight (c : ℝ) : deriv (bentHeight c) = fun m =>
    1 + c * (deriv footWeight m * (1 - 4 * m) - 4 * footWeight m) := by
  funext m
  refine (((hasDerivAt_id m).fun_add (((contDiff_footWeight.differentiable (by simp) m).hasDerivAt
    ).fun_mul ((((hasDerivAt_id m).const_mul (4 : ℝ)).const_sub 1).const_mul c))).congr_deriv
      ?_).deriv
  simp only [id_eq]
  ring

theorem continuous_deriv_bentHeight (c : ℝ) : Continuous (deriv (bentHeight c)) := by
  rw [deriv_bentHeight]
  have h := (contDiff_infty_iff_deriv.1 contDiff_footWeight).2.continuous
  have := contDiff_footWeight.continuous
  fun_prop

theorem deriv_bentHeight_side_pos {m : ℝ} (hm : m ≤ 1 / 4) :
    0 < deriv (bentHeight (1 / 6)) m := by
  rw [deriv_bentHeight]
  have := mul_nonneg (deriv_footWeight_nonneg m) (show 0 ≤ 1 - 4 * m by linarith)
  linarith [(footWeight_mem m).2]

/-- Where the slope of the loop is not positive the step is past its middle. -/
theorem middle_lt_of_deriv_le_zero {m : ℝ} (hm : m ≤ 1 / 4)
    (h : deriv (bentHeight (1 / 3)) m ≤ 0) : 3 / 400 < m := by
  rw [deriv_bentHeight] at h
  have := mul_nonneg (deriv_footWeight_nonneg m) (show 0 ≤ 1 - 4 * m by linarith)
  by_contra hle
  have hw := monotone_footWeight (not_lt.1 hle)
  have hmid : footWeight (3 / 400) = 1 / 2 := by
    simp only [footWeight]
    rw [Real.smoothTransition.eq_logistic (by norm_num) (by norm_num)]
    norm_num
  linarith

theorem deriv_bentHeight_loop_of_ge {m : ℝ} (hm : 1 / 100 ≤ m) :
    deriv (bentHeight (1 / 3)) m = -(1 / 3) := by
  rw [deriv_bentHeight]
  simp only [deriv_footWeight_of_ge hm, footWeight_eq_one hm]
  norm_num

/-- Past the middle the loop bends down. -/
theorem deriv_deriv_bentHeight_neg {m : ℝ} (h₀ : 3 / 400 < m) (h₁ : m < 1 / 100) :
    deriv (deriv (bentHeight (1 / 3))) m < 0 := by
  set x := 200 * m - 1 with hx
  have hx₀ : 1 / 2 < x := by linarith
  have hx₁ : x < 1 := by linarith
  have hdw : deriv footWeight = fun u => deriv Real.smoothTransition (200 * u - 1) * 200 :=
    funext fun u => (hasDerivAt_footWeight u).deriv
  have hd : HasDerivAt (fun u => deriv footWeight u)
      (deriv (deriv Real.smoothTransition) x * 200 * 200) m := by
    rw [hdw]
    have h2 : HasDerivAt (fun u => deriv Real.smoothTransition (200 * u - 1))
        (deriv (deriv Real.smoothTransition) x * (200 * 1)) m :=
      HasDerivAt.comp (h := fun u : ℝ => 200 * u - 1) (h₂ := deriv Real.smoothTransition) m
        ((contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n := ⊤))).2.differentiable
          (by simp) x).hasDerivAt (((hasDerivAt_id' m).const_mul (200 : ℝ)).sub_const 1)
    simpa using h2.mul_const 200
  rw [deriv_bentHeight, (((hd.fun_mul (((hasDerivAt_id' m).const_mul (4 : ℝ)).const_sub 1)).fun_sub
    ((hasDerivAt_footWeight m).const_mul 4)).const_mul (1 / 3 : ℝ) |>.const_add 1).deriv]
  have hs := Real.smoothTransition.deriv_pos_of_mem_Ioo (show 0 < x by linarith) hx₁
  have hw : deriv footWeight m = deriv Real.smoothTransition x * 200 :=
    (hasDerivAt_footWeight m).deriv
  have h2 := mul_nonpos_of_nonpos_of_nonneg (Real.smoothTransition.deriv_deriv_nonpos hx₀ hx₁)
    (show 0 ≤ 1 - 4 * m by linarith)
  simp only [hw, mul_one]
  linarith

theorem strictAntiOn_deriv_bentHeight :
    StrictAntiOn (deriv (bentHeight (1 / 3))) (Icc (3 / 400) (1 / 100)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_deriv_bentHeight _).continuousOn fun m hm => ?_
  rw [interior_Icc] at hm
  exact deriv_deriv_bentHeight_neg hm.1 hm.2

/-- A zero of the slope of the loop: nondegenerate, high and unique. -/
theorem bentHeight_turn {m : ℝ} (hm : m ≤ 1 / 4) (h : deriv (bentHeight (1 / 3)) m = 0) :
    m ∈ Ioo (3 / 400) (1 / 100) ∧ deriv (deriv (bentHeight (1 / 3))) m < 0 ∧
      3 / 10 < bentHeight (1 / 3) m := by
  have h₀ := middle_lt_of_deriv_le_zero hm h.le
  have h₁ : m < 1 / 100 := by
    by_contra hle
    rw [deriv_bentHeight_loop_of_ge (not_lt.1 hle)] at h
    norm_num at h
  refine ⟨⟨h₀, h₁⟩, deriv_deriv_bentHeight_neg h₀ h₁, ?_⟩
  have hc : ContDiff ℝ ∞ (bentHeight (1 / 3)) := contDiff_id.add
    (contDiff_footWeight.mul (contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul contDiff_id))))
  have ha : AntitoneOn (bentHeight (1 / 3)) (Icc m (1 / 100)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuous.continuousOn
      (hc.differentiable (by simp)).differentiableOn fun u hu => ?_
    rw [interior_Icc] at hu
    exact ((strictAntiOn_deriv_bentHeight ⟨h₀.le, h₁.le⟩ ⟨(h₀.trans hu.1).le, hu.2.le⟩
      hu.1).trans_eq h).le
  have := ha (left_mem_Icc.2 h₁.le) (right_mem_Icc.2 h₁.le) h₁.le
  rw [bentHeight, footWeight_eq_one (m := 1 / 100) le_rfl] at this
  norm_num at this ⊢
  linarith

/-! ### The legs -/

theorem deriv_flatLeg_height (j : Fin 4) (t : ℝ) :
    deriv (fun u => (flatLeg j u).2.2) t = (deriv (flatLeg j) t).2.2 :=
  ((hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t
    ((contDiff_flatLeg j).differentiable (by simp) t).hasDerivAt)) :).deriv

theorem deriv_height_of_affine {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : j = 3 ∨ t ≤ 9 / 10) :
    (deriv (flatLeg j) t).2.2 = outward (isUpper j) * (17 / 240) := by
  rw [(deriv_flatLeg_of_affine ht (h.imp_right fun h => by linarith)).1, deriv_leg]
  simp [flatLinear, legSpeed]
  ring

theorem height_eventuallyEq {i : Fin 3} {t : ℝ} (h : 4 / 5 < t) :
    (fun u => (flatLeg i.castSucc u).2.2) =ᶠ[𝓝 t]
      bentHeight (![1 / 6, 1 / 3, 1 / 6] i) ∘ fun u => 17 / 80 * (1 - u) :=
  (eventually_gt_nhds h).mono fun u hu => by
    simp [flatLeg_eq_bend hu.le i rfl, bendPoint, bentHeight]

theorem deriv_height_of_bend {i : Fin 3} {t : ℝ} (h : 4 / 5 < t) :
    (deriv (flatLeg i.castSucc) t).2.2 =
      -(17 / 80) * deriv (bentHeight (![1 / 6, 1 / 3, 1 / 6] i)) (17 / 80 * (1 - t)) := by
  have hb : DifferentiableAt ℝ (bentHeight (![1 / 6, 1 / 3, 1 / 6] i)) (17 / 80 * (1 - t)) :=
    differentiableAt_id.add ((contDiff_footWeight.differentiable (by simp) _).mul
      ((differentiableAt_const _).mul ((differentiableAt_const _).sub
        ((differentiableAt_const _).mul differentiableAt_id))))
  rw [← deriv_flatLeg_height, (height_eventuallyEq h).deriv_eq,
    (hb.hasDerivAt.comp t (((hasDerivAt_id' t).const_sub (1 : ℝ)).const_mul (17 / 80 : ℝ))).deriv]
  ring

/-- **A leg is horizontal only where the loop turns.** -/
theorem flatLeg_horizontal {j : Fin 4} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (deriv (flatLeg j) t).2.2 = 0) :
    j = 1 ∧ t ∈ Ioo (9 / 10 : ℝ) 1 ∧ 17 / 80 * (1 - t) ∈ Ioo (3 / 400 : ℝ) (1 / 100) ∧
      deriv (fun u => (deriv (flatLeg j) u).2.2) t ≠ 0 ∧ 3 / 10 < (flatLeg j t).2.2 := by
  rcases em (j = 3 ∨ t ≤ 9 / 10) with h' | h'
  · rw [deriv_height_of_affine ht h'] at h
    cases hu : isUpper j <;> rw [hu] at h <;> norm_num [outward] at h
  rw [not_or, not_le] at h'
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last 3 from h'.1)
  have hm : 17 / 80 * (1 - t) ≤ 1 / 4 := by linarith
  rw [deriv_height_of_bend (by linarith)] at h
  have h0 : deriv (bentHeight (![1 / 6, 1 / 3, 1 / 6] i)) (17 / 80 * (1 - t)) = 0 := by linarith
  obtain rfl : i = 1 := by
    have := deriv_bentHeight_side_pos hm
    fin_cases i
    · simp at h0; linarith
    · rfl
    · simp at h0; linarith
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  obtain ⟨hI, hneg, hhigh⟩ := bentHeight_turn hm h0
  refine ⟨rfl, ⟨h'.2, by linarith [hI.1]⟩, hI, ?_, ?_⟩
  · have hev : (fun u => (deriv (flatLeg (Fin.castSucc 1)) u).2.2) =ᶠ[𝓝 t]
        fun u => -(17 / 80) * deriv (bentHeight (1 / 3)) (17 / 80 * (1 - u)) :=
      (eventually_gt_nhds (show (4 / 5 : ℝ) < t by linarith)).mono fun u hu => by
        dsimp only
        rw [deriv_height_of_bend (i := 1) hu, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hd : HasDerivAt (deriv (bentHeight (1 / 3)))
        (deriv (deriv (bentHeight (1 / 3))) (17 / 80 * (1 - t))) (17 / 80 * (1 - t)) :=
      (differentiableAt_of_deriv_ne_zero hneg.ne).hasDerivAt
    have hc : HasDerivAt (fun u => deriv (bentHeight (1 / 3)) (17 / 80 * (1 - u)))
        (deriv (deriv (bentHeight (1 / 3))) (17 / 80 * (1 - t)) * (17 / 80 * -1)) t :=
      HasDerivAt.comp (h := fun u : ℝ => 17 / 80 * (1 - u)) (h₂ := deriv (bentHeight (1 / 3))) t hd
        (((hasDerivAt_id' t).const_sub (1 : ℝ)).const_mul (17 / 80 : ℝ))
    rw [hev.deriv_eq, (hc.const_mul (-(17 / 80) : ℝ)).deriv]
    intro e
    linarith
  · have e := (height_eventuallyEq (i := 1) (show (4 / 5 : ℝ) < t by linarith)).self_of_nhds
    simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at e
    rw [e]
    exact hhigh

theorem flatLeg_horizontal_unique {j j' : Fin 4} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : (deriv (flatLeg j) t).2.2 = 0)
    (h' : (deriv (flatLeg j') t').2.2 = 0) : j = j' ∧ t = t' := by
  obtain ⟨rfl, hI, hm, -, -⟩ := flatLeg_horizontal ht h
  obtain ⟨rfl, hI', hm', -, -⟩ := flatLeg_horizontal ht' h'
  refine ⟨rfl, ?_⟩
  rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl, deriv_height_of_bend (by linarith [hI.1])] at h
  rw [show (1 : Fin 4) = Fin.castSucc 1 from rfl, deriv_height_of_bend (by linarith [hI'.1])] at h'
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h h'
  have := strictAntiOn_deriv_bentHeight.injOn (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hm')
    (by linarith)
  linarith

/-! ### The ribbons -/

theorem strand_height (r : Fin 5) (s : ℝ) :
    (strand r s).2.2 = 1 / 2 + (arc r s).2.2 / (2 * cubeLevel) :=
  rfl

theorem deriv_strand_height (r : Fin 5) (s : ℝ) :
    (deriv (strand r) s).2.2 = (deriv (arc r) s).2.2 / (2 * cubeLevel) := by
  have h₁ : HasDerivAt (fun u => (strand r u).2.2) (deriv (strand r) s).2.2 s :=
    (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      ((contDiff_strand r).differentiable (by simp) s).hasDerivAt) :)
  have h₂ : HasDerivAt (fun u => (arc r u).2.2) (deriv (arc r) s).2.2 s :=
    (hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      ((contDiff_arc r).1.differentiable (by simp) s).hasDerivAt) :)
  exact h₁.unique ((h₂.div_const _).const_add _)

theorem arcRate_ne_zero (up : Bool) (j : Fin 4) : arcRate up j ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · cases up == isUpper j <;> norm_num [outward]
  · split_ifs <;> norm_num [topTime]

/-- A horizontal point of a ribbon is a horizontal point of a leg. -/
theorem exists_leg_of_horizontal (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (deriv (strand r) s).2.2 = 0) :
    ∃ up t, t ∈ Icc (0 : ℝ) 1 ∧ r = arcOfLeg up 1 ∧ s = arcTime up 1 t ∧
      arc r s = onSide up (flatLeg 1 t) ∧ (deriv (flatLeg 1) t).2.2 = 0 := by
  obtain ⟨up, j, t, ht, -, hr, hs', e₁, e₂, -⟩ := arc_cases r hs
  rw [deriv_strand_height, e₂, div_eq_zero_iff] at h
  have h0 : (deriv (flatLeg j) t).2.2 = 0 := by
    rcases h with h | h
    · cases up <;> simpa [onSide, arcRate_ne_zero] using h
    · norm_num [cubeLevel] at h
  obtain ⟨rfl, -⟩ := flatLeg_horizontal ht h0
  exact ⟨up, t, ht, hr, hs', e₁, h0⟩

/-- **A ribbon of the pillow is horizontal only on the loop**, away from the plane and the
coupons, and there the height is nondegenerate. -/
theorem strand_horizontal (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (deriv (strand r) s).2.2 = 0) :
    r = 1 ∧ s ∈ Ioo (0 : ℝ) 1 ∧ iteratedDeriv 2 (fun u => (strand r u).2.2) s ≠ 0 ∧
      |(strand r s).2.2 - 1 / 2| ∈ Ioo (3 / (20 * cubeLevel)) (1 / 2) := by
  obtain ⟨up, t, ht, rfl, rfl, e, h0⟩ := exists_leg_of_horizontal r hs h
  obtain ⟨-, hI, -, hne, hhigh⟩ := flatLeg_horizontal ht h0
  have hj : (1 : Fin 4) = 3 → t ≤ topTime := fun hj => absurd hj (by decide)
  refine ⟨by cases up <;> rfl, ?_, ?_, ?_⟩
  · cases up <;> simp [arcTime, isUpper] <;> constructor <;> linarith [hI.1, hI.2]
  · -- near the point the slope is that of the leg at an affine time
    set τ : ℝ → ℝ := fun u => if up then 2 * u else 2 - 2 * u with hτ
    have hτs : τ (arcTime up 1 t) = t := by cases up <;> simp [hτ, arcTime, isUpper] <;> ring
    have hτd : ∀ u, HasDerivAt τ (if up then 2 else -2) u := fun u => by
      cases up
      · simpa [hτ] using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub 2
      · simpa [hτ] using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hev : (fun u => (deriv (strand (arcOfLeg up 1)) u).2.2) =ᶠ[𝓝 (arcTime up 1 t)]
        fun u => arcRate up 1 * outward up / (2 * cubeLevel) *
          (deriv (flatLeg 1) (τ u)).2.2 := by
      have hc : ContinuousAt τ (arcTime up 1 t) := (hτd _).continuousAt
      filter_upwards [hc.eventually_mem (isOpen_Ioo.mem_nhds (hτs.symm ▸ hI))] with u hu
      have hu' : τ u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.le⟩
      obtain ⟨-, e₂, -⟩ := arc_arcTime up hu' (j := 1) fun hj => absurd hj (by decide)
      rw [show arcTime up 1 (τ u) = u by (cases up <;> simp [hτ, arcTime, isUpper]); ring] at e₂
      rw [deriv_strand_height, e₂]
      cases up <;> simp [onSide, outward] <;> ring
    have hd : HasDerivAt (fun v => (deriv (flatLeg 1) v).2.2)
        (deriv (fun v => (deriv (flatLeg 1) v).2.2) t) (τ (arcTime up 1 t)) := by
      rw [hτs]
      exact (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun u => (strand (arcOfLeg up 1) u).2.2) =
        fun u => (deriv (strand (arcOfLeg up 1)) u).2.2 from funext fun u =>
          (hasFDerivAt_snd.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u
            ((contDiff_strand _).differentiable (by simp) u).hasDerivAt) :).deriv,
      hev.deriv_eq, ((show HasDerivAt (fun u => (deriv (flatLeg 1) (τ u)).2.2) _ _ from
        hd.comp _ (hτd _)).const_mul _).deriv]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (arcRate_ne_zero up 1) (outward_ne_zero up))
      (by norm_num [cubeLevel])) (mul_ne_zero hne ?_)
    cases up <;> norm_num
  · rw [strand_height, e, add_sub_cancel_left, abs_div]
    have hlt := (flatLeg_height (j := 1) ht).2 fun hj => absurd hj (by decide)
    have habs : |(onSide up (flatLeg 1 t)).2.2| = (flatLeg 1 t).2.2 := by
      cases up <;> simp [onSide, abs_of_pos (show 0 < (flatLeg 1 t).2.2 by linarith)]
    rw [habs, abs_of_pos (show (0 : ℝ) < 2 * cubeLevel by norm_num [cubeLevel])]
    simp only [cubeLevel] at hlt ⊢
    constructor <;> norm_num <;> linarith

/-- **There is one horizontal point on either side of the plane.** -/
theorem strand_horizontal_unique {r r' : Fin 5} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : (deriv (strand r) s).2.2 = 0)
    (h' : (deriv (strand r') s').2.2 = 0)
    (hside : 1 / 2 < (strand r s).2.2 ↔ 1 / 2 < (strand r' s').2.2) : r' = r ∧ s' = s := by
  obtain ⟨up, t, ht, rfl, rfl, e, h0⟩ := exists_leg_of_horizontal r hs h
  obtain ⟨up', t', ht', rfl, rfl, e', h0'⟩ := exists_leg_of_horizontal r' hs' h'
  obtain ⟨-, rfl⟩ := flatLeg_horizontal_unique ht ht' h0 h0'
  have hpos : 0 < (flatLeg 1 t).2.2 / (2 * cubeLevel) :=
    div_pos (by linarith [(flatLeg_horizontal ht h0).2.2.2.2]) (by norm_num [cubeLevel])
  rw [strand_height, strand_height, e, e'] at hside
  obtain rfl : up = up' := by
    cases up <;> cases up' <;> simp [onSide, neg_div, hpos, not_lt.2 hpos.le] at hside ⊢
  exact ⟨rfl, rfl⟩

end DefectTQFT.Pillow

end
