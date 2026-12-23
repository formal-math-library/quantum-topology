/-
The two halves of the boundary of a cone and the gauge above the slots.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.ShellMaps

/-!
# The halves of the boundary of a cone

The cut runs across the bottom along the line of the strands and up the side.  The lift, the
shear, the squeezes and the flip carry its upper half onto the outside of the gauge, which the
shift of the angle keeps; so the conjugate of that shift keeps both halves.

## Main definitions

* `Canon.CraneYetter.upperHalf`, `lowerHalf`: the halves;
* `Canon.CraneYetter.cutMove`: the motion carrying the upper half onto the outside of the gauge;
* `Canon.CraneYetter.halfShift`: the shift that keeps the halves.

## Main results

* `Canon.CraneYetter.bijOn_halfShift`: it keeps them.
-/

open Set Function Filter Topology OnePoint

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

/-- The half above the cut. -/
def upperHalf : Set (ℂ × ℝ) :=
  {x | x ∈ coneBoundaryModel false ∧
    ((x.2 = -1 ∧ 40 / 3 * capMiddle (3 / 40 * x.1.re) ≤ x.1.im) ∨ (x.2 ≠ -1 ∧ 0 ≤ x.1.im))}

/-- The half below the cut. -/
def lowerHalf : Set (ℂ × ℝ) :=
  {x | x ∈ coneBoundaryModel false ∧
    ((x.2 = -1 ∧ x.1.im ≤ 40 / 3 * capMiddle (3 / 40 * x.1.re)) ∨ (x.2 ≠ -1 ∧ x.1.im ≤ 0))}

/-- The apex as a point of the boundary. -/
def tipShell : Shell := coneSphere ∞

theorem tipShell_val : (tipShell : ℂ × ℝ) = coneTip := rfl

theorem planeShell_snd {w : ℂ} (hw : 75 / 2 < ‖w‖) : (planeShell w : ℂ × ℝ).2 ≠ -1 := by
  have h : 1 < planeScale w := by rw [planeScale_of_ge hw.le]; linarith
  have h2 : 1 / (2 * planeScale w) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  rw [planeShell_val, planeCone]
  simp only
  intro e
  linarith

theorem eq_planeShell_or_tip (x : Shell) : x = tipShell ∨ ∃ w, x = planeShell w := by
  obtain ⟨p, rfl⟩ := coneSphere.surjective x
  induction p using OnePoint.rec with
  | infty => exact .inl rfl
  | coe w => exact .inr ⟨w, rfl⟩

theorem cutLine_side {w : ℂ} (hw : 75 / 2 < ‖w‖) :
    (cutLine w.re ≤ w.im ↔ 0 ≤ w.im) ∧ (w.im ≤ cutLine w.re ↔ w.im ≤ 0) := by
  rcases le_or_gt (75 / 2) |w.re| with hx | hx
  · rw [cutLine_eq_zero hx]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hc := cutLine_mem w.re
  have hr : |w.re / 1000| < 3 / 80 := by rw [abs_div]; norm_num; linarith
  have hlt := neg_capMiddle_lt hr
  have hsq := sq_capHalf hr.le
  have hw2 := sq_norm_eq w
  have hneg : w.im < 0 → w.im < cutLine w.re := fun h => by
    have h1 : (1000 * capHalf (w.re / 1000)) ^ 2 < w.im ^ 2 := by
      rw [mul_pow, hsq]
      nlinarith
    have h2 := abs_lt_of_sq_lt_sq (a := 1000 * capHalf (w.re / 1000)) (b := -w.im)
      (by rwa [neg_sq]) (by linarith)
    simp only [cutLine]
    linarith [(abs_lt.1 h2).2]
  constructor
  · exact ⟨fun h => not_lt.1 fun hn => not_lt.2 h (hneg hn), fun h => hc.2.trans h⟩
  · exact ⟨fun h => h.trans hc.2, fun h => (lt_or_eq_of_le h).elim (fun hn => (hneg hn).le)
      fun e => by
        by_contra! hlt'
        nlinarith [hw2, capHalf_nonneg (w.re / 1000), sq_abs w.re, abs_nonneg w.re]⟩

theorem planeShell_mem_halves_iff (w : ℂ) :
    ((planeShell w : ℂ × ℝ) ∈ upperHalf ↔ cutLine w.re ≤ w.im) ∧
      ((planeShell w : ℂ × ℝ) ∈ lowerHalf ↔ w.im ≤ cutLine w.re) := by
  simp only [upperHalf, lowerHalf, mem_ofPred_eq, (planeShell w).2, true_and]
  rcases le_or_gt ‖w‖ (75 / 2) with h | h
  · rw [planeShell_val, planeCone_of_le h]
    have e : 3 / 40 * (w / 75).re = w.re / 1000 := by simp; ring
    simp only [e, true_and, ne_eq, not_true, false_and, or_false, cutLine]
    have e2 : (w / 75).im = w.im / 75 := by simp
    rw [e2, le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
    constructor <;> constructor <;> intro h' <;> linarith
  · have hp : 0 < 1 / (75 * planeScale w ^ 2) := by
      have := planeScale_pos w
      positivity
    simp only [planeShell_snd h, false_and, ne_eq, not_false_iff, true_and, false_or]
    rw [planeShell_val, planeCone]
    simp only [Complex.smul_im, smul_eq_mul]
    rw [(cutLine_side h).1, (cutLine_side h).2]
    exact ⟨mul_nonneg_iff_of_pos_left hp, ⟨fun h' => nonpos_of_mul_nonpos_right h' hp,
      fun h' => mul_nonpos_of_nonneg_of_nonpos hp.le h'⟩⟩

theorem tipShell_mem_halves :
    (tipShell : ℂ × ℝ) ∈ upperHalf ∧ (tipShell : ℂ × ℝ) ∈ lowerHalf := by
  rw [tipShell_val]
  constructor <;> exact ⟨coneTip_mem, .inr ⟨by norm_num [coneTip], by simp [coneTip]⟩⟩

/-- The upper half in the boundary. -/
def upperShell : Set Shell := Subtype.val ⁻¹' upperHalf

/-- The lower half is the closure of what is not in the upper one. -/
theorem closure_compl_upperShell :
    closure upperShellᶜ = (Subtype.val ⁻¹' lowerHalf : Set Shell) := by
  have hL : (Subtype.val ⁻¹' lowerHalf : Set Shell) =
      coneSphere.symm ⁻¹' ((↑) '' {w : ℂ | cutLine w.re < w.im})ᶜ := by
    ext x
    rcases eq_planeShell_or_tip x with rfl | ⟨w, rfl⟩
    · refine iff_of_true tipShell_mem_halves.2 ?_
      simp only [mem_preimage, tipShell, coneSphere.symm_apply_apply, mem_compl_iff]
      rintro ⟨w, -, e⟩
      exact OnePoint.coe_ne_infty w e
    · refine (planeShell_mem_halves_iff w).2.trans ?_
      simp only [mem_preimage, planeShell, coneSphere.symm_apply_apply, mem_compl_iff,
        OnePoint.coe_injective.mem_set_image, mem_ofPred_eq, not_lt]
  refine Subset.antisymm (closure_minimal (fun x hx => ?_) ?_) fun x hx => ?_
  · rcases eq_planeShell_or_tip x with rfl | ⟨w, rfl⟩
    · exact absurd tipShell_mem_halves.1 hx
    · exact (planeShell_mem_halves_iff w).2.2
        (not_le.1 fun h => hx ((planeShell_mem_halves_iff w).1.2 h)).le
  · rw [hL]
    refine IsClosed.preimage coneSphere.symm.continuous (IsOpen.isClosed_compl ?_)
    exact OnePoint.isOpen_image_coe.2
      (isOpen_lt (by unfold cutLine; fun_prop) Complex.continuous_im)
  have hc : Continuous planeShell := coneSphere.continuous.comp OnePoint.continuous_coe
  rcases eq_planeShell_or_tip x with rfl | ⟨w, rfl⟩
  · have h : Tendsto (fun y : ℝ => planeShell (-(y : ℂ) * Complex.I)) atTop (𝓝 tipShell) := by
      refine tendsto_subtype_rng.2 (tendsto_planeCone.comp ?_)
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      simpa using tendsto_abs_atTop_atTop
    refine mem_closure_of_tendsto h ((eventually_gt_atTop 24).mono fun y hy hu => ?_)
    have := (planeShell_mem_halves_iff _).1.1 hu
    simp at this
    linarith [(cutLine_mem 0).1]
  · have h : Tendsto (fun y : ℝ => planeShell (w - (y : ℂ) * Complex.I)) (𝓝[>] 0)
        (𝓝 (planeShell w)) :=
      ((hc.comp (by fun_prop : Continuous fun y : ℝ => w - (y : ℂ) * Complex.I)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h (eventually_mem_nhdsWithin.mono fun y hy hu => ?_)
    have h1 := (planeShell_mem_halves_iff _).1.1 hu
    have h2 := (planeShell_mem_halves_iff w).2.1 hx
    simp at h1
    linarith [show (0 : ℝ) < y from hy]

/-- The outside of the gauge in the boundary. -/
def outerShell : Set Shell := {x | x = tipShell ∨ ∃ w, x = planeShell w ∧ IsOuter w}

theorem planeShell_ne_tip (w : ℂ) : planeShell w ≠ tipShell := fun e =>
  OnePoint.coe_ne_infty w (coneSphere.injective e)

theorem planeShell_mem_outer_iff (w : ℂ) : planeShell w ∈ outerShell ↔ IsOuter w := by
  refine ⟨?_, fun h => .inr ⟨w, rfl, h⟩⟩
  rintro (h | ⟨v, hv, h⟩)
  · exact absurd h (planeShell_ne_tip w)
  · rwa [OnePoint.coe_injective (coneSphere.injective hv)]

/-- The shear with the squeezes. -/
def cornerMove (s : ℝ) : ℂ ≃ₜ ℂ := squashMove s * shearMove s

/-- The motion above the lift. -/
def cutMove (s : ℝ) : Shell ≃ₜ Shell := flipMove s * planeLift (cornerMove s)

theorem norm_le_cornerMove (s : ℝ) (w : ℂ) : ‖w‖ ≤ ‖cornerMove s w‖ + 20 := by
  have h1 := norm_squashMove_sub_le s (shearMove s w)
  have h2 := norm_shearMove_sub_le s w
  rw [cornerMove, Homeomorph.mul_apply]
  linarith [norm_le_norm_add_norm_sub' w (shearMove s w), norm_sub_rev w (shearMove s w),
    norm_le_norm_add_norm_sub' (shearMove s w) (squashMove s (shearMove s w)),
    norm_sub_rev (shearMove s w) (squashMove s (shearMove s w))]

theorem continuous_cutMove : Continuous fun q : ℝ × Shell => cutMove q.1 q.2 :=
  continuous_family_mul (F := flipMove) (G := fun s => planeLift (cornerMove s))
    continuous_flipMove (continuous_planeLift
      (continuous_family_mul (F := squashMove) (G := shearMove) continuous_squashMove
        continuous_shearMove) norm_le_cornerMove)

/-- The full shift as a homeomorphism. -/
def fullShiftMove : ℂ ≃ₜ ℂ :=
  (exists_homeomorph_angleShift (χ := fun _ => 1) periodic_rotAmount
    (fun _ => strictMono_rotAmount ⟨zero_le_one, le_rfl⟩) continuous_rotAmount
    continuous_const).choose

theorem fullShiftMove_apply (w : ℂ) : fullShiftMove w = fullShift w :=
  (exists_homeomorph_angleShift (χ := fun _ => (1 : ℝ)) periodic_rotAmount
    (fun _ => strictMono_rotAmount ⟨zero_le_one, le_rfl⟩) continuous_rotAmount
    continuous_const).choose_spec w

/-- The shift keeping the halves. -/
def halfShift : Shell ≃ₜ Shell :=
  (planeLift (liftMove 1))⁻¹ * (cutMove 1)⁻¹ * planeLift fullShiftMove * cutMove 1 *
    planeLift (liftMove 1)

theorem not_inner {u : ℂ} (h : ‖u‖ < 75 / 2) : ¬topArc u.re ≤ u.im ∧ ¬IsOuter u := by
  have hsq : ‖u‖ ^ 2 < 1407 := by nlinarith [norm_nonneg u]
  have ho : ¬IsOuter u := by
    rintro (h' | ⟨m, hm⟩)
    · linarith
    · have hq := sq_norm_slotTop m
      have : topDot m u ^ 2 ≤ ‖u‖ ^ 2 * 3649 := by
        rw [sq_norm_eq, ← hq, topDot]
        nlinarith [sq_nonneg (u.re * (slotTop m).im - u.im * (slotTop m).re)]
      nlinarith
  refine ⟨fun ht => ?_, ho⟩
  rcases le_or_gt u.im 0 with hy | hy
  · rw [topArc_le_iff_of_nonpos hy] at ht
    rw [sq_norm_eq] at hsq
    nlinarith [ht.2]
  · exact ho ((topArc_le_iff hy).1 ht)

/-- Above the lift the upper half goes to the outside of the gauge. -/
theorem flipMove_mem_outer_iff (u : ℂ) :
    flipMove 1 (planeShell u) ∈ outerShell ↔ topArc u.re ≤ u.im := by
  rcases lt_or_ge ‖u‖ (75 / 2) with h | h
  · have e : flipMove 1 (planeShell u) = planeShell u := Subtype.ext (if_pos (by
      rw [planeShell_val, planeCone_of_le h.le]))
    rw [e, planeShell_mem_outer_iff]
    exact iff_of_false (not_inner h).2 (not_inner h).1
  set z := coneView u
  have hz : (flipMove 1 (planeShell u) : ℂ × ℝ) =
      (flipPlane 1 z, -1 / 2 - ‖flipPlane 1 z‖) := by
    show sideMove (flipPlane 1) _ = _
    rw [sideMove]
    split_ifs with hb
    · have hn : ‖u‖ ≤ 75 / 2 := not_lt.1 fun hlt => planeShell_snd hlt hb
      have : 1 / 2 ≤ ‖z‖ := by rw [norm_coneView h, le_antisymm hn h]; norm_num
      rw [flipPlane_eq_self 1 (.inl this), planeShell_val]
      refine Prod.ext rfl ?_
      rw [planeCone_of_le hn, norm_coneView h, le_antisymm hn h]
      norm_num
    · rfl
  rcases eq_planeShell_or_tip (flipMove 1 (planeShell u)) with e | ⟨v, e⟩
  · rw [e]
    refine iff_of_true (.inl rfl) ?_
    have h0 : flipPlane 1 z = 0 := by
      have := congrArg Prod.fst (hz.symm.trans (congrArg Subtype.val e))
      simpa [tipShell_val, coneTip] using this
    rw [flipPlane_apply, unitClamp_of_one_le le_rfl, one_mul] at h0
    have hre : z.re = 0 := by simpa using congrArg Complex.re h0
    have him : z.im - flipAmount z.re z.im = 0 := by simpa using congrArg Complex.im h0
    have hG : (0 : ℝ) ≤ flipAmount z.re z.im := le_max_left _ _
    have hzne : z ≠ 0 := fun e' => by
      have := norm_coneView h
      rw [show coneView u = 0 from e', norm_zero] at this
      exact (div_pos (by norm_num) (by linarith : (0 : ℝ) < 4 * ‖u‖)).ne this
    have hy : 0 < z.im :=
      lt_of_le_of_ne (by linarith) fun e' => hzne (Complex.ext hre e'.symm)
    have hzu : z = (75 / (4 * ‖u‖ ^ 2) : ℝ) • u := coneView_eq h
    have hu : 0 < u.im := by
      rw [hzu, Complex.smul_im, smul_eq_mul] at hy
      exact pos_of_mul_pos_right hy (by positivity)
    refine (topArc_le_iff hu).2 (.inl ?_)
    have hn : ‖z‖ ≤ viewRadius := by
      refine le_of_sq_le_sq ?_ (by linarith [viewRadius_mem.1])
      have hA : flipDepth z.re = viewRadius := by
        rw [flipDepth, hre]
        simp [Real.sqrt_sq (show 0 ≤ viewRadius by linarith [viewRadius_mem.1])]
      rw [sq_norm_eq, hre]
      nlinarith [flipAmount_le z.re z.im]
    rw [norm_coneView h, viewRadius, div_le_div_iff₀ (by linarith) (by positivity)] at hn
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3685 by norm_num), Real.sqrt_nonneg 3685]
  · rw [e, planeShell_mem_outer_iff]
    have e' := hz.symm.trans (congrArg Subtype.val e)
    rw [planeShell_val] at e'
    have hv : 75 / 2 ≤ ‖v‖ := by
      by_contra! hlt
      rw [planeCone_of_le hlt.le] at e'
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      simp only at e1 e2
      rw [e1, norm_div] at e2
      norm_num at e2
      linarith
    exact isOuter_flip_iff h hv (by rw [coneView, ← e'])

theorem cutMove_mem_outer_iff (x : Shell) :
    cutMove 1 (planeLift (liftMove 1) x) ∈ outerShell ↔ x ∈ upperShell := by
  rcases eq_planeShell_or_tip x with rfl | ⟨w, rfl⟩
  · refine iff_of_true ?_ tipShell_mem_halves.1
    rw [cutMove, Homeomorph.mul_apply, show planeLift (liftMove 1) tipShell = tipShell from
      planeLift_infty _, show planeLift (cornerMove 1) tipShell = tipShell from planeLift_infty _]
    set y := flipMove 1 tipShell
    have hy : (y : ℂ × ℝ).1 = flipPlane 1 0 := by
      show (sideMove (flipPlane 1) coneTip).1 = _
      rw [sideMove, if_neg (by norm_num [coneTip])]
      rfl
    rcases eq_planeShell_or_tip y with e | ⟨v, e⟩
    · exact .inl e
    refine .inr ⟨v, e, .inl ?_⟩
    rw [e, planeShell_val] at hy
    have hA : ‖flipPlane 1 0‖ ≤ viewRadius := by
      have h0 : flipPlane 1 0 = ⟨0, -flipAmount 0 0⟩ := by
        rw [flipPlane_apply, unitClamp_of_one_le le_rfl]; simp
      refine le_of_sq_le_sq ?_ (by linarith [viewRadius_mem.1])
      rw [sq_norm_eq, h0]
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ flipAmount 0 0 from le_max_left 0 _)
        (flipAmount_le 0 0) 2
      have hd : flipDepth 0 ^ 2 = viewRadius ^ 2 := by
        rw [flipDepth, Real.sq_sqrt (by nlinarith [viewRadius_mem.1])]; ring
      simp only [neg_sq]
      linarith
    have hv : 75 / 2 ≤ ‖v‖ := by
      by_contra! hlt
      have h2 : (y : ℂ × ℝ).2 = -1 / 2 - ‖flipPlane 1 0‖ := by
        show (sideMove (flipPlane 1) coneTip).2 = _
        rw [sideMove, if_neg (by norm_num [coneTip])]
        rfl
      rw [e, planeShell_val, planeCone_of_le hlt.le] at h2
      linarith [viewRadius_mem.2]
    rw [← hy, show (planeCone v).1 = coneView v from rfl, norm_coneView hv, viewRadius,
      div_le_div_iff₀ (by linarith) (by positivity)] at hA
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3685 by norm_num), Real.sqrt_nonneg 3685]
  · rw [cutMove, Homeomorph.mul_apply, planeLift_planeShell, planeLift_planeShell,
      flipMove_mem_outer_iff, cornerMove, Homeomorph.mul_apply, topArc_le_squashMove_iff,
      le_shearMove_iff]
    exact (planeShell_mem_halves_iff w).1.symm

theorem halfShift_mem_upper_iff (x : Shell) : halfShift x ∈ upperShell ↔ x ∈ upperShell := by
  rw [← cutMove_mem_outer_iff, ← cutMove_mem_outer_iff x]
  have e : cutMove 1 (planeLift (liftMove 1) (halfShift x)) =
      planeLift fullShiftMove (cutMove 1 (planeLift (liftMove 1) x)) := by
    simp [halfShift, Homeomorph.mul_apply, Homeomorph.inv_def]
  rw [e]
  rcases eq_planeShell_or_tip (cutMove 1 (planeLift (liftMove 1) x)) with h | ⟨w, h⟩
  · rw [h, show planeLift fullShiftMove tipShell = tipShell from planeLift_infty _]
  · rw [h, planeLift_planeShell, planeShell_mem_outer_iff, planeShell_mem_outer_iff,
      fullShiftMove_apply, isOuter_fullShift_iff]

/-- **The shift keeps both halves.** -/
theorem bijOn_halfShift :
    BijOn (shellExtend halfShift) upperHalf upperHalf ∧
      BijOn (shellExtend halfShift) lowerHalf lowerHalf := by
  have hlow : ∀ x : Shell, (halfShift x : ℂ × ℝ) ∈ lowerHalf ↔ (x : ℂ × ℝ) ∈ lowerHalf := by
    intro x
    have hU : halfShift ⁻¹' upperShellᶜ = upperShellᶜ :=
      ext fun y => not_congr (halfShift_mem_upper_iff y)
    have h := halfShift.preimage_closure upperShellᶜ
    rw [hU, closure_compl_upperShell] at h
    exact Set.ext_iff.1 h x
  constructor
  all_goals
    refine ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · rw [shellExtend_of_mem _ hx.1]
      first
      | exact (halfShift_mem_upper_iff ⟨x, hx.1⟩).2 hx
      | exact (hlow ⟨x, hx.1⟩).2 hx
    · exact (leftInvOn_shellExtend halfShift hx.1).symm.trans
        ((congrArg _ e).trans (leftInvOn_shellExtend halfShift hy.1))
    · refine ⟨(halfShift.symm ⟨y, hy.1⟩ : ℂ × ℝ), ?_, by
        rw [shellExtend_of_mem _ (halfShift.symm ⟨y, hy.1⟩).2]; simp⟩
      first
      | exact (halfShift_mem_upper_iff _).1 (by rw [halfShift.apply_symm_apply]; exact hy)
      | exact (hlow _).1 (by rw [halfShift.apply_symm_apply]; exact hy)

end Canon.CraneYetter

end
