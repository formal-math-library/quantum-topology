/-
The motion of the three turns at a vertex of a graph link into the coordinate planes.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeShape
import Canon.Bridge.Proofs.Clasper.Polar.Motion

/-!
# The motion of the three turns at a vertex

In three stages the heights of the turns become the auxiliary ones, the first shape becomes the
last one, and the heights become those of the coordinate planes.  Throughout, the three curves
are embedded and disjoint, and from `cos φ = 21/25` on they stay the legs at height `0`.

## Main definitions and results

* `Clasper.GraphLink.nodeCurve`: the motion, for either form of the tangle.
* `Clasper.GraphLink.injOn_nodeCurve`: the curves stay disjoint.
* `Clasper.GraphLink.nodeCurve_band`, `Clasper.GraphLink.nodeCurve_mem`: where they stay.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Clasper.GraphLink

open Polar (coreRadius coreHeight auxHeight auxCos polarPoint)
open ModelBridge (breadth)

/-- The weight of the stage with the given number at the time `v`. -/
def stage (j : ℕ) (v : ℝ) : ℝ := smoothTransition (3 * v - j)

/-- The radius of the moving curve. -/
def nodeRadius (v φ : ℝ) : ℝ := (1 - stage 1 v) * turnRadius φ + stage 1 v * ovalRadius φ

/-- The height of the moving curve. -/
def nodeHeight (v φ : ℝ) : ℝ :=
  (1 - legWeight φ) *
    ((1 - stage 2 v) * ((1 - stage 0 v) * coreHeight φ + stage 0 v * auxHeight φ) +
    stage 2 v * planeHeight φ (ovalRadius φ))

/-- The sign of the heights of a form of the tangle. -/
def mirrorSign (b : Bool) : ℝ := if b then -1 else 1

/-- The moving curve at slot `k`, for the form `b` of the tangle. -/
def nodeCurve (b : Bool) (v : ℝ) (k : Fin 3) (φ : ℝ) : ℝ × ℂ :=
  slotRot k (polarPoint φ (nodeRadius v φ) (mirrorSign b * nodeHeight v φ))

/-- The weight of a stage lies in the unit interval. -/
theorem stage_mem (j : ℕ) (v : ℝ) : stage j v ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- A stage has weight `0` up to the time `j / 3`. -/
theorem stage_of_le {j : ℕ} {v : ℝ} (h : 3 * v ≤ j) : stage j v = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- A stage has weight `1` from the time `(j + 1) / 3` on. -/
theorem stage_of_ge {j : ℕ} {v : ℝ} (h : j + 1 ≤ 3 * v) : stage j v = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- A stage has not begun before the one before it is over. -/
theorem stage_succ_eq_zero_or (j : ℕ) (v : ℝ) : stage (j + 1) v = 0 ∨ stage j v = 1 := by
  rcases le_or_gt (3 * v) (j + 1) with h | h
  · exact .inl (stage_of_le (by exact_mod_cast h))
  · exact .inr (stage_of_ge h.le)

/-- The weight of a stage is smooth in the time. -/
theorem contDiff_stage (j : ℕ) : ContDiff ℝ ∞ (stage j) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The sign of a form of the tangle is not zero. -/
theorem mirrorSign_ne_zero (b : Bool) : mirrorSign b ≠ 0 := by
  cases b <;> simp [mirrorSign]

/-- The sign of a form of the tangle has absolute value `1`. -/
theorem abs_mirrorSign (b : Bool) : |mirrorSign b| = 1 := by
  cases b <;> simp [mirrorSign]

/-- The direction of a slot is a unit vector. -/
theorem norm_slotDir (k : Fin 3) : ‖slotDir k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The radius of the moving curve has period `2π`. -/
theorem periodic_nodeRadius (v : ℝ) : Periodic (nodeRadius v) (2 * π) := fun φ => by
  simp only [nodeRadius, periodic_turnRadius φ, periodic_ovalRadius φ]

/-- The height of the moving curve has period `2π`. -/
theorem periodic_nodeHeight (v : ℝ) : Periodic (nodeHeight v) (2 * π) := fun φ => by
  simp only [nodeHeight, legWeight, planeHeight, periodic_ovalRadius φ,
    Polar.periodic_coreHeight φ, Polar.periodic_auxHeight φ, cos_add_two_pi, sin_add_two_pi]

/-- The radius of the moving curve is at least `1` away from the angle zero. -/
theorem one_le_nodeRadius (v : ℝ) {φ : ℝ} (h : cos φ < 1) : 1 ≤ nodeRadius v φ := by
  obtain ⟨h0, h1⟩ := stage_mem 1 v
  have := one_le_turnRadius h
  have := one_le_ovalRadius h
  rw [nodeRadius]
  nlinarith

/-- Where `cos φ ≤ 1/5` the radius of the moving curve is at most `2`. -/
theorem nodeRadius_le_two (v : ℝ) {φ : ℝ} (h : cos φ ≤ 1 / 5) : nodeRadius v φ ≤ 2 := by
  obtain ⟨h0, h1⟩ := stage_mem 1 v
  obtain ⟨a, c⟩ := radius_le_two h
  rw [nodeRadius]
  nlinarith

/-- Where `cos φ ≥ 4/5` the radius of the moving curve is at least `5/2`. -/
theorem five_halves_le_nodeRadius (v : ℝ) {φ : ℝ} (h : 4 / 5 ≤ cos φ) (h' : cos φ < 1) :
    5 / 2 ≤ nodeRadius v φ := by
  obtain ⟨h0, h1⟩ := stage_mem 1 v
  obtain ⟨a, c⟩ := five_halves_le_radius h h'
  rw [nodeRadius]
  nlinarith

/-- The difference of the heights of the plane at two angles with the same radius. -/
theorem planeHeight_sub (φ ρ : ℝ) :
    planeHeight φ ρ - planeHeight (φ - 2 * π / 3) ρ =
      ρ / breadth * (3 / 2) * (√3 * cos φ + sin φ) / 100 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [planeHeight, planeHeight, Polar.cos_sub_third, Polar.sin_sub_third]
  linear_combination (-(ρ / breadth * sin φ) / 400) * h3

/-- **The heights differ where the radii agree.** -/
theorem nodeHeight_ne {v φ : ℝ} (h : cos φ < 1) (h' : cos (φ - 2 * π / 3) < 1)
    (he : nodeRadius v φ = nodeRadius v (φ - 2 * π / 3)) :
    nodeHeight v φ ≠ nodeHeight v (φ - 2 * π / 3) := by
  set ψ := φ - 2 * π / 3 with hψ
  obtain ⟨-, hsum, -⟩ := Polar.cos_add_cos_le_one φ
  -- both points are away from the legs
  have hφ : cos φ < 4 / 5 := by
    by_contra hn
    rw [not_lt] at hn
    linarith [five_halves_le_nodeRadius v hn h, nodeRadius_le_two v (φ := ψ) (by linarith)]
  have hψ' : cos ψ < 4 / 5 := by
    by_contra hn
    rw [not_lt] at hn
    linarith [five_halves_le_nodeRadius v hn h', nodeRadius_le_two v (φ := φ) (by linarith)]
  have l1 := legWeight_eq_zero (φ := φ) (by linarith)
  have l2 := legWeight_eq_zero (φ := ψ) (by linarith)
  intro hH
  simp only [nodeHeight, l1, l2, sub_zero, one_mul] at hH
  simp only [nodeRadius] at he
  obtain ⟨p0, p1⟩ := stage_mem 0 v
  obtain ⟨q0, q1⟩ := stage_mem 1 v
  obtain ⟨r0, r1⟩ := stage_mem 2 v
  rcases stage_succ_eq_zero_or 0 v with hq | hp
  · -- the first stage
    have hr : stage 2 v = 0 := (stage_succ_eq_zero_or 1 v).resolve_right (by simp [hq])
    rw [hq] at he
    simp only [sub_zero, one_mul, zero_mul, add_zero, turnRadius, l1, l2] at he
    obtain ⟨e1, e2⟩ := Polar.core_sign he
    rw [← hψ] at e1 e2
    rw [hr] at hH
    rcases eq_or_lt_of_le p0 with e | e
    · rw [← e] at hH; linarith
    · nlinarith [mul_pos e e2, mul_nonneg (sub_nonneg.2 p1) e1.le]
  -- the auxiliary heights, or those between them and the planes
  simp only [hp, sub_self, zero_mul, zero_add, one_mul] at hH
  have hd := Polar.auxHeight_sub φ
  rw [← hψ] at hd
  have hc : 0 < auxCos φ + 3 / 2 := by
    nlinarith [Polar.auxCos_sq_add φ, sq_nonneg (Polar.auxSin φ)]
  rcases eq_or_lt_of_le r0 with e | e
  · -- the heights are auxiliary: where they agree the second point is farther out
    rw [← e] at hH
    have haux : auxHeight φ = auxHeight ψ := by linarith
    have hk : auxCos φ = 1 / 3 := by
      rw [haux, sub_self] at hd
      have : (auxCos φ - 1 / 3) * (auxCos φ + 3 / 2) = 0 := by
        linear_combination (35 / 6 : ℝ) * hd
      rcases mul_eq_zero.1 this with h' | h' <;> linarith
    have ht : turnRadius φ < turnRadius ψ := by
      simp only [turnRadius, l1, l2, sub_zero, one_mul, zero_mul, add_zero]
      exact Polar.coreRadius_lt_of_aux_eq haux
    have ho : ovalRadius φ < ovalRadius ψ := by
      rcases le_total 0 (√3 * cos φ + sin φ) with ha | ha
      · exact (radius_lt_of_top ha hk.ge h').2
      · exact ovalRadius_lt_of_bottom ha hk.le
    rcases eq_or_lt_of_le q0 with e' | e'
    · rw [← e'] at he; linarith
    · nlinarith [mul_pos e' (sub_pos.2 ho), mul_nonneg (sub_nonneg.2 q1) (sub_pos.2 ht).le]
  · -- the last stage: the two differences have the same sign
    have hq : stage 1 v = 1 := (stage_succ_eq_zero_or 1 v).resolve_left e.ne'
    rw [hq] at he
    have ho : ovalRadius φ = ovalRadius ψ := by linarith
    have hl := planeHeight_sub φ (ovalRadius φ)
    rw [← hψ] at hl
    nth_rw 2 [ho] at hl
    set a := √3 * cos φ + sin φ
    have hK : 0 < ovalRadius φ / breadth :=
      div_pos (by linarith [one_le_ovalRadius h]) breadth_pos
    have hA : auxHeight φ - auxHeight ψ = 6 / 35 * (1 / 3 - auxCos φ) * (auxCos φ + 3 / 2) := by
      rw [hd]; ring
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have hk : 1 / 3 < auxCos φ := by
        by_contra hk
        exact (ovalRadius_lt_of_bottom ha.le (not_lt.1 hk)).ne ho
      have n1 : planeHeight φ (ovalRadius φ) - planeHeight ψ (ovalRadius ψ) < 0 := by
        rw [hl]; linarith [mul_neg_of_pos_of_neg hK ha]
      have n2 : auxHeight φ - auxHeight ψ < 0 := by
        rw [hA]; linarith [mul_pos (sub_pos.2 hk) hc]
      linarith [mul_neg_of_pos_of_neg e n1,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 r1) n2.le]
    · rcases le_total (1 / 3) (auxCos φ) with hk | hk
      · exact (radius_lt_of_top ha.ge hk h').2.ne ho
      · exact (ovalRadius_lt_of_bottom ha.le hk).ne ho
    · have hk : auxCos φ < 1 / 3 := by
        by_contra hk
        exact (radius_lt_of_top ha.le (not_lt.1 hk) h').2.ne ho
      have n1 : 0 < planeHeight φ (ovalRadius φ) - planeHeight ψ (ovalRadius ψ) := by
        rw [hl]; linarith [mul_pos hK ha]
      have n2 : 0 < auxHeight φ - auxHeight ψ := by
        rw [hA]; linarith [mul_pos (sub_pos.2 hk) hc]
      linarith [mul_pos e n1, mul_nonneg (sub_nonneg.2 r1) n2.le]

/-- Inside a full turn the cosine is less than `1`. -/
theorem cos_lt_one_of_mem {φ : ℝ} (h : φ ∈ Ioo 0 (2 * π)) : cos φ < 1 :=
  (cos_le_one φ).lt_of_ne fun e =>
    h.1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, pi_pos]) h.2).1 e)

/-- **The three moving curves are simple and disjoint.** -/
theorem injOn_nodeCurve (b : Bool) (v : ℝ) :
    InjOn (fun x : Fin 3 × ℝ => nodeCurve b v x.1 x.2) (univ ×ˢ Ioo 0 (2 * π)) := by
  rintro ⟨k, φ⟩ ⟨-, hφ⟩ ⟨k', φ'⟩ ⟨-, hφ'⟩ he
  have h1 := cos_lt_one_of_mem hφ
  have h2 := cos_lt_one_of_mem hφ'
  simp only [nodeCurve, slotRot, polarPoint, Prod.mk.injEq] at he
  obtain ⟨hH, hz⟩ := he
  have hH' : nodeHeight v φ = nodeHeight v φ' := mul_left_cancel₀ (mirrorSign_ne_zero b) hH
  have hR1 := one_le_nodeRadius v h1
  have hR2 := one_le_nodeRadius v h2
  have hR : nodeRadius v φ = nodeRadius v φ' := by
    have := congrArg (‖·‖) hz
    simpa [norm_slotDir, Complex.norm_exp_ofReal_mul_I,
      abs_of_pos (show (0 : ℝ) < nodeRadius v φ by linarith),
      abs_of_pos (show (0 : ℝ) < nodeRadius v φ' by linarith)] using this
  rw [hR, mul_left_comm, mul_left_comm _ ((nodeRadius v φ' : ℝ) : ℂ)] at hz
  have hang := mul_left_cancel₀
    (by exact_mod_cast (show nodeRadius v φ' ≠ 0 by linarith)) hz
  rw [slotDir, slotDir, ← Complex.exp_add, ← Complex.exp_add] at hang
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hang
  have hn' : 2 * π * ((k : ℕ) : ℝ) / 3 + φ = 2 * π * ((k' : ℕ) : ℝ) / 3 + φ' + n * (2 * π) := by
    simpa using congrArg Complex.im hn
  -- a turn by a third is excluded by the separation
  have key : ∀ {x y : ℝ} (m : ℤ), cos x < 1 → cos y < 1 → nodeRadius v x = nodeRadius v y →
      nodeHeight v x = nodeHeight v y → x = y - 2 * π / 3 + m * (2 * π) → False := by
    intro x y m hx hy hR hH e
    have hx' : cos (y - 2 * π / 3) < 1 := by rw [e, cos_add_int_mul_two_pi] at hx; exact hx
    rw [e, (periodic_nodeRadius v).int_mul m _] at hR
    rw [e, (periodic_nodeHeight v).int_mul m _] at hH
    exact nodeHeight_ne hy hx' hR.symm hH.symm
  by_cases hk : k = k'
  · subst hk
    have : n = 0 := by
      have hpi := pi_pos
      have a1 : (n : ℝ) < 1 := by nlinarith [hφ.2, hφ'.1]
      have a2 : (-1 : ℝ) < n := by nlinarith [hφ.1, hφ'.2]
      have b1 : n < 1 := by exact_mod_cast a1
      have b2 : -1 < n := by exact_mod_cast a2
      omega
    subst this
    exact Prod.ext rfl (by simpa using hn')
  fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hk | simp at hn'
  · exact (key (-n) h2 h1 hR.symm hH'.symm (by push_cast; linarith)).elim
  · exact (key (n + 1) h1 h2 hR hH' (by push_cast; linarith)).elim
  · exact (key n h1 h2 hR hH' (by linarith)).elim
  · exact (key (-n) h2 h1 hR.symm hH'.symm (by push_cast; linarith)).elim
  · exact (key (-n + 1) h2 h1 hR.symm hH'.symm (by push_cast; linarith)).elim
  · exact (key n h1 h2 hR hH' (by linarith)).elim

/-! ### Smoothness -/

/-- The radius of the turn is smooth away from the angle zero. -/
theorem contDiffAt_turnRadius {φ : ℝ} (h : cos φ < 1) : ContDiffAt ℝ ∞ turnRadius φ := by
  by_cases hs : sin φ = 0
  · have hc : cos φ < 81 / 100 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, neg_one_le_cos φ]
    refine Polar.contDiff_coreRadius.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds hc)] with x hx
    rw [turnRadius, legWeight_eq_zero hx.le]; ring
  · have hw : ContDiff ℝ ∞ legWeight :=
      smoothTransition.contDiff.comp ((contDiff_cos.sub contDiff_const).mul contDiff_const)
    exact ((contDiffAt_const.sub hw.contDiffAt).mul Polar.contDiff_coreRadius.contDiffAt).add
      (hw.contDiffAt.mul (contDiffAt_const.div
        ((contDiffAt_norm ℝ hs).comp φ contDiff_sin.contDiffAt) (abs_ne_zero.2 hs)))

/-- The radius of the last shape is smooth away from the angle zero. -/
theorem contDiffAt_ovalRadius {φ : ℝ} (h : cos φ < 1) : ContDiffAt ℝ ∞ ovalRadius φ := by
  have hf : ContDiff ℝ ∞ frontWeight :=
    smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_cos))
  have hl : ContDiff ℝ ∞ backRadius :=
    (contDiff_const.add (contDiff_const.mul contDiff_sin)).sub
      (contDiff_const.mul (contDiff_sin.pow 2))
  by_cases hs : sin φ = 0
  · have hc : cos φ < -1 / 10 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, neg_one_le_cos φ]
    refine hl.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds hc)] with x hx
    rw [ovalRadius, frontWeight_eq_zero hx.le]; ring
  · have hd : ContDiff ℝ ∞ dropWeight :=
      smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_cos.sub contDiff_const))
    have hside : ContDiffAt ℝ ∞ sideRadius φ :=
      (((contDiffAt_const.add (contDiffAt_const.mul hd.contDiffAt))).div
        ((contDiffAt_norm ℝ hs).comp φ contDiff_sin.contDiffAt) (abs_ne_zero.2 hs)).add
      ((contDiffAt_const.mul (contDiffAt_const.sub hd.contDiffAt)).div
        (contDiff_sin.contDiffAt (x := φ)) hs)
    exact ((contDiffAt_const.sub hf.contDiffAt).mul hl.contDiffAt).add (hf.contDiffAt.mul hside)

/-- The radius of the moving curve is jointly smooth in time and angle away from the angle zero.
-/
theorem contDiffAt_nodeRadius (v : ℝ) {φ : ℝ} (h : cos φ < 1) :
    ContDiffAt ℝ ∞ (uncurry nodeRadius) (v, φ) := by
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => stage 1 x.1) (v, φ) :=
    ((contDiff_stage 1).comp contDiff_fst).contDiffAt
  exact ((contDiffAt_const.sub hs).mul ((contDiffAt_turnRadius h).comp (v, φ) contDiffAt_snd)).add
    (hs.mul ((contDiffAt_ovalRadius h).comp (v, φ) contDiffAt_snd))

/-- The height of the moving curve is jointly smooth in time and angle away from the angle zero.
-/
theorem contDiffAt_nodeHeight (v : ℝ) {φ : ℝ} (h : cos φ < 1) :
    ContDiffAt ℝ ∞ (uncurry nodeHeight) (v, φ) := by
  have hs : ∀ j, ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => stage j x.1) (v, φ) := fun j =>
    ((contDiff_stage j).comp contDiff_fst).contDiffAt
  have hw : ContDiff ℝ ∞ legWeight :=
    smoothTransition.contDiff.comp ((contDiff_cos.sub contDiff_const).mul contDiff_const)
  have hc : ContDiffAt ℝ ∞ coreHeight φ := Polar.contDiff_coreHeight.contDiffAt
  have ha : ContDiffAt ℝ ∞ auxHeight φ := Polar.contDiff_auxHeight.contDiffAt
  have hl : ContDiffAt ℝ ∞ (fun x => planeHeight x (ovalRadius x)) φ :=
    (((contDiffAt_ovalRadius h).div_const _).mul
      ((contDiffAt_const.mul contDiff_cos.contDiffAt).add
        (contDiffAt_const.mul contDiff_sin.contDiffAt))).div_const _
  exact (contDiffAt_const.sub (hw.contDiffAt.comp (v, φ) contDiffAt_snd)).mul
    (((contDiffAt_const.sub (hs 2)).mul
      (((contDiffAt_const.sub (hs 0)).mul (hc.comp (v, φ) contDiffAt_snd)).add
        ((hs 0).mul (ha.comp (v, φ) contDiffAt_snd)))).add
      ((hs 2).mul (hl.comp (v, φ) contDiffAt_snd)))

/-! ### The time and the place -/

/-- **From `cos φ = 21/25` on the curves are the legs at height `0`, at every time.** -/
theorem nodeCurve_band (b : Bool) (v : ℝ) (k : Fin 3) {φ : ℝ} (h : 21 / 25 ≤ cos φ) :
    nodeCurve b v k φ = slotRot k (polarPoint φ (8 / 5 / |sin φ|) 0) := by
  obtain ⟨e1, e2⟩ := radius_eq_leg h
  simp only [nodeCurve, nodeRadius, nodeHeight, e1, e2, legWeight_eq_one h, sub_self, zero_mul,
    mul_zero]
  congr 2
  ring

/-- Short of the legs the moving curves are in the disc of radius `3`. -/
theorem nodeRadius_lt_three (v : ℝ) {φ : ℝ} (h : cos φ ≤ 21 / 25) : nodeRadius v φ < 3 := by
  obtain ⟨h0, h1⟩ := stage_mem 1 v
  obtain ⟨w0, w1⟩ := legWeight_mem φ
  obtain ⟨g0, g1⟩ := frontWeight_mem φ
  have ht : turnRadius φ < 3 := by
    have hc : coreRadius φ ≤ 29 / 10 := by
      rw [coreRadius]
      nlinarith [Polar.sqrt_sq_eq φ, Real.sqrt_nonneg (cos φ ^ 2 + 3), neg_one_le_cos φ]
    rcases le_or_gt (cos φ) (81 / 100) with hl | hl
    · rw [turnRadius, legWeight_eq_zero hl]; linarith
    have hs : 542 / 1000 ≤ |sin φ| := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_abs (sin φ), abs_nonneg (sin φ)]
    have hline : 8 / 5 / |sin φ| ≤ 296 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [turnRadius]
    nlinarith
  have ho : ovalRadius φ < 3 := by
    rcases le_or_gt (cos φ) (-1 / 10) with hl | hl
    · rw [ovalRadius, frontWeight_eq_zero hl]; linarith [(backRadius_mem φ).2]
    have hs : 542 / 1000 ≤ |sin φ| := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_abs (sin φ), abs_nonneg (sin φ)]
    have hside : sideRadius φ ≤ 296 / 100 := by
      refine (sideRadius_mem (abs_pos.1 (by linarith))).2.trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [ovalRadius]
    nlinarith [(backRadius_mem φ).2]
  rw [nodeRadius]
  exact (convex_Iio (3 : ℝ)) ht ho (sub_nonneg.2 h1) h0 (sub_add_cancel 1 _)

/-- The height of the moving curve stays below `1` in absolute value. -/
theorem abs_nodeHeight_lt (v : ℝ) {φ : ℝ} (h : cos φ < 1) : |nodeHeight v φ| < 1 := by
  obtain ⟨w0, w1⟩ := legWeight_mem φ
  rcases le_or_gt (21 / 25) (cos φ) with hl | hl
  · rw [nodeHeight, legWeight_eq_one hl]; simp
  have hc : coreHeight φ ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.1 ((Polar.abs_coreHeight_le φ).trans_lt (by norm_num))
  have ha : auxHeight φ ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (Polar.abs_auxHeight_lt φ)
  have hR : ovalRadius φ < 3 := by
    have := nodeRadius_lt_three 1 hl.le
    rwa [nodeRadius, stage_of_ge (j := 1) (by norm_num), sub_self, zero_mul, zero_add,
      one_mul] at this
  have hp : planeHeight φ (ovalRadius φ) ∈ Ioo (-1 : ℝ) 1 := by
    have hR0 : 0 ≤ ovalRadius φ / breadth :=
      div_nonneg (by linarith [one_le_ovalRadius h]) breadth_pos.le
    have hR3 : ovalRadius φ / breadth ≤ 3 := by
      rw [div_le_iff₀ breadth_pos, breadth]; linarith
    have h3 : √3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hs : |√3 / 2 * cos φ + 3 / 2 * sin φ| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ √3 / 2 by positivity)]
      nlinarith [abs_cos_le_one φ, abs_sin_le_one φ, abs_nonneg (cos φ), abs_nonneg (sin φ)]
    rw [mem_Ioo, ← abs_lt, planeHeight, abs_div, abs_mul, abs_of_nonneg hR0]
    have := mul_le_mul hR3 hs (abs_nonneg _) (by norm_num)
    norm_num
    linarith
  have hin := (convex_Ioo (-1 : ℝ) 1) ((convex_Ioo (-1 : ℝ) 1) hc ha
    (sub_nonneg.2 (stage_mem 0 v).2) (stage_mem 0 v).1 (sub_add_cancel 1 _)) hp
    (sub_nonneg.2 (stage_mem 2 v).2) (stage_mem 2 v).1 (sub_add_cancel 1 _)
  have := abs_lt.2 hin
  simp only [smul_eq_mul] at this
  rw [nodeHeight, abs_mul, abs_of_nonneg (sub_nonneg.2 w1)]
  nlinarith [abs_nonneg ((1 - stage 2 v) * ((1 - stage 0 v) * coreHeight φ +
    stage 0 v * auxHeight φ) + stage 2 v * planeHeight φ (ovalRadius φ))]

/-- **Short of the legs the curves stay in the open cylinder over the disc of radius `3`, away
from its axis.** -/
theorem nodeCurve_mem (b : Bool) (v : ℝ) (k : Fin 3) {φ : ℝ} (h : cos φ ≤ 21 / 25) :
    |(nodeCurve b v k φ).1| < 1 ∧ 1 ≤ ‖(nodeCurve b v k φ).2‖ ∧ ‖(nodeCurve b v k φ).2‖ < 3 := by
  have hR := one_le_nodeRadius v (φ := φ) (by linarith)
  have e : ‖(nodeCurve b v k φ).2‖ = nodeRadius v φ := by
    simp [nodeCurve, slotRot, polarPoint, norm_slotDir, Complex.norm_exp_ofReal_mul_I,
      abs_of_pos (show (0 : ℝ) < nodeRadius v φ by linarith)]
  refine ⟨?_, e ▸ hR, e ▸ nodeRadius_lt_three v h⟩
  simpa [nodeCurve, slotRot, polarPoint, abs_mul, abs_mirrorSign] using
    abs_nodeHeight_lt v (φ := φ) (by linarith)

end Clasper.GraphLink
