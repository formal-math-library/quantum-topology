import Canon.Bridge.Proofs.Manifold3.YFiltration.Curves
import Canon.Bridge.Proofs.Manifold3.YFiltration.Model

/-!
# The turned cores of the flat Y-clasper and the mirrored cores

Turning the three axes of the flat Y-clasper over moves only the far parts of the three leaves.
The height of a leaf is first simplified, which can be done before the turn, and then the turned
leaf swings about its slot at constant coordinate along it, until it is the mirrored core.  Off
the cores of the node and of the other leaves the swing is seen coordinate by coordinate.

## Main definitions and results

* `Clasper.turnedFamily`: the moving loops, from the turned cores at `0` to the mirrored ones at
  `1`.
* `Clasper.turnedFamily_mem`, `Clasper.deriv_turnedFamily_ne_zero`,
  `Clasper.eq_of_turnedFamily_eq`: they stay an embedded link off the three lines.
-/

open Real Function
open scoped ContDiff

noncomputable section

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Clasper

/-! ### The shape of a moving leaf -/

/-- How far the height of a leaf is simplified at the time `u`. -/
private def simplifyTime (u : ℝ) : ℝ := smoothTransition (2 * u)

/-- How far a leaf has swung at the time `u`. -/
private def swingTime (u : ℝ) : ℝ := smoothTransition (2 * u - 1)

private theorem swingTime_eq_zero_or (u : ℝ) : swingTime u = 0 ∨ simplifyTime u = 1 := by
  rcases le_total u (1 / 2) with h | h
  · exact Or.inl (smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inr (smoothTransition.one_of_one_le (by linarith))

/-- The angle by which a leaf is turned at the time `u`, at the coordinate `x` along its slot. -/
private def swingAngle (u x : ℝ) : ℝ :=
  (1 - swingTime u) * flipAngle x + swingTime u * -(2 * arctan (20 / 13))

/-- The height and the coordinate across the slot of a moving leaf, divided by `sin t`. -/
private def leafSwing (u t : ℝ) : ℂ :=
  (((-((1 - simplifyTime u) * ((3 - 4 * sin t ^ 2) / 4) + simplifyTime u * (13 / 10)) : ℝ) : ℂ) -
      2 * Complex.I) *
    Complex.exp ((swingAngle u (21 / 5 - 2 * cos t) : ℂ) * Complex.I)

/-- **The moving loops**: the cores of the node stay, and each leaf simplifies its height and
swings about its slot. -/
def turnedFamily : Bool × Fin 3 → ℝ → ℝ → ℝ × ℂ
  | (false, k), _, t => slotRot k (stdTube (t, 0))
  | (true, k), u, t => slotRot k (sin t * (leafSwing u t).re,
      ((21 / 5 - 2 * cos t : ℝ) : ℂ) + ((sin t * (leafSwing u t).im : ℝ) : ℂ) * Complex.I)

private theorem flipAngle_eq_zero {x : ℝ} (h : x ≤ 61 / 20) : flipAngle x = 0 := by
  rw [flipAngle, smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

theorem contDiff_flipAngle : ContDiff ℝ ∞ flipAngle :=
  contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem flipAngle_hole : flipAngle (26 / 5) = -π := by
  rw [flipAngle, smoothTransition.one_of_one_le (by norm_num), mul_one]

theorem flipAngle_far : flipAngle (-(13 / 5)) = 0 := flipAngle_eq_zero (by norm_num)

private theorem leafSwing_re_im (u t : ℝ) :
    (leafSwing u t).re =
        -((1 - simplifyTime u) * ((3 - 4 * sin t ^ 2) / 4) + simplifyTime u * (13 / 10)) *
            cos (swingAngle u (21 / 5 - 2 * cos t)) +
          2 * sin (swingAngle u (21 / 5 - 2 * cos t)) ∧
      (leafSwing u t).im =
        -((1 - simplifyTime u) * ((3 - 4 * sin t ^ 2) / 4) + simplifyTime u * (13 / 10)) *
            sin (swingAngle u (21 / 5 - 2 * cos t)) -
          2 * cos (swingAngle u (21 / 5 - 2 * cos t)) := by
  simp only [leafSwing]
  generalize -((1 - simplifyTime u) * ((3 - 4 * sin t ^ 2) / 4) + simplifyTime u * (13 / 10)) = a
  constructor
  · simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring

/-- The moving leaf is never reduced to its radial line. -/
private theorem leafSwing_ne_zero (u t : ℝ) : leafSwing u t ≠ 0 := by
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  generalize -((1 - simplifyTime u) * ((3 - 4 * sin t ^ 2) / 4) + simplifyTime u * (13 / 10)) = a
  intro h
  simpa using congrArg Complex.im h

/-- The height and the coordinate across of a moving leaf are at most `33/10` times `|sin t|`. -/
private theorem abs_leafSwing_le (u t : ℝ) :
    |(leafSwing u t).re| ≤ 33 / 10 ∧ |(leafSwing u t).im| ≤ 33 / 10 := by
  have h : ‖leafSwing u t‖ ≤ 33 / 10 := by
    rw [leafSwing, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (norm_sub_le _ _).trans ?_
    have hu0 : 0 ≤ simplifyTime u := smoothTransition.nonneg _
    have hu1 : simplifyTime u ≤ 1 := smoothTransition.le_one _
    have hs := sin_sq_le_one t
    have hs' := sq_nonneg (sin t)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
    have : |-((1 - simplifyTime u) * ((3 - 4 * sin t ^ 2) / 4) + simplifyTime u * (13 / 10))| ≤
        13 / 10 := by
      rw [abs_le]
      constructor <;> nlinarith
    linarith
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

/-! ### The coordinates at the slots -/

private theorem coord_le {j k : Fin 3} (hjk : j ≠ k) (q : ℝ × ℂ) :
    (slotRotInv j (slotRot k q)).2.re ≤ -q.2.re / 2 + 7 / 8 * |q.2.im| := by
  show ((starRingEnd ℂ) (slotDir j) * (slotDir k * q.2)).re ≤ _
  have hs : Real.sqrt 3 / 2 ≤ 7 / 8 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hs0 : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have e : ∀ w : ℂ, (starRingEnd ℂ) (slotDir j) * (slotDir j * w) = w := fun w => by
    rw [← mul_assoc, mul_comm ((starRingEnd ℂ) _), slotDir_mul_conj, one_mul]
  rcases slotDir_eq_mul_of_ne hjk with h | h <;> rw [h, mul_assoc, e, Complex.mul_re] <;>
    nlinarith [le_abs_self q.2.im, neg_abs_le q.2.im, abs_nonneg q.2.im]

private theorem coord_self (k : Fin 3) (q : ℝ × ℂ) : slotRotInv k (slotRot k q) = q :=
  slotRotInv_slotRot k q

private theorem node_coord (t : ℝ) : (stdTube (t, 0)).1 = -(sin (3 * t) / 4) ∧
    (stdTube (t, 0)).2.re = 1 + 2 * cos t ∧ (stdTube (t, 0)).2.im = 2 * sin t := by
  obtain ⟨h1, h2, h3⟩ := stdTube_coords t 0
  simp at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A core of the node stays at coordinates at most `8/5` along the other slots. -/
private theorem node_far {j k : Fin 3} (hjk : j ≠ k) (t : ℝ) :
    (slotRotInv j (slotRot k (stdTube (t, 0)))).2.re ≤ 8 / 5 := by
  refine (coord_le hjk _).trans ?_
  obtain ⟨-, h2, h3⟩ := node_coord t
  have hcs := sin_sq_add_cos_sq t
  rw [h2, h3, abs_mul, abs_two]
  nlinarith [sq_nonneg (-cos t + 7 / 4 * |sin t| - 21 / 10), sq_nonneg (7 / 4 * cos t + |sin t|),
    sq_abs (sin t)]

/-- A core of the notion stays at coordinates at most `3` along its own slot. -/
private theorem node_near (k : Fin 3) (t : ℝ) :
    (slotRotInv k (slotRot k (stdTube (t, 0)))).2.re ≤ 3 := by
  rw [coord_self, (node_coord t).2.1]
  linarith [cos_le_one t]

/-- The coordinate along its slot of a moving leaf. -/
private theorem leaf_near (k : Fin 3) (u t : ℝ) :
    (slotRotInv k (turnedFamily (true, k) u t)).2.re = 21 / 5 - 2 * cos t := by
  rw [turnedFamily, coord_self]
  simp

/-- A leaf between the coordinates `11/5` and `31/5` along its slot, at most `33/10` off it,
stays below `9/5` along the other slots. -/
private theorem far_of_leaf {j k : Fin 3} (hjk : j ≠ k) {q : ℝ × ℂ} (hx : 11 / 5 ≤ q.2.re)
    (hy : |q.2.im| ≤ 33 / 10) : (slotRotInv j (slotRot k q)).2.re ≤ 9 / 5 := by
  refine (coord_le hjk q).trans ?_
  linarith

private theorem leaf_far {j k : Fin 3} (hjk : j ≠ k) (u t : ℝ) :
    (slotRotInv j (turnedFamily (true, k) u t)).2.re ≤ 9 / 5 := by
  refine far_of_leaf hjk ?_ ?_
  · simp
    linarith [cos_le_one t]
  · simp [abs_mul]
    exact (mul_le_mul (abs_sin_le_one t) (abs_leafSwing_le u t).2 (abs_nonneg _) one_pos.le).trans
      (by norm_num)

/-! ### The two ends -/

private theorem axisTurn_of_eq_zero {j : Fin 3} {α : ℝ → ℝ} {p : ℝ × ℂ}
    (h : α (slotRotInv j p).2.re = 0) : axisTurn j α p = p := by
  have e : radialTurn α (slotRotInv j p) = slotRotInv j p := by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [radialTurn, h]
  rw [axisTurn, comp_apply, comp_apply, e, slotRot_slotRotInv]

private theorem axisTurn_slotRot (k : Fin 3) (α : ℝ → ℝ) (q : ℝ × ℂ) :
    axisTurn k α (slotRot k q) = slotRot k (radialTurn α q) := by
  rw [axisTurn, comp_apply, comp_apply, coord_self]

/-- At the time `0` the loops are the turned cores. -/
theorem turnedFamily_zero (c : Bool × Fin 3) (t : ℝ) :
    turnedFamily c 0 t = axisTurns (fun _ => flipAngle) (flatYTube c (t, 0)) := by
  have hfix : ∀ (j : Fin 3) (p : ℝ × ℂ), (slotRotInv j p).2.re ≤ 61 / 20 →
      axisTurn j flipAngle p = p := fun j p h => axisTurn_of_eq_zero (flipAngle_eq_zero h)
  obtain ⟨b, k⟩ := c
  cases b
  · have e : flatYTube (false, k) (t, 0) = slotRot k (stdTube (t, 0)) := by
      show flatYChart (Sum.inr (Sum.inr 0)) (slotRot k (stdTube (t, discCompress 0))) = _
      rw [discCompress_of_norm_le_one (by simp)]
      rfl
    rw [e, axisTurns, comp_apply, comp_apply]
    have h : ∀ j, axisTurn j flipAngle (slotRot k (stdTube (t, 0))) =
        slotRot k (stdTube (t, 0)) := fun j => hfix j _ <| by
      by_cases hj : j = k
      · subst hj; linarith [node_near j t]
      · linarith [node_far hj t]
    rw [h, h, h]
    rfl
  · set q : ℝ × ℂ := stdFlip false (stdTube (t, 0)) with hqdef
    obtain ⟨h1, h2, h3⟩ := node_coord t
    have q1 : q.1 = -(sin (3 * t) / 4) := h1
    have q2 : q.2.re = 21 / 5 - 2 * cos t := by
      simp [hqdef, stdFlip, h2]
      ring
    have q3 : q.2.im = -(2 * sin t) := by simp [hqdef, stdFlip, h3]
    have e : flatYTube (true, k) (t, 0) = slotRot k q := by
      show flatYChart (Sum.inl k) (slotRot 0 (stdTube (t, discCompress 0))) = _
      rw [discCompress_of_norm_le_one (by simp), slotRot_zero]
      rfl
    have hs : simplifyTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have hw : swingTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
    have hturn : slotRot k (radialTurn flipAngle q) = turnedFamily (true, k) 0 t := by
      refine congrArg (slotRot k) ?_
      obtain ⟨hr, hi⟩ := leafSwing_re_im 0 t
      simp only [hs, hw, swingAngle, sub_zero, one_mul, zero_mul, add_zero] at hr hi
      refine Prod.ext ?_ (Complex.ext ?_ ?_)
      · simp only [radialTurn]
        rw [q1, q2, q3, hr, sin_three_mul]
        ring
      · simp [radialTurn, q2]
      · simp only [radialTurn, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        rw [q1, q2, q3, hi, sin_three_mul]
        ring
    have hbefore : ∀ j, j ≠ k → axisTurn j flipAngle (slotRot k q) = slotRot k q := fun j hj =>
      hfix j _ <| by
        have := far_of_leaf hj (q := q) (by rw [q2]; linarith [cos_le_one t])
          (by rw [q3, abs_neg, abs_mul, abs_two]; linarith [abs_sin_le_one t])
        linarith
    have hafter : ∀ j, j ≠ k →
        axisTurn j flipAngle (turnedFamily (true, k) 0 t) = turnedFamily (true, k) 0 t :=
      fun j hj => hfix j _ (by linarith [leaf_far hj 0 t])
    rw [e, axisTurns, comp_apply, comp_apply]
    have hk : axisTurn k flipAngle (slotRot k q) = turnedFamily (true, k) 0 t := by
      rw [axisTurn_slotRot, hturn]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 :=
      (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k
    · rw [hk, hafter 1 (by decide), hafter 2 (by decide)]
    · rw [hbefore 0 (by decide), hk, hafter 2 (by decide)]
    · rw [hbefore 0 (by decide), hbefore 1 (by decide), hk]

/-- At the time `1` the loops are the mirrored cores. -/
theorem turnedFamily_one (c : Bool × Fin 3) (t : ℝ) : turnedFamily c 1 t = mirroredCore c t := by
  obtain ⟨b, k⟩ := c
  cases b
  · refine congrArg (slotRot k) ?_
    obtain ⟨h1, h2, h3⟩ := node_coord t
    refine Prod.ext h1 (Complex.ext ?_ ?_)
    · rw [h2]; simp [Complex.exp_ofReal_mul_I_re]
    · rw [h3]; simp [Complex.exp_ofReal_mul_I_im]
  · refine congrArg (slotRot k) ?_
    have hs : simplifyTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    have hw : swingTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    obtain ⟨hr, hi⟩ := leafSwing_re_im 1 t
    simp only [hs, hw, swingAngle, sub_self, zero_mul, zero_add, one_mul, cos_neg, sin_neg]
      at hr hi
    have hc := cos_sq_arctan (20 / 13)
    have hsc : sin (2 * arctan (20 / 13)) = 2 * (20 / 13) * cos (arctan (20 / 13)) ^ 2 := by
      rw [sin_two_mul, sin_arctan, cos_arctan]
      field_simp
    have hr' : (leafSwing 1 t).re = -(13 / 10) := by
      rw [hr, cos_two_mul, hsc, hc]
      norm_num
    have hi' : (leafSwing 1 t).im = 2 := by
      rw [hi, cos_two_mul, hsc, hc]
      norm_num
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · show sin t * (leafSwing 1 t).re = _
      rw [hr']
      ring
    · simp [Complex.exp_re]
    · simp [Complex.exp_im, hi']
      ring

/-! ### Smoothness, periodicity and speed -/

/-- The moving loops are smooth in both variables. -/
theorem contDiff_turnedFamily (c : Bool × Fin 3) : ContDiff ℝ ∞ (uncurry (turnedFamily c)) := by
  obtain ⟨b, k⟩ := c
  cases b
  · exact (contDiff_slotRot k).comp (contDiff_stdTube.comp (contDiff_snd.prodMk contDiff_const))
  · have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => simplifyTime p.1 :=
      smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
    have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => swingTime p.1 :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
    have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => 21 / 5 - 2 * cos p.2 :=
      contDiff_const.sub (contDiff_const.mul (contDiff_cos.comp contDiff_snd))
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => swingAngle p.1 (21 / 5 - 2 * cos p.2) :=
      ((contDiff_const.sub hv).mul (contDiff_flipAngle.comp hx)).add (hv.mul contDiff_const)
    have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => leafSwing p.1 p.2 :=
      ((Complex.ofRealCLM.contDiff.comp
        ((((contDiff_const.sub hu).mul ((contDiff_const.sub (contDiff_const.mul (hs.pow 2))).div_const
          _)).add (hu.mul contDiff_const)).neg)).sub contDiff_const).mul
        (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const))
    exact (contDiff_slotRot k).comp ((hs.mul (Complex.reCLM.contDiff.comp hG)).prodMk
      ((Complex.ofRealCLM.contDiff.comp hx).add ((Complex.ofRealCLM.contDiff.comp
        (hs.mul (Complex.imCLM.contDiff.comp hG))).mul contDiff_const)))

/-- The moving loops have period `2π`. -/
theorem periodic_turnedFamily (c : Bool × Fin 3) (u : ℝ) :
    Periodic (turnedFamily c u) (2 * π) := fun t => by
  obtain ⟨b, k⟩ := c
  cases b
  · exact congrArg (slotRot k) (stdTube_add_two_pi t 0)
  · simp only [turnedFamily, leafSwing, sin_add_two_pi, cos_add_two_pi]

/-- The moving loops never stop. -/
theorem deriv_turnedFamily_ne_zero (c : Bool × Fin 3) (u t : ℝ) :
    deriv (turnedFamily c u) t ≠ 0 := by
  intro h0
  have hF : ContDiff ℝ ∞ (turnedFamily c u) :=
    (contDiff_turnedFamily c).comp (contDiff_prodMk_right u)
  have hd : HasDerivAt (turnedFamily c u) 0 t := h0 ▸ (hF.differentiable (by simp) t).hasDerivAt
  obtain ⟨b, k⟩ := c
  -- the coordinates at the slot do not move either
  have hq : HasDerivAt (fun s => slotRotInv k (turnedFamily (b, k) u s)) 0 t := by
    have h1 : HasFDerivAt (slotRotInv k) (fderiv ℝ (slotRotInv k) (turnedFamily (b, k) u t))
        (turnedFamily (b, k) u t) := (smoothPosAt_slotRotInv k _).differentiableAt.hasFDerivAt
    have h2 := h1.comp_hasDerivAt t hd
    rw [map_zero] at h2
    exact h2
  have hre : HasDerivAt (fun s => (slotRotInv k (turnedFamily (b, k) u s)).2.re) 0 t := by
    have h2 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t hq
    rw [map_zero] at h2
    exact h2
  have him : HasDerivAt (fun s => (slotRotInv k (turnedFamily (b, k) u s)).2.im) 0 t := by
    have h2 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t hq
    rw [map_zero] at h2
    exact h2
  cases b
  · have e1 : (fun s => (slotRotInv k (turnedFamily (false, k) u s)).2.re) =
        fun s => 1 + 2 * cos s := funext fun s => by rw [turnedFamily, coord_self, (node_coord s).2.1]
    have e2 : (fun s => (slotRotInv k (turnedFamily (false, k) u s)).2.im) = fun s => 2 * sin s :=
      funext fun s => by rw [turnedFamily, coord_self, (node_coord s).2.2]
    rw [e1] at hre
    rw [e2] at him
    have a := hre.unique (((hasDerivAt_cos t).const_mul 2).const_add 1)
    have b := him.unique ((hasDerivAt_sin t).const_mul 2)
    nlinarith [sin_sq_add_cos_sq t]
  · have e1 : (fun s => (slotRotInv k (turnedFamily (true, k) u s)).2.re) =
        fun s => 21 / 5 - 2 * cos s := funext fun s => leaf_near k u s
    rw [e1] at hre
    have hst : sin t = 0 := by
      have := hre.unique (((hasDerivAt_cos t).const_mul 2).const_sub (21 / 5))
      linarith
    have hfst : HasDerivAt (fun s => (slotRotInv k (turnedFamily (true, k) u s)).1) 0 t := by
      have h2 := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hq
      rw [map_zero] at h2
      exact h2
    have e2 : (fun s => (slotRotInv k (turnedFamily (true, k) u s)).1) =
        fun s => sin s * (leafSwing u s).re := funext fun s => by rw [turnedFamily, coord_self]
    have e3 : (fun s => (slotRotInv k (turnedFamily (true, k) u s)).2.im) =
        fun s => sin s * (leafSwing u s).im := funext fun s => by
      rw [turnedFamily, coord_self]; simp
    rw [e2] at hfst
    rw [e3] at him
    have hG : DifferentiableAt ℝ (leafSwing u) t := by
      unfold leafSwing swingAngle
      have := contDiff_flipAngle.differentiable (by simp)
      fun_prop
    have a := hfst.unique ((hasDerivAt_sin t).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hG.hasDerivAt))
    have b := him.unique ((hasDerivAt_sin t).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hG.hasDerivAt))
    simp [hst] at a b
    have hc : cos t ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq t
      rw [hst, hc] at this
      norm_num at this
    exact leafSwing_ne_zero u t (Complex.ext (a.resolve_left hc) (b.resolve_left hc))

/-! ### The link stays embedded off the lines -/

/-- The moving loops stay off the three lines. -/
theorem turnedFamily_mem (c : Bool × Fin 3) (u t : ℝ) :
    turnedFamily c u t ∈ flatYPunctured := by
  obtain ⟨b, k⟩ := c
  intro i hi
  -- along the slot of a line that line has the coordinate `26/5`
  have hline : (slotRotInv i (turnedFamily (b, k) u t)).2 = 26 / 5 := by
    show (starRingEnd ℂ) (slotDir i) * (turnedFamily (b, k) u t).2 = _
    rw [hi, mul_left_comm, mul_comm ((starRingEnd ℂ) _), slotDir_mul_conj, mul_one]
  have hre : (slotRotInv i (turnedFamily (b, k) u t)).2.re = 26 / 5 := by
    rw [hline]; norm_num
  cases b
  · by_cases hik : i = k
    · subst hik
      have := node_near i t
      rw [turnedFamily] at hre
      linarith
    · have := node_far hik t
      rw [turnedFamily] at hre
      linarith
  · by_cases hik : i = k
    swap
    · linarith [leaf_far hik u t]
    subst hik
    have hx : 21 / 5 - 2 * cos t = 26 / 5 := by rw [← leaf_near i u t, hre]
    have him : sin t * (leafSwing u t).im = 0 := by
      have := congrArg Complex.im hline
      rw [turnedFamily, coord_self] at this
      simpa using this
    have hct : cos t = -1 / 2 := by linarith
    rcases mul_eq_zero.1 him with h | h
    · nlinarith [sin_sq_add_cos_sq t]
    rw [(leafSwing_re_im u t).2, hx] at h
    rcases swingTime_eq_zero_or u with hv | hu
    · simp [swingAngle, hv, flipAngle_hole] at h
    · rw [hu] at h
      -- the angle lies between `-π` and `-2 arctan (20/13)`
      set θ := swingAngle u (26 / 5)
      have hv0 : 0 ≤ swingTime u := smoothTransition.nonneg _
      have hv1 : swingTime u ≤ 1 := smoothTransition.le_one _
      have ha0 : 0 < arctan (20 / 13) := arctan_pos.2 (by norm_num)
      have ha1 := arctan_lt_pi_div_two (20 / 13)
      have hθ : θ = -((1 - swingTime u) * π + swingTime u * (2 * arctan (20 / 13))) := by
        simp only [θ, swingAngle, flipAngle_hole]; ring
      have hpos : 0 < sin (-(arctan (20 / 13) + θ)) :=
        sin_pos_of_pos_of_lt_pi (by rw [hθ]; nlinarith) (by rw [hθ]; nlinarith)
      rw [sin_neg, sin_add, sin_arctan, cos_arctan] at hpos
      have hr : 0 < sqrt (1 + (20 / 13 : ℝ) ^ 2) := by positivity
      field_simp at hpos
      linarith

/-- Over the disc a swung leaf is at least as high as `13/10` and at most `2` across,
per unit of `sin t`. -/
private theorem leafSwing_over_node {u t : ℝ} (hu : simplifyTime u = 1)
    (hx : 21 / 5 - 2 * cos t ≤ 61 / 20) :
    (leafSwing u t).re ≤ -(13 / 10) ∧ |(leafSwing u t).im| ≤ 2 := by
  obtain ⟨hr, hi⟩ := leafSwing_re_im u t
  rw [hu] at hr hi
  simp only [swingAngle, flipAngle_eq_zero hx, mul_zero, zero_add, sub_self, zero_mul, one_mul,
    mul_neg, cos_neg, sin_neg] at hr hi
  set v := swingTime u * (2 * arctan (20 / 13)) with hv
  have hv0 : 0 ≤ swingTime u := smoothTransition.nonneg _
  have hv1 : swingTime u ≤ 1 := smoothTransition.le_one _
  have ha0 : 0 < arctan (20 / 13) := arctan_pos.2 (by norm_num)
  have ha1 := arctan_lt_pi_div_two (20 / 13)
  set β := v / 2 with hβ
  have hb0 : 0 ≤ β := by rw [hβ, hv]; nlinarith
  have hb1 : β ≤ arctan (20 / 13) := by rw [hβ, hv]; nlinarith
  have hsb : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [pi_pos])
  have hd : 0 ≤ sin (arctan (20 / 13) - β) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  rw [sin_sub, sin_arctan, cos_arctan] at hd
  have hq : 0 < sqrt (1 + (20 / 13 : ℝ) ^ 2) := by positivity
  field_simp at hd
  have hre : (leafSwing u t).re ≤ -(13 / 10) := by
    rw [hr, show v = 2 * β by rw [hβ]; ring, cos_two_mul, sin_two_mul]
    nlinarith [sin_sq_add_cos_sq β, mul_nonneg hsb (show 0 ≤ 20 * cos β - 13 * sin β by linarith)]
  refine ⟨hre, abs_le_of_sq_le_sq ?_ (by norm_num)⟩
  have hsum : (leafSwing u t).re ^ 2 + (leafSwing u t).im ^ 2 = (13 / 10) ^ 2 + 4 := by
    rw [hr, hi]
    linear_combination ((13 / 10) ^ 2 + 4 : ℝ) * sin_sq_add_cos_sq v
  nlinarith

/-- A core of the node does not meet the leaf at its slot. -/
private theorem node_ne_leaf (k : Fin 3) (u s t : ℝ) :
    turnedFamily (false, k) u s ≠ turnedFamily (true, k) u t := by
  intro e
  have e' := slotRot_injective k e
  obtain ⟨h1, h2, h3⟩ := node_coord s
  have ex : 1 + 2 * cos s = 21 / 5 - 2 * cos t := by
    have := congrArg (fun p : ℝ × ℂ => p.2.re) e'
    simpa [h2] using this
  have ey : 2 * sin s = sin t * (leafSwing u t).im := by
    have := congrArg (fun p : ℝ × ℂ => p.2.im) e'
    simpa [h3] using this
  have eh : -(sin (3 * s) / 4) = sin t * (leafSwing u t).re := by
    have := congrArg Prod.fst e'
    simpa [h1] using this
  have hs := sin_sq_add_cos_sq s
  have ht := sin_sq_add_cos_sq t
  have hx : 21 / 5 - 2 * cos t ≤ 61 / 20 := by linarith [cos_le_one s]
  rcases swingTime_eq_zero_or u with hv | hu
  · obtain ⟨hr, hi⟩ := leafSwing_re_im u t
    simp only [swingAngle, hv, sub_zero, zero_mul, add_zero, flipAngle_eq_zero hx,
      cos_zero, sin_zero, mul_one, mul_zero, zero_sub] at hr hi
    rw [hi] at ey
    rw [hr, sin_three_mul] at eh
    have hss : sin s = -sin t := by linarith
    have hc : cos t = 4 / 5 := by
      have h : (cos s - cos t) * (cos s + cos t) = 0 := by
        rw [hss] at hs
        linarith
      rw [show cos s + cos t = 8 / 5 by linarith] at h
      linarith
    have hq : sin t ^ 2 = 9 / 25 := by rw [hc] at ht; linarith
    have hu0 : 0 ≤ simplifyTime u := smoothTransition.nonneg _
    have hu1 : simplifyTime u ≤ 1 := smoothTransition.le_one _
    rw [hss, hq] at eh
    have : sin t * (39 / 100 * (2 - simplifyTime u) + 13 / 10 * simplifyTime u) = 0 := by
      linear_combination eh + sin t * hq
    rcases mul_eq_zero.1 this with h | h
    · rw [h] at hq
      norm_num at hq
    · linarith
  · obtain ⟨hre, him⟩ := leafSwing_over_node hu hx
    have hle : |sin s| ≤ |sin t| := by
      have := congrArg abs ey
      rw [abs_mul, abs_mul, abs_two] at this
      nlinarith [abs_nonneg (sin t)]
    have hh : 13 / 10 * |sin t| ≤ 3 / 4 * |sin t| := by
      have := congrArg abs eh
      rw [sin_three_mul, abs_mul, abs_of_nonpos (show (leafSwing u t).re ≤ 0 by linarith)] at this
      have h4 : |-((3 * sin s - 4 * sin s ^ 3) / 4)| ≤ 3 / 4 * |sin s| := by
        rw [show -((3 * sin s - 4 * sin s ^ 3) / 4) = sin s * -((3 - 4 * sin s ^ 2) / 4) by ring,
          abs_mul, mul_comm (3 / 4 : ℝ)]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
          nlinarith [sin_sq_le_one s]
      nlinarith [abs_nonneg (sin t)]
    have h0 : sin t = 0 := abs_eq_zero.1 (by linarith [abs_nonneg (sin t)])
    have h1' : sin s = 0 := abs_eq_zero.1 (le_antisymm (by rwa [h0, abs_zero] at hle)
      (abs_nonneg _))
    rw [h0] at ht
    rw [h1'] at hs
    have h : (cos s - cos t) * (cos s + cos t) = 0 := by linear_combination hs - ht
    rw [show cos s + cos t = 8 / 5 by linarith] at h
    have hc : cos t = 4 / 5 := by linarith
    rw [hc] at ht
    norm_num at ht

/-- A point of the circle from its two coordinates. -/
private theorem exp_eq_exp {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    Circle.exp s = Circle.exp t :=
  Circle.ext (Complex.ext (by simp [Complex.exp_ofReal_mul_I_re, hc])
    (by simp [Complex.exp_ofReal_mul_I_im, hs]))

/-- **The moving loops stay an embedded link**: at each time two of their points coincide only if
they are the same point of the same loop. -/
theorem eq_of_turnedFamily_eq {c d : Bool × Fin 3} {u s t : ℝ}
    (e : turnedFamily c u s = turnedFamily d u t) : c = d ∧ Circle.exp s = Circle.exp t := by
  obtain ⟨a, j⟩ := c
  obtain ⟨b, k⟩ := d
  -- a leaf sees every other piece far below it
  have hsep : ∀ {j k : Fin 3} {b : Bool} {s t : ℝ}, j ≠ k →
      turnedFamily (true, j) u s ≠ turnedFamily (b, k) u t := by
    intro j k b s t hjk e
    have h1 := leaf_near j u s
    rw [e] at h1
    have h2 : (slotRotInv j (turnedFamily (b, k) u t)).2.re ≤ 9 / 5 := by
      cases b
      · exact (node_far hjk t).trans (by norm_num)
      · exact leaf_far hjk u t
    linarith [cos_le_one s]
  cases a <;> cases b
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨-, m, hm⟩ := exists_int_of_stdTube_eq (by norm_num) (by norm_num)
        (slotRot_injective j e)
      exact ⟨rfl, by rw [hm, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]⟩
    · exact absurd e (slotRot_stdTube_ne_of_ne hjk s t (by norm_num) (by norm_num))
  · by_cases hjk : j = k
    · exact absurd (hjk ▸ e) (node_ne_leaf k u s t)
    · exact absurd e.symm (hsep (Ne.symm hjk))
  · by_cases hjk : j = k
    · exact absurd (hjk ▸ e).symm (node_ne_leaf k u t s)
    · exact absurd e (hsep hjk)
  · by_cases hjk : j = k
    swap
    · exact absurd e (hsep hjk)
    subst hjk
    have e' := slotRot_injective j e
    have hc : cos s = cos t := by
      have := congrArg (fun p : ℝ × ℂ => p.2.re) e'
      simp at this
      linarith
    have hG : leafSwing u s = leafSwing u t := by
      simp only [leafSwing, hc, sin_sq]
    have hW : (sin s : ℂ) * leafSwing u s = (sin t : ℂ) * leafSwing u t := by
      refine Complex.ext ?_ ?_
      · simpa [Complex.mul_re] using congrArg Prod.fst e'
      · simpa [Complex.mul_im] using congrArg (fun p : ℝ × ℂ => p.2.im) e'
    rw [hG] at hW
    exact ⟨rfl, exp_eq_exp hc
      (by exact_mod_cast mul_right_cancel₀ (leafSwing_ne_zero u t) hW)⟩

end Clasper

end
