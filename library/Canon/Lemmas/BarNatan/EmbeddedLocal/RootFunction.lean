/-
Saddles with a handle and given crossings of the axis.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BarNatan.EmbeddedLocal.HandleSide

/-!
# Saddles with a handle at a given place

A surface that is outside a compact set the saddle `t = y ^ 2 - x ^ 2`, and that crosses the
`t`-axis in three given points, has a handle.  The three points may be moved, so all these surfaces
are isotopic to the small handle.

## Main results

* `RefinedNotions.EmbeddedLocal.isotopicIn_rootFn`: the three points may be moved.
* `RefinedNotions.EmbeddedLocal.IsRootTriple.isotopicIn_handle`: the surface is the plane with a small
  handle, up to isotopy.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {z₁ z₂ z₃ : ℝ}

/-- A function with compact support that is `1` on `[-2, 2]`. -/
def rootCut (t : ℝ) : ℝ := Real.smoothTransition ((9 - t ^ 2) / 4)

theorem contDiff_rootCut : ContDiff ℝ ∞ rootCut := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem rootCut_of_le {t : ℝ} (h : t ^ 2 ≤ 5) : rootCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rootCut_of_ge {t : ℝ} (h : 9 ≤ t ^ 2) : rootCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The function `t - rootShift t` has the zeros `z₁`, `z₂` and `z₃` and is `t` far out. -/
def rootShift (z₁ z₂ z₃ t : ℝ) : ℝ := rootCut t * (t - (t - z₁) * (t - z₂) * (t - z₃))

/-- The zero set of this function is the saddle `t = y ^ 2 - x ^ 2` with a handle, crossing the axis
at the heights `z₁`, `z₂` and `z₃`. -/
def rootFn (z₁ z₂ z₃ : ℝ) (q : ℂ × ℝ) : ℝ :=
  q.2 + (q.1.re ^ 2 - q.1.im ^ 2) - rootShift z₁ z₂ z₃ q.2 *
    (Real.exp 1 * expNegInvGlue (1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000))

/-- The heights of three different points in `[-2, 2]`, in order. -/
structure IsRootTriple (z₁ z₂ z₃ : ℝ) : Prop where
  left : -2 < z₁
  lt₁₂ : z₁ < z₂
  lt₂₃ : z₂ < z₃
  right : z₃ < 2

/-- The signs on the axis are those of the polynomial. -/
theorem IsRootTriple.sign (h : IsRootTriple z₁ z₂ z₃) (t : ℝ) :
    0 ≤ (t - rootShift z₁ z₂ z₃ t) * ((t - z₁) * (t - z₂) * (t - z₃)) ∧
      (t - rootShift z₁ z₂ z₃ t = 0 ↔ (t - z₁) * (t - z₂) * (t - z₃) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ P, t - rootCut t * (t - P) = (1 - rootCut t) * t + rootCut t * P := fun P => by ring
  have c0 : 0 ≤ rootCut t := Real.smoothTransition.nonneg _
  have c1 : 0 ≤ 1 - rootCut t := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have c : 0 < 1 - rootCut t ∨ 0 < rootCut t := by
    rcases c0.eq_or_lt with h5 | h5
    · exact Or.inl (by rw [← h5]; norm_num)
    · exact Or.inr h5
  rw [rootShift]
  rcases le_or_gt (t ^ 2) 5 with h5 | h5
  · rw [rootCut_of_le h5, one_mul, sub_sub_cancel]
    exact ⟨mul_self_nonneg _, Iff.rfl⟩
  · rw [e]
    rcases le_or_gt 0 t with h6 | h6
    · have h7 : 2 < t := by nlinarith
      have hP : 0 < (t - z₁) * (t - z₂) * (t - z₃) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have ha : 0 < (1 - rootCut t) * t + rootCut t * ((t - z₁) * (t - z₂) * (t - z₃)) := by
        rcases c with c | c
        · exact add_pos_of_pos_of_nonneg (mul_pos c (by linarith)) (mul_nonneg c0 hP.le)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg c1 h6) (mul_pos c hP)
      exact ⟨(mul_pos ha hP).le, iff_of_false ha.ne' hP.ne'⟩
    · have h7 : t < -2 := by nlinarith
      have hP : (t - z₁) * (t - z₂) * (t - z₃) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      have ha : (1 - rootCut t) * t + rootCut t * ((t - z₁) * (t - z₂) * (t - z₃)) < 0 := by
        rcases c with c | c
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg c h6)
            (mul_nonpos_of_nonneg_of_nonpos c0 hP.le)
        · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos c1 h6.le)
            (mul_neg_of_pos_of_neg c hP)
      exact ⟨(mul_pos_of_neg_of_neg ha hP).le, iff_of_false ha.ne hP.ne⟩

theorem contDiff_rootShift : ContDiff ℝ ∞ (rootShift z₁ z₂ z₃) := by
  have := contDiff_rootCut
  unfold rootShift
  fun_prop

theorem contDiff_rootFn : ContDiff ℝ ∞ (rootFn z₁ z₂ z₃) := by
  have h1 := contDiff_re
  have h2 := contDiff_im
  have h3 := contDiff_rootShift (z₁ := z₁) (z₂ := z₂) (z₃ := z₃)
  unfold rootFn
  fun_prop

theorem glue_axis : Real.exp 1 * expNegInvGlue (1 - (0 ^ 2 + 0 ^ 2) / 1000) = 1 := by
  rw [expNegInvGlue, if_neg (by norm_num), ← Real.exp_add]
  norm_num

theorem rootFn_axis {q : ℂ × ℝ} (hq : q.1 = 0) :
    rootFn z₁ z₂ z₃ q = q.2 - rootShift z₁ z₂ z₃ q.2 := by
  simp only [rootFn, hq, Complex.zero_re, Complex.zero_im, glue_axis]
  ring

/-- Far out the surface is the saddle. -/
theorem rootFn_of_notMem {q : ℂ × ℝ} (hq : q ∉ closedBall (0 : ℂ × ℝ) 40) :
    rootFn z₁ z₂ z₃ q = q.2 + (q.1.re ^ 2 - q.1.im ^ 2) := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or, not_le, not_le,
    Real.norm_eq_abs] at hq
  rw [rootFn, sub_eq_self]
  rcases hq with h | h
  · have h1 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [expNegInvGlue.zero_of_nonpos (by nlinarith), mul_zero, mul_zero]
  · rw [rootShift, rootCut_of_ge (by nlinarith [sq_abs q.2]), zero_mul, zero_mul]

theorem fderiv_rootFn (q : ℂ × ℝ) (u v w : ℝ) :
    fderiv ℝ (rootFn z₁ z₂ z₃) q (⟨u, v⟩, w) = w + 2 * (q.1.re * u - q.1.im * v) -
      (deriv (rootShift z₁ z₂ z₃) q.2 * w *
        (Real.exp 1 * expNegInvGlue (1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000)) -
      rootShift z₁ z₂ z₃ q.2 * (Real.exp 1 *
        (((1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000) ^ 2)⁻¹ *
          expNegInvGlue (1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000))) *
          (2 * (q.1.re * u + q.1.im * v) / 1000)) := by
  refine fderiv_eq_of_line (contDiff_rootFn.differentiable (by simp) q) ?_
  have hx := hasDerivAt_affine q.1.re u
  have hy := hasDerivAt_affine q.1.im v
  have ht := hasDerivAt_affine q.2 w
  have hA := (((hx.pow 2).add (hy.pow 2)).div_const 1000).const_sub 1
  have hE := HasDerivAt.comp (h₂ := expNegInvGlue) (0 : ℝ) (expNegInvGlue.hasDerivAt _) hA
  have hS := HasDerivAt.comp (h₂ := rootShift z₁ z₂ z₃) (0 : ℝ)
    (contDiff_rootShift.differentiable (by simp) _).hasDerivAt ht
  have := (ht.add ((hx.pow 2).sub (hy.pow 2))).sub (hS.mul (hE.const_mul (Real.exp 1)))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp
    ring
  · simp [rootFn]

/-- The shift is bounded. -/
theorem IsRootTriple.abs_rootShift_le (h : IsRootTriple z₁ z₂ z₃) (t : ℝ) :
    |rootShift z₁ z₂ z₃ t| ≤ 128 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have c0 : 0 ≤ rootCut t := Real.smoothTransition.nonneg _
  have c1 : rootCut t ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt 9 (t ^ 2) with h5 | h5
  · rw [rootShift, rootCut_of_ge h5]
    norm_num
  · have h6 : |t| < 3 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
    have h7 : ∀ z, -2 < z → z < 2 → |t - z| ≤ 5 := fun z h7 h8 =>
      abs_le.2 ⟨by linarith [(abs_lt.1 h6).1], by linarith [(abs_lt.1 h6).2]⟩
    rw [rootShift, abs_mul, abs_of_nonneg c0]
    have h8 : |t - (t - z₁) * (t - z₂) * (t - z₃)| ≤ 3 + 5 * 5 * 5 := by
      refine (abs_sub _ _).trans (add_le_add h6.le ?_)
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (h7 _ h1 (by linarith)) (h7 _ (by linarith) (by linarith))
        (abs_nonneg _) (by norm_num)) (h7 _ (by linarith) h4) (abs_nonneg _) (by norm_num)
    calc rootCut t * |t - (t - z₁) * (t - z₂) * (t - z₃)| ≤ 1 * (3 + 5 * 5 * 5) :=
          mul_le_mul c1 h8 (abs_nonneg _) zero_le_one
      _ = 128 := by norm_num

theorem IsRootTriple.isSaddleFunction (h : IsRootTriple z₁ z₂ z₃) :
    IsSaddleFunction (rootFn z₁ z₂ z₃) := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have key : ∀ q : ℂ × ℝ, |rootShift z₁ z₂ z₃ q.2 * (Real.exp 1 *
      (((1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000) ^ 2)⁻¹ *
        expNegInvGlue (1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000)))| < 1000 := fun q => by
    have h1 := h.abs_rootShift_le q.2
    have h2 := expNegInvGlue.inv_sq_mul_le (1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000)
    have h3 : 0 ≤ ((1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000) ^ 2)⁻¹ *
        expNegInvGlue (1 - (q.1.re ^ 2 + q.1.im ^ 2) / 1000) :=
      mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
    rw [abs_mul, abs_of_nonneg (mul_nonneg he0.le h3)]
    calc _ ≤ 128 * (Real.exp 1 * 2) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 he0.le) (mul_nonneg he0.le h3) (by norm_num)
      _ < 1000 := by linarith
  refine ⟨contDiff_rootFn, fun q hq => ?_, fun q hq => ?_, fun q hq h0 => ?_⟩
  · have h1 := abs_lt.1 (key q)
    rw [show (1 : ℂ) = ⟨1, 0⟩ from rfl, fderiv_rootFn]
    have h2 : 0 < q.1.re ^ 2 := by positivity
    nlinarith [mul_pos h2 (neg_lt_iff_pos_add.1 h1.1)]
  · have h1 := abs_lt.1 (key q)
    rw [show Complex.I = ⟨0, 1⟩ from rfl, fderiv_rootFn]
    have h2 : 0 < q.1.im ^ 2 := by positivity
    nlinarith [mul_pos h2 (sub_pos.2 h1.2)]
  · rw [rootFn_axis hq] at h0
    rw [show (0 : ℂ) = ⟨0, 0⟩ from rfl, fderiv_rootFn]
    simp only [hq, Complex.zero_re, Complex.zero_im, glue_axis]
    generalize q.2 = t at h0 ⊢
    have h1 := ((h.sign t).2.1 h0)
    obtain ⟨h2, h3, h4, h5⟩ := h
    have ht : t ^ 2 < 5 := by
      have : t = z₁ ∨ t = z₂ ∨ t = z₃ := by
        simpa [mul_eq_zero, sub_eq_zero, or_assoc] using h1
      rcases this with rfl | rfl | rfl <;> nlinarith
    have hd : HasDerivAt (rootShift z₁ z₂ z₃)
        (1 - ((t - z₂) * (t - z₃) + (t - z₁) * (t - z₃) + (t - z₁) * (t - z₂))) t := by
      have h6 := ((hasDerivAt_id t).sub ((((hasDerivAt_id t).sub_const z₁).mul
        ((hasDerivAt_id t).sub_const z₂)).mul ((hasDerivAt_id t).sub_const z₃)))
      refine (h6.congr_deriv (by simp; ring)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (f := fun r : ℝ => r ^ 2) (g := fun _ => 5) (by fun_prop)
        continuous_const).mem_nhds ht] with r hr
      rw [rootShift, rootCut_of_le (le_of_lt hr), one_mul]
      rfl
    rw [hd.deriv]
    have h7 : (t - z₂) * (t - z₃) + (t - z₁) * (t - z₃) + (t - z₁) * (t - z₂) ≠ 0 := by
      rcases mul_eq_zero.1 h1 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h1 | h1
        · rw [h1, zero_mul, zero_mul, add_zero, add_zero]
          exact mul_ne_zero (by linarith) (by linarith)
        · rw [h1, zero_mul, mul_zero, add_zero, zero_add]
          exact mul_ne_zero (by linarith) (by linarith)
      · rw [h1, mul_zero, mul_zero, zero_add, zero_add]
        exact mul_ne_zero (by linarith) (by linarith)
    intro h8
    exact h7 (by linear_combination h8)

/-- **Moving the crossings with the axis.** -/
theorem isotopicIn_rootFn {y₁ y₂ y₃ : ℝ} (hy : IsRootTriple y₁ y₂ y₃) (hz : IsRootTriple z₁ z₂ z₃) :
    IsotopicIn univ {q | rootFn y₁ y₂ y₃ q = 0} {q | rootFn z₁ z₂ z₃ q = 0} := by
  let w : ℝ → ℝ → ℝ → ℝ := fun y z s => (1 - s) * y + s * z
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, IsRootTriple (w y₁ z₁ s) (w y₂ z₂ s) (w y₃ z₃ s) := fun s hs => by
    have c : ∀ {a b c d : ℝ}, a < b → c < d → w a c s < w b d s := fun hab hcd => by
      rcases hs.1.eq_or_lt with rfl | h0
      · simpa [w] using hab
      · have h1 := mul_lt_mul_of_pos_left hcd h0
        have h2 := mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 hs.2)
        simp only [w]
        linarith
    have e : ∀ a : ℝ, w a a s = a := fun a => by simp only [w]; ring
    exact ⟨by rw [← e (-2)]; exact c hy.1 hz.1, c hy.2 hz.2, c hy.3 hz.3,
      by rw [← e 2]; exact c hy.4 hz.4⟩
  have key := isotopicIn_of_family (G := fun s => rootFn (w y₁ z₁ s) (w y₂ z₂ s) (w y₃ z₃ s)) ?_
    (fun s hs => (hw s hs).isSaddleFunction) (isCompact_closedBall (0 : ℂ × ℝ) 40)
    fun s _ q hq => ?_
  · simpa [w] using key
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.re := contDiff_re.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.im := contDiff_im.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => rootCut p.2.2 :=
      contDiff_rootCut.comp (contDiff_snd.comp contDiff_snd)
    simp only [rootFn, rootShift, w]
    fun_prop
  · by_cases h : q ∈ closedBall (0 : ℂ × ℝ) 40
    · exact Or.inl h
    · exact Or.inr fun r => by
        rw [rootFn_of_notMem h] at hq ⊢
        exact hq

/-- Numbers with the sign of a third one have equal signs. -/
theorem mul_nonneg_of_sign {a b c : ℝ} (ha : 0 ≤ a * c ∧ (a = 0 ↔ c = 0))
    (hb : 0 ≤ b * c ∧ (b = 0 ↔ c = 0)) : 0 ≤ a * b ∧ (a = 0 ↔ b = 0) := by
  refine ⟨?_, ha.2.trans hb.2.symm⟩
  rcases eq_or_ne c 0 with hc | hc
  · simp [ha.2.2 hc]
  · have h1 : 0 ≤ a * b * c ^ 2 := by nlinarith [mul_nonneg ha.1 hb.1]
    exact nonneg_of_mul_nonneg_left h1 (by positivity)

/-- A change of the coordinates that carries a saddle to the plane keeps isotopies. -/
theorem IsotopicIn.shear {X Y : Set (ℂ × ℝ)} (h : IsotopicIn univ X Y) (a : ℝ) :
    IsotopicIn univ (shear a ⁻¹' X) (EmbeddedLocal.shear a ⁻¹' Y) := by
  have key : ∀ X : Set (ℂ × ℝ), EmbeddedLocal.implant (EmbeddedLocal.shear (-a)) univ X =
      EmbeddedLocal.shear a ⁻¹' X := fun X => Set.ext fun q => by
    conv_lhs => rw [← shear_neg_shear a q]
    rw [mem_implant (isWindow_shear (-a)).injective]
    rfl
  rw [← key, ← key]
  exact h.implant (isWindow_shear (-a))

/-- The small handle crosses the axis in three points. -/
theorem exists_isotopicIn_handleFn : ∃ r, IsRootTriple (-r) 0 r ∧
    IsotopicIn univ {q | rootFn (-r) 0 r q = 0} {q | handleFn 1 1 (2 / 25) q = 0} := by
  have hlog : 0 < 1 + Real.log 2 := by linarith [Real.log_pos one_lt_two]
  set w := (1 + Real.log 2)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.2 hlog
  have hw1 : w < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.log_pos one_lt_two])
  have hE : 2 * Real.exp 1 * expNegInvGlue w = 1 := by
    rw [expNegInvGlue, if_neg hw0.not_ge, hw, inv_inv, neg_add, Real.exp_add, Real.exp_neg,
      Real.exp_neg, Real.exp_log two_pos]
    field_simp
  set r := √(1 - w) with hr
  have hr2 : r ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr1 : r < 2 := by nlinarith
  have ht : IsRootTriple (-r) 0 r := ⟨by linarith, by linarith, hr0, hr1⟩
  refine ⟨r, ht, isotopicIn_of_isSaddleFunction ht.isSaddleFunction
    (isSaddleFunction_handleFn one_pos (by norm_num) (by norm_num))
    (isCompact_closedBall (0 : ℂ × ℝ) 40) fun q hq => ?_⟩
  rcases hq with hq | hq
  · have h1 : 1 - (1 * q.2) ^ 2 - 2 / 25 * (q.1.re ^ 2 + q.1.im ^ 2) ≤ 0 := by
      have h1 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or, not_le, not_le,
        Real.norm_eq_abs] at hq
      rcases hq with h | h
      · nlinarith [sq_nonneg q.2]
      · nlinarith [sq_abs q.2, sq_nonneg q.1.re, sq_nonneg q.1.im]
    rw [rootFn_of_notMem hq, handleFn_of_nonpos h1, one_mul]
    exact ⟨mul_self_nonneg _, Iff.rfl⟩
  · rw [rootFn_axis hq]
    refine mul_nonneg_of_sign (ht.sign q.2) ?_
    have h1 : handleFn 1 1 (2 / 25) q =
        q.2 * (1 - 2 * Real.exp 1 * expNegInvGlue (1 - q.2 ^ 2)) := by
      simp [handleFn, hq]
      ring
    rw [h1]
    generalize q.2 = t
    have he := Real.exp_pos 1
    have h2 : (t - -r) * (t - 0) * (t - r) = t * (t ^ 2 - r ^ 2) := by ring
    rw [h2]
    have h3 : 0 < (t ^ 2 - r ^ 2) * (1 - 2 * Real.exp 1 * expNegInvGlue (1 - t ^ 2)) ∨
        t ^ 2 - r ^ 2 = 0 ∧ 1 - 2 * Real.exp 1 * expNegInvGlue (1 - t ^ 2) = 0 := by
      rcases lt_trichotomy (t ^ 2) (r ^ 2) with h | h | h
      · have h4 := expNegInvGlue_lt_of_pos_of_lt hw0 (show w < 1 - t ^ 2 by linarith)
        exact Or.inl (mul_pos_of_neg_of_neg (by linarith) (by nlinarith))
      · have h4 : 1 - t ^ 2 = w := by linarith
        exact Or.inr ⟨by linarith, by rw [h4]; linarith⟩
      · have h4 : expNegInvGlue (1 - t ^ 2) < expNegInvGlue w := by
          rcases le_or_gt (1 - t ^ 2) 0 with h5 | h5
          · rw [expNegInvGlue.zero_of_nonpos h5]
            exact expNegInvGlue.pos_of_pos hw0
          · exact expNegInvGlue_lt_of_pos_of_lt h5 (by linarith)
        exact Or.inl (mul_pos (by linarith) (by nlinarith))
    rcases h3 with h3 | ⟨h3, h4⟩
    · have h4 := left_ne_zero_of_mul h3.ne'
      have h5 := right_ne_zero_of_mul h3.ne'
      exact ⟨by nlinarith [mul_nonneg (sq_nonneg t) h3.le], by simp [h4, h5]⟩
    · simp [h3, h4]

/-- A surface in the form of a saddle with a handle is the small handle. -/
theorem IsRootTriple.isotopicIn_handle (h : IsRootTriple z₁ z₂ z₃) :
    IsotopicIn univ {q | rootFn z₁ z₂ z₃ (shear 1 q) = 0} handle := by
  obtain ⟨r, hr, hrh⟩ := exists_isotopicIn_handleFn
  refine (((isotopicIn_rootFn h hr).trans hrh).shear 1).trans ?_
  -- a change of the scale
  set α : ℝ := √(2 / 25) with hα
  have hα2 : α ^ 2 = 2 / 25 := Real.sq_sqrt (by norm_num)
  have hα0 : α ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have he : IsWindow univ (id ∘ fun q : ℂ × ℝ => (α⁻¹ • q.1, 25 * q.2)) :=
    isWindow_id.comp_of_inverse (g := fun q : ℂ × ℝ => (α • q.1, 25⁻¹ * q.2)) (by fun_prop)
      (by fun_prop) (fun q => by simp [hα0]) (fun q => by simp [hα0])
  have key := isPlaneModel_handle.isotopicIn_implant_of_mem (U := {q : ℂ × ℝ | q.2 = 0}) he
    isWindow_id (fun q => by simp) (fun q => Iff.rfl) ⟨0, by simp⟩
  have h1 : implant id {q : ℂ × ℝ | q.2 = 0} handle = handle :=
    Set.ext fun q => mem_implant injective_id
  rw [h1] at key
  convert! key using 1
  ext q
  have h2 : (id ∘ fun q : ℂ × ℝ => (α⁻¹ • q.1, 25 * q.2)) (α • q.1, 25⁻¹ * q.2) = q := by
    simp [hα0]
  conv_rhs => rw [← h2]
  rw [mem_implant he.injective]
  have h3 : shear (1 / 2) (α • q.1, 25⁻¹ * q.2) = (α • q.1, 25⁻¹ * (shear 1 q).2) := by
    refine Prod.ext rfl ?_
    simp only [shear, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_pow, hα2]
    ring
  have h4 : handleFn (1 / 2) 25 1 (shear (1 / 2) (α • q.1, 25⁻¹ * q.2)) =
      25⁻¹ * handleFn 1 1 (2 / 25) (shear 1 q) := by
    rw [h3]
    simp only [handleFn, shear, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_pow, hα2]
    ring_nf
  rw [handle, mem_ofPred_eq, h4]
  simp

end RefinedNotions.EmbeddedLocal
