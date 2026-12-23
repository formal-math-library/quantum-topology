/-
An arch on a plane is a small handle.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.RootFunction
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeTheory

/-!
# Arches

Above the plane at height `0` a parabola leaves the plane and comes back.  The plane with a round
tube about this arc is isotopic to the plane with a small handle.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_arch`: the isotopy.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-! ### The function of the arch -/

/-- The height of the arch over the saddle. -/
def archHeight (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then 4 * p.2 * expNegInvGlue (1 - 16 * (p.1 ^ 2 + Real.log p.2 ^ 2)) else 0

/-- The zero set of this function is the saddle `t = y ^ 2 - x ^ 2` with a round tube about the line
`x = 0`, `t = 1`. -/
def archFn (q : ℂ × ℝ) : ℝ :=
  q.2 + (q.1.re ^ 2 - q.1.im ^ 2) - archHeight (q.1.re, q.2 + q.1.re ^ 2)

/-- The arch is close to the line. -/
theorem archHeight_eq_zero {p : ℝ × ℝ} (h : p.2 < 3 / 4) : archHeight p = 0 := by
  rw [archHeight]
  split_ifs with h0
  · have h1 : Real.log p.2 < -1 / 4 := by
      have := Real.log_le_sub_one_of_pos h0
      linarith
    rw [expNegInvGlue.zero_of_nonpos (by nlinarith [sq_nonneg p.1]), mul_zero]
  · rfl

/-- The derivatives of the height. -/
theorem hasFDerivAt_archHeight {p : ℝ × ℝ} (h : 0 < p.2) :
    ContDiffAt ℝ ∞ archHeight p ∧ ∀ v, fderiv ℝ archHeight p v =
      4 * v.2 * expNegInvGlue (1 - 16 * (p.1 ^ 2 + Real.log p.2 ^ 2)) -
      128 * (p.2 * p.1 * v.1 + Real.log p.2 * v.2) *
        (((1 - 16 * (p.1 ^ 2 + Real.log p.2 ^ 2)) ^ 2)⁻¹ *
          expNegInvGlue (1 - 16 * (p.1 ^ 2 + Real.log p.2 ^ 2))) := by
  have h0 : ∀ᶠ r : ℝ × ℝ in 𝓝 p, 0 < r.2 := (isOpen_lt continuous_const continuous_snd).mem_nhds h
  have hc : ContDiffAt ℝ ∞ archHeight p := by
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => Real.log r.2) p := contDiffAt_snd.log h.ne'
    have h2 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => 4 * r.2 *
        expNegInvGlue (1 - 16 * (r.1 ^ 2 + Real.log r.2 ^ 2))) p := by fun_prop
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h0] with r hr
    rw [archHeight, if_pos hr]
  refine ⟨hc, fun v => fderiv_eq_of_line (hc.differentiableAt (by simp)) ?_⟩
  have hx := hasDerivAt_affine p.1 v.1
  have ht := hasDerivAt_affine p.2 v.2
  have hl := ht.log (by simpa using h.ne')
  have hA := ((((hx.pow 2).add (hl.pow 2)).const_mul 16).const_sub 1)
  have hE := HasDerivAt.comp (h₂ := expNegInvGlue) (0 : ℝ) (expNegInvGlue.hasDerivAt _) hA
  refine (((ht.const_mul 4).mul hE).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp
    field_simp
    ring
  · have h1 : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
      have : Continuous fun s : ℝ => p + s • v := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h1.eventually h0] with s hs
    rw [archHeight, if_pos hs]
    simp

theorem contDiff_archHeight : ContDiff ℝ ∞ archHeight := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge 0 p.2 with h | h
  · exact (hasFDerivAt_archHeight h).1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (f := fun p : ℝ × ℝ => p.2) (g := fun _ => 3 / 4) continuous_snd
      continuous_const).mem_nhds (show p.2 < 3 / 4 by linarith)] with r hr
    exact archHeight_eq_zero hr

theorem contDiff_archFn : ContDiff ℝ ∞ archFn := by
  have h1 := contDiff_re
  have h2 := contDiff_im
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ => archHeight (q.1.re, q.2 + q.1.re ^ 2) :=
    contDiff_archHeight.comp (h1.prodMk (contDiff_snd.add (h1.pow 2)))
  unfold archFn
  fun_prop

theorem fderiv_archFn (q : ℂ × ℝ) (u v w : ℝ) :
    fderiv ℝ archFn q (⟨u, v⟩, w) = w + 2 * (q.1.re * u - q.1.im * v) -
      fderiv ℝ archHeight (q.1.re, q.2 + q.1.re ^ 2) (u, w + 2 * q.1.re * u) := by
  refine fderiv_eq_of_line (contDiff_archFn.differentiable (by simp) q) ?_
  have hx := hasDerivAt_affine q.1.re u
  have hy := hasDerivAt_affine q.1.im v
  have ht := hasDerivAt_affine q.2 w
  have hH : HasFDerivAt archHeight (fderiv ℝ archHeight (q.1.re, q.2 + q.1.re ^ 2))
      (q.1.re + 0 * u, q.2 + 0 * w + (q.1.re + 0 * u) ^ 2) := by
    simpa using
      (contDiff_archHeight.differentiable (by simp) (q.1.re, q.2 + q.1.re ^ 2)).hasFDerivAt
  have hT := hH.comp_hasDerivAt (0 : ℝ) (hx.prodMk (ht.add (hx.pow 2)))
  refine (((ht.add ((hx.pow 2).sub (hy.pow 2))).sub hT).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  · simp
    ring
  · simp [archFn]

/-- Near the line the height of the saddle and its logarithm are under control. -/
theorem log_bound {x T : ℝ} (hT : 0 < T)
    (h : 0 < expNegInvGlue (1 - 16 * (x ^ 2 + Real.log T ^ 2))) :
    1 / 4 < T + 2 * Real.log T ∧ expNegInvGlue (1 - 16 * (x ^ 2 + Real.log T ^ 2)) ≤
      ((1 - 16 * (x ^ 2 + Real.log T ^ 2)) ^ 2)⁻¹ *
        expNegInvGlue (1 - 16 * (x ^ 2 + Real.log T ^ 2)) := by
  have hw : 0 < 1 - 16 * (x ^ 2 + Real.log T ^ 2) := by
    by_contra h3
    exact h.ne' (expNegInvGlue.zero_of_nonpos (not_lt.1 h3))
  have h1 : -(1 / 4) < Real.log T := by nlinarith [sq_nonneg x]
  have h2 := Real.log_le_sub_one_of_pos hT
  refine ⟨by linarith, le_mul_of_one_le_left h.le ?_⟩
  refine (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hw.le ?_)
  nlinarith [sq_nonneg x, sq_nonneg (Real.log T)]

theorem isSaddleFunction_archFn : IsSaddleFunction archFn := by
  have h0 : ∀ p : ℝ × ℝ, p.2 ≤ 0 → fderiv ℝ archHeight p = 0 := fun p hp => by
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans (fderiv_const_apply (0 : ℝ))
    filter_upwards [(isOpen_lt (f := fun p : ℝ × ℝ => p.2) (g := fun _ => 3 / 4) continuous_snd
      continuous_const).mem_nhds (show p.2 < 3 / 4 by linarith)] with r hr
    exact archHeight_eq_zero hr
  refine ⟨contDiff_archFn, fun q hq => ?_, fun q hq => ?_, fun q hq hq0 => ?_⟩
  · rw [show (1 : ℂ) = ⟨1, 0⟩ from rfl, fderiv_archFn]
    have h2 : 0 < q.1.re ^ 2 := by positivity
    rcases le_or_gt (q.2 + q.1.re ^ 2) 0 with hT | hT
    · rw [h0 _ hT]
      simp
      nlinarith
    · rw [(hasFDerivAt_archHeight hT).2]
      have h3 := log_bound (x := q.1.re) hT
      simp only at h3 ⊢
      generalize q.2 + q.1.re ^ 2 = T at hT h3 ⊢
      have h4 := expNegInvGlue.nonneg (1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2))
      have h5 : expNegInvGlue (1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2)) = 0 →
          ((1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2)) ^ 2)⁻¹ *
            expNegInvGlue (1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2)) = 0 := fun h => by
        rw [h, mul_zero]
      generalize ((1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2)) ^ 2)⁻¹ *
        expNegInvGlue (1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2)) = D at h3 h5 ⊢
      generalize expNegInvGlue (1 - 16 * (q.1.re ^ 2 + Real.log T ^ 2)) = E at h3 h4 h5 ⊢
      have h6 : 0 < 1 - 4 * E + 64 * ((T + 2 * Real.log T) * D) := by
        rcases h4.eq_or_lt with h | h
        · rw [h5 h.symm, ← h]
          norm_num
        · obtain ⟨h7, h8⟩ := h3 h
          nlinarith [mul_le_mul h7.le h8 h.le (by linarith)]
      linarith [mul_pos h2 h6]
  · rw [show Complex.I = ⟨0, 1⟩ from rfl, fderiv_archFn]
    have h2 : 0 < q.1.im ^ 2 := by positivity
    have h3 : ((0 : ℝ), (0 : ℝ) + 2 * q.1.re * 0) = 0 := by simp
    rw [h3, map_zero]
    nlinarith
  · rw [show (0 : ℂ) = ⟨0, 0⟩ from rfl, fderiv_archFn]
    simp only [archFn, hq, Complex.zero_re, Complex.zero_im] at hq0 ⊢
    have h1 : q.2 + 0 ^ 2 = q.2 := by ring
    rw [h1] at hq0 ⊢
    generalize q.2 = t at hq0 ⊢
    rcases le_or_gt t 0 with ht | ht
    · rw [h0 _ ht]
      simp
    · rw [(hasFDerivAt_archHeight ht).2]
      rw [archHeight, if_pos ht] at hq0
      simp only at hq0 ⊢
      set w := 1 - 16 * (0 ^ 2 + Real.log t ^ 2) with hw
      have h2 : 4 * expNegInvGlue w = 1 := by
        have : t * (1 - 4 * expNegInvGlue w) = 0 := by linear_combination hq0
        linarith [(mul_eq_zero.1 this).resolve_left ht.ne']
      have h3 : Real.log t ≠ 0 := fun h => by
        have h4 : w = 1 := by rw [hw, h]; norm_num
        rw [h4, expNegInvGlue, if_neg (by norm_num), inv_one, Real.exp_neg] at h2
        have h5 := Real.exp_one_lt_d9
        have h6 := Real.exp_pos 1
        field_simp at h2
        linarith
      have h4 : 0 < expNegInvGlue w := by linarith
      have h5 : 0 < w := by
        by_contra h6
        exact h4.ne' (expNegInvGlue.zero_of_nonpos (not_lt.1 h6))
      have h6 : 128 * Real.log t * ((w ^ 2)⁻¹ * expNegInvGlue w) ≠ 0 := by positivity
      intro h7
      exact h6 (by linear_combination h7 + h2)

theorem archHeight_nonneg (p : ℝ × ℝ) : 0 ≤ archHeight p := by
  rw [archHeight]
  split_ifs with h
  · exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
  · exact le_rfl

/-- Far out there is no arch. -/
theorem sign_archFn {q : ℂ × ℝ} (hq : q ∉ closedBall (0 : ℂ × ℝ) 40) :
    0 ≤ archFn q * (q.2 + (q.1.re ^ 2 - q.1.im ^ 2)) ∧
      (archFn q = 0 ↔ q.2 + (q.1.re ^ 2 - q.1.im ^ 2) = 0) := by
  rw [archFn]
  rcases (archHeight_nonneg (q.1.re, q.2 + q.1.re ^ 2)).eq_or_lt with h | h
  · rw [← h, sub_zero]
    exact ⟨mul_self_nonneg _, Iff.rfl⟩
  · have h1 : q.2 + (q.1.re ^ 2 - q.1.im ^ 2) < 0 := by
      have h2 : 0 < q.2 + q.1.re ^ 2 := by
        by_contra h3
        rw [archHeight, if_neg h3] at h
        exact lt_irrefl _ h
      rw [archHeight, if_pos h2] at h
      have h3 : 0 < 1 - 16 * (q.1.re ^ 2 + Real.log (q.2 + q.1.re ^ 2) ^ 2) := by
        by_contra h3
        simp [expNegInvGlue.zero_of_nonpos (not_lt.1 h3)] at h
      have h4 : Real.log (q.2 + q.1.re ^ 2) < Real.log 2 := by
        have := Real.log_two_gt_d9
        nlinarith [sq_nonneg q.1.re]
      have h5 := (Real.log_lt_log_iff h2 two_pos).1 h4
      have h6 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have h7 : q.1.re ^ 2 < 1 := by nlinarith [sq_nonneg (Real.log (q.2 + q.1.re ^ 2))]
      rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or, not_le, not_le,
        Real.norm_eq_abs] at hq
      rcases hq with h8 | h8
      · nlinarith
      · rcases lt_abs.1 h8 with h9 | h9 <;> linarith [sq_nonneg q.1.re]
    exact ⟨(mul_pos_of_neg_of_neg (by linarith) h1).le, iff_of_false (by linarith) h1.ne⟩

/-- The arch crosses the axis in three points. -/
theorem exists_isotopicIn_archFn : ∃ z₁ z₂, IsRootTriple 0 z₁ z₂ ∧
    IsotopicIn univ {q | archFn q = 0} {q | rootFn 0 z₁ z₂ q = 0} := by
  have hlog : 1 < Real.log 4 := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  set w := (Real.log 4)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.2 (by linarith)
  have hw1 : w < 1 := inv_lt_one_of_one_lt₀ hlog
  have hE : 4 * expNegInvGlue w = 1 := by
    rw [expNegInvGlue, if_neg hw0.not_ge, hw, inv_inv, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  set k := √(1 - w) / 4 with hk
  have hk2 : 16 * k ^ 2 = 1 - w := by
    rw [hk, div_pow, Real.sq_sqrt (by linarith)]
    ring
  have hk0 : 0 < k := div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)
  have hk1 : k < Real.log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  have ht : IsRootTriple 0 (Real.exp (-k)) (Real.exp k) := ⟨by norm_num, Real.exp_pos _,
    Real.exp_lt_exp.2 (by linarith), (Real.lt_log_iff_exp_lt two_pos).1 hk1⟩
  refine ⟨_, _, ht, isotopicIn_of_isSaddleFunction isSaddleFunction_archFn ht.isSaddleFunction
    (isCompact_closedBall (0 : ℂ × ℝ) 40) fun q hq => ?_⟩
  rcases hq with hq | hq
  · rw [rootFn_of_notMem hq]
    exact sign_archFn hq
  · rw [rootFn_axis hq]
    refine mul_nonneg_of_sign ?_ (ht.sign q.2)
    have h1 : archFn q = q.2 - archHeight (0, q.2) := by simp [archFn, hq]
    rw [h1]
    generalize q.2 = t
    rcases le_or_gt t 0 with h0 | h0
    · rw [archHeight, if_neg h0.not_gt]
      simp only [sub_zero]
      have h2 : 0 < (t - Real.exp (-k)) * (t - Real.exp k) := mul_pos_of_neg_of_neg
        (by linarith [Real.exp_pos (-k)]) (by linarith [Real.exp_pos k])
      refine ⟨by nlinarith [mul_nonneg (mul_self_nonneg t) h2.le], ?_⟩
      rw [mul_assoc, mul_eq_zero, or_iff_left h2.ne']
    · rw [archHeight, if_pos h0]
      have h2 : 0 < (t - Real.exp (-k)) * (t - Real.exp k) *
          (1 - 4 * expNegInvGlue (1 - 16 * (0 ^ 2 + Real.log t ^ 2))) ∨
          (t - Real.exp (-k)) * (t - Real.exp k) = 0 ∧
            1 - 4 * expNegInvGlue (1 - 16 * (0 ^ 2 + Real.log t ^ 2)) = 0 := by
        rcases lt_trichotomy (Real.log t ^ 2) (k ^ 2) with h | h | h
        · have h3 := abs_lt.1 (abs_lt_of_sq_lt_sq h hk0.le)
          have h4 := (Real.lt_log_iff_exp_lt h0).1 h3.1
          have h5 := (Real.log_lt_iff_lt_exp h0).1 h3.2
          have h6 := expNegInvGlue_lt_of_pos_of_lt hw0
            (show w < 1 - 16 * (0 ^ 2 + Real.log t ^ 2) by linarith)
          exact Or.inl (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
            (by linarith))
        · have h4 : 1 - 16 * (0 ^ 2 + Real.log t ^ 2) = w := by linarith
          refine Or.inr ⟨?_, by rw [h4]; linarith⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h5 | h5
          · rw [← h5, Real.exp_log h0, sub_self, mul_zero]
          · rw [← h5, Real.exp_log h0, sub_self, zero_mul]
        · have h4 : expNegInvGlue (1 - 16 * (0 ^ 2 + Real.log t ^ 2)) < expNegInvGlue w := by
            rcases le_or_gt (1 - 16 * (0 ^ 2 + Real.log t ^ 2)) 0 with h5 | h5
            · rw [expNegInvGlue.zero_of_nonpos h5]
              exact expNegInvGlue.pos_of_pos hw0
            · exact expNegInvGlue_lt_of_pos_of_lt h5 (by linarith)
          refine Or.inl (mul_pos ?_ (by linarith))
          have h5 := Real.exp_lt_exp.2 (show -k < k by linarith)
          rcases lt_abs.1 (show k < |Real.log t| from
            lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rwa [sq_abs])) with h6 | h6
          · have h7 := (Real.lt_log_iff_exp_lt h0).1 h6
            exact mul_pos (by linarith) (by linarith)
          · have h7 := (Real.log_lt_iff_lt_exp h0).1 (show Real.log t < -k by linarith)
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have h3 : t - 4 * t * expNegInvGlue (1 - 16 * (0 ^ 2 + Real.log t ^ 2)) =
          t * (1 - 4 * expNegInvGlue (1 - 16 * (0 ^ 2 + Real.log t ^ 2))) := by ring
      simp only [h3, sub_zero]
      rcases h2 with h2 | ⟨h2, h4⟩
      · refine ⟨by nlinarith [mul_pos (mul_pos h0 h0) h2], iff_of_false
          (mul_ne_zero h0.ne' (right_ne_zero_of_mul h2.ne')) ?_⟩
        rw [mul_assoc]
        exact mul_ne_zero h0.ne' (left_ne_zero_of_mul h2.ne')
      · have h5 : t * (t - Real.exp (-k)) * (t - Real.exp k) = 0 := by rw [mul_assoc, h2, mul_zero]
        simp only [h4, h5, mul_zero, le_refl, and_self]

/-! ### The window of the arch -/

/-- A window in which the plane at height `0` is the two planes `re z = 1` and `re z = 2`, and the
axis is a parabola. -/
def archWindow (q : ℂ × ℝ) : ℂ × ℝ :=
  (⟨q.1.im / 4, (2 * q.1.re - 3) * Real.exp (q.2 / 8)⟩,
    Real.exp (q.2 / 4) * (1 - (2 * q.1.re - 3) ^ 2))

/-- The height over the saddle. -/
theorem archWindow_height (q : ℂ × ℝ) :
    (archWindow q).2 + (archWindow q).1.im ^ 2 = Real.exp (q.2 / 4) := by
  have h : Real.exp (q.2 / 8) ^ 2 = Real.exp (q.2 / 4) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  simp only [archWindow, mul_pow, h]
  ring

/-- The inverse of the window. -/
def archInverse (p : ℂ × ℝ) : ℂ × ℝ :=
  (⟨(p.1.im * Real.exp (-(Real.log (p.2 + p.1.im ^ 2) / 2)) + 3) / 2, 4 * p.1.re⟩,
    4 * Real.log (p.2 + p.1.im ^ 2))

theorem archInverse_archWindow (q : ℂ × ℝ) : archInverse (archWindow q) = q := by
  have h : Real.exp (q.2 / 8) * Real.exp (-(q.2 / 4 / 2)) = 1 := by
    rw [← Real.exp_add, show q.2 / 8 + -(q.2 / 4 / 2) = 0 by ring, Real.exp_zero]
  rw [archInverse, archWindow_height, Real.log_exp]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [archWindow, mul_assoc, h]
    ring
  · simp only [archWindow]
    ring
  · ring

theorem archWindow_archInverse {p : ℂ × ℝ} (h : 0 < p.2 + p.1.im ^ 2) :
    archWindow (archInverse p) = p := by
  set l := Real.log (p.2 + p.1.im ^ 2) with hl
  have h1 : Real.exp (-(l / 2)) * Real.exp (4 * l / 8) = 1 := by
    rw [← Real.exp_add, show -(l / 2) + 4 * l / 8 = 0 by ring, Real.exp_zero]
  have h2 : Real.exp (4 * l / 4) = p.2 + p.1.im ^ 2 := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), hl, Real.exp_log h]
  have h3 : (p.2 + p.1.im ^ 2) * Real.exp (-(l / 2)) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← h2, ← Real.exp_add]
    ring_nf
    simp
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [archWindow, archInverse]
    ring
  · simp only [archWindow, archInverse, ← hl]
    linear_combination p.1.im * h1
  · simp only [archWindow, archInverse, ← hl, h2]
    linear_combination -p.1.im ^ 2 * h3

theorem isWindow_archWindow : IsWindow univ archWindow := by
  have h1 := contDiff_re
  have h2 := contDiff_im
  have hc : ContDiff ℝ ∞ archWindow := by
    refine (Complex.equivRealProdCLM.symm.contDiff.comp (f := fun q : ℂ × ℝ =>
      (q.1.im / 4, (2 * q.1.re - 3) * Real.exp (q.2 / 8))) ?_).prodMk ?_ <;> fun_prop
  have hinj : Injective archWindow := LeftInverse.injective archInverse_archWindow
  refine ⟨hc, hinj, fun q => ?_, subset_univ _⟩
  have h3 : DifferentiableAt ℝ archInverse (archWindow q) := by
    have h4 : (archWindow q).2 + (archWindow q).1.im ^ 2 ≠ 0 := by
      rw [archWindow_height]
      exact (Real.exp_pos _).ne'
    have h5 : DifferentiableAt ℝ (fun p : ℂ × ℝ => p.1.im) (archWindow q) :=
      h2.differentiable (by simp) _
    have h6 : DifferentiableAt ℝ (fun p : ℂ × ℝ => p.1.re) (archWindow q) :=
      h1.differentiable (by simp) _
    have h7 : DifferentiableAt ℝ (fun p : ℂ × ℝ => Real.log (p.2 + p.1.im ^ 2)) (archWindow q) :=
      (differentiableAt_snd.add (h5.pow 2)).log h4
    refine (Complex.equivRealProdCLM.symm.differentiableAt.comp (archWindow q)
      (f := fun p : ℂ × ℝ => ((p.1.im * Real.exp (-(Real.log (p.2 + p.1.im ^ 2) / 2)) + 3) / 2,
        4 * p.1.re)) ?_).prodMk ?_ <;> fun_prop
  have h4 : (fderiv ℝ archInverse (archWindow q)).comp (fderiv ℝ archWindow q) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp q h3 (hc.differentiable (by simp) q),
      show archInverse ∘ archWindow = id from funext archInverse_archWindow, fderiv_id]
  have h5 : Injective (fderiv ℝ archWindow q) :=
    LeftInverse.injective (g := fderiv ℝ archInverse (archWindow q)) fun v =>
      DFunLike.congr_fun h4 v
  exact ⟨h5, LinearMap.injective_iff_surjective.1 h5⟩

/-! ### The profile of the tube -/

/-- The profiles between that of the tube and the glue function are steep at the height `1 / 4`. -/
theorem exists_hasDerivAt_profile {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ρ : ℝ) : ∃ d, HasDerivAt
    (fun x => (1 - s) * (handleCut x / 2) + s * expNegInvGlue (1 - x)) d ρ ∧
      ((1 - s) * (handleCut ρ / 2) + s * expNegInvGlue (1 - ρ) = 1 / 4 → d ≠ 0) := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul 2).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * ρ - 1))
      (2 * ρ - 1) := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h3 := (((h2.comp ρ h1).const_sub 1).div_const 2).const_mul (1 - s)
  have h4 := ((expNegInvGlue.hasDerivAt (1 - ρ)).comp ρ ((hasDerivAt_id ρ).const_sub 1)).const_mul s
  refine ⟨_, h3.add h4, fun h => ?_⟩
  have h5 : 0 ≤ deriv Real.smoothTransition (2 * ρ - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rcases hs.1.eq_or_lt with rfl | h7
  · rw [handleCut] at h
    have h8 : 2 * ρ - 1 = 1 / 2 := Real.smoothTransition_eq_half_iff.1 (by linarith)
    rw [h8, Real.smoothTransition_hasDerivAt_half.deriv]
    norm_num
  · have h8 : 0 < 1 - ρ := by
      by_contra h8
      rw [handleCut_of_ge (by linarith), expNegInvGlue.zero_of_nonpos (not_lt.1 h8)] at h
      norm_num at h
    have h6 : 0 < ((1 - ρ) ^ 2)⁻¹ * expNegInvGlue (1 - ρ) :=
      mul_pos (by positivity) (expNegInvGlue.pos_of_pos h8)
    nlinarith [mul_pos h7 h6, mul_nonneg (sub_nonneg.2 hs.2) h5]

/-- The profile of the tube does not matter. -/
theorem isotopicIn_tube : IsotopicIn univ tube
    {q | (q.1.re - 1) * (q.1.re - 2) + expNegInvGlue (1 - (q.1.im ^ 2 + q.2 ^ 2)) = 0} := by
  set G : ℝ → ℂ × ℝ → ℝ := fun s q => (q.1.re - 1) * (q.1.re - 2) +
    ((1 - s) * (handleCut (q.1.im ^ 2 + q.2 ^ 2) / 2) +
      s * expNegInvGlue (1 - (q.1.im ^ 2 + q.2 ^ 2))) with hGdef
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => G p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.re := contDiff_re.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.im := contDiff_im.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1.im ^ 2 + p.2.2 ^ 2 := by fun_prop
    have h4 := contDiff_handleCut.comp h3
    have h5 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => expNegInvGlue (1 - (p.2.1.im ^ 2 + p.2.2 ^ 2)) :=
      expNegInvGlue.contDiff.comp (contDiff_const.sub h3)
    exact ((h1.sub contDiff_const).mul (h1.sub contDiff_const)).add
      (((contDiff_const.sub contDiff_fst).mul (h4.div_const 2)).add (contDiff_fst.mul h5))
  have key : IsotopicIn univ {q | G 0 q = 0} {q | G 1 q = 0} :=
    FurtherNotions.exists_isSupportedFamily_of_regular hG isOpen_univ
      (isCompact_closedBall (0 : ℂ × ℝ) 3) (subset_univ _) (fun s hs q hq => ?_)
      fun s hs q _ hq h0 => ?_
  · simpa [hGdef, tube] using key
  · rcases le_or_gt 1 (q.1.im ^ 2 + q.2 ^ 2) with h | h
    · refine Or.inr fun r => ?_
      have h1 : expNegInvGlue (1 - (q.1.im ^ 2 + q.2 ^ 2)) = 0 :=
        expNegInvGlue.zero_of_nonpos (by linarith)
      simpa only [hGdef, handleCut_of_ge h, h1, zero_div, mul_zero, add_zero] using hq
    · refine Or.inl ?_
      have h1 : (q.1.re - 1) * (q.1.re - 2) ≤ 0 := by
        have h2 := mul_nonneg (sub_nonneg.2 hs.2)
          (div_nonneg (handleCut_nonneg (q.1.im ^ 2 + q.2 ^ 2)) two_pos.le)
        have h3 := mul_nonneg hs.1 (expNegInvGlue.nonneg (1 - (q.1.im ^ 2 + q.2 ^ 2)))
        simp only [hGdef] at hq
        linarith
      have h4 : 1 ≤ q.1.re := by nlinarith
      have h5 : q.1.re ≤ 2 := by nlinarith
      have h6 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs]
      exact ⟨by nlinarith [norm_nonneg q.1, sq_nonneg q.2],
        abs_le.2 ⟨by nlinarith [sq_nonneg q.1.im], by nlinarith [sq_nonneg q.1.im]⟩⟩
  · obtain ⟨d, hd, hd0⟩ := exists_hasDerivAt_profile hs (q.1.im ^ 2 + q.2 ^ 2)
    have h1 : ∀ u v w : ℝ, (2 * q.1.re - 3) * u + d * (2 * (q.1.im * v + q.2 * w)) = 0 :=
      fun u v w => by
        have h2 : fderiv ℝ (G s) q (⟨u, v⟩, w) = 0 := by rw [h0]; rfl
        rw [← h2, eq_comm]
        refine fderiv_eq_of_line ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) q) ?_
        have hx := hasDerivAt_affine q.1.re u
        have hρ := ((hasDerivAt_affine q.1.im v).pow 2).add ((hasDerivAt_affine q.2 w).pow 2)
        have hc := HasDerivAt.comp_of_eq (0 : ℝ) hd hρ (by simp)
        refine ((((hx.sub_const 1).mul (hx.sub_const 2)).add hc).congr_deriv
          ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
        · simp
          ring
        · simp [hGdef]
    have h2 : (1 - s) * (handleCut (q.1.im ^ 2 + q.2 ^ 2) / 2) +
        s * expNegInvGlue (1 - (q.1.im ^ 2 + q.2 ^ 2)) = 1 / 4 := by
      simp only [hGdef] at hq
      linear_combination hq - (2 * q.1.re - 3) / 4 * h1 1 0 0
    have h3 : q.1.im ^ 2 + q.2 ^ 2 = 0 :=
      (mul_eq_zero.1 (show d * (q.1.im ^ 2 + q.2 ^ 2) = 0 by
        linear_combination h1 0 q.1.im q.2 / 2)).resolve_left (hd0 h2)
    have h4 := Real.exp_one_lt_d9
    have h5 : 1 / 4 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
    rw [h3, handleCut_of_le (by norm_num), sub_zero, expNegInvGlue, if_neg (by norm_num),
      inv_one] at h2
    nlinarith [mul_nonneg hs.1 (sub_pos.2 h5).le, hs.2]

/-! ### The arch -/

/-- The window carries the tube to the arch. -/
theorem mem_implant_archWindow (p : ℂ × ℝ) : p ∈ implant archWindow {q | q.2 = 0}
    {q | (q.1.re - 1) * (q.1.re - 2) + expNegInvGlue (1 - (q.1.im ^ 2 + q.2 ^ 2)) = 0} ↔
      archFn (shear 1 p) = 0 := by
  have h1 : archFn (shear 1 p) = p.2 - archHeight (p.1.re, p.2 + p.1.im ^ 2) := by
    simp only [archFn, shear]
    ring_nf
  rw [h1, archHeight]
  by_cases h : 0 < p.2 + p.1.im ^ 2
  · obtain ⟨q, rfl⟩ : ∃ q, archWindow q = p := ⟨_, archWindow_archInverse h⟩
    have h2 : Real.exp (q.2 / 4) ≠ 0 := (Real.exp_pos _).ne'
    rw [mem_implant isWindow_archWindow.injective, archWindow_height, if_pos (Real.exp_pos _),
      Real.log_exp, mem_ofPred_eq, sub_eq_zero]
    simp only [archWindow]
    rw [show 1 - 16 * ((q.1.im / 4) ^ 2 + (q.2 / 4) ^ 2) = 1 - (q.1.im ^ 2 + q.2 ^ 2) by ring,
      mul_comm 4, mul_assoc, mul_right_inj' h2]
    constructor <;> intro h3
    · linear_combination (-4) * h3
    · linear_combination (-1 / 4) * h3
  · rw [if_neg h, sub_zero, mem_implant_of_notMem]
    · rfl
    · rintro ⟨q, rfl⟩
      exact h (archWindow_height q ▸ Real.exp_pos _)

/-- **An arch is a handle.**  In a window the axis is a parabola that leaves the plane at height `0`
and comes back to it.  The plane with a tube about this arc is isotopic to the plane with a small
handle. -/
theorem exists_arch : ∃ F, IsWindow univ F ∧ (∀ q, (F q).2 = 0 ↔ q.1.re = 1 ∨ q.1.re = 2) ∧
    (∀ x : ℝ, F (x, 0) = (↑(2 * x - 3) * Complex.I, 1 - (2 * x - 3) ^ 2)) ∧
    IsotopicIn univ (implant F {q | q.2 = 0} tube) handle := by
  refine ⟨archWindow, isWindow_archWindow, fun q => ?_, fun x => ?_, ?_⟩
  · simp only [archWindow]
    rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne', show 1 - (2 * q.1.re - 3) ^ 2 =
      -4 * ((q.1.re - 1) * (q.1.re - 2)) by ring, mul_eq_zero, or_iff_right (by norm_num),
      mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [archWindow]
  · obtain ⟨z₁, z₂, hz, h⟩ := exists_isotopicIn_archFn
    refine (isotopicIn_tube.implant isWindow_archWindow).trans ?_
    rw [Set.ext mem_implant_archWindow]
    exact (h.shear 1).trans hz.isotopicIn_handle

end RefinedNotions.EmbeddedLocal
