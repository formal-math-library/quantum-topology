/-
A small handle on a surface in space.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.SaddleFunction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small handles

A small handle on a surface in space may be moved freely on the component of the surface, also from
one of its sides to the other one.  The model is a plane outside a ball and contains one handle, and
a quarter turn exchanges the two sides of the plane.

## Main definitions

* `RefinedNotions.EmbeddedLocal.handle`: the plane with a handle.

## Main results

* `RefinedNotions.EmbeddedLocal.isPlaneModel_handle`: it is a plane outside a ball, and is its own
  mirror image up to isotopy.
* `RefinedNotions.EmbeddedLocal.isotopicIn_implant_handle`: up to isotopy, a surface with a small
  handle depends only on the component of the handle.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {e e' : ℂ × ℝ → ℂ × ℝ} {q : ℂ × ℝ} {a r l : ℝ}

/-! ### A saddle with a handle -/

/-- The zero set of this function is the saddle `t = a (y ^ 2 - x ^ 2)` with a handle at the origin,
of the size `1 / r` in the vertical direction. -/
def handleFn (a r l : ℝ) (q : ℂ × ℝ) : ℝ :=
  q.2 + a * (q.1.re ^ 2 - q.1.im ^ 2) - 2 * Real.exp 1 * q.2 *
    expNegInvGlue (1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2))

theorem contDiff_re : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re :=
  Complex.reCLM.contDiff.comp contDiff_fst

theorem contDiff_im : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im :=
  Complex.imCLM.contDiff.comp contDiff_fst

theorem contDiff_handleFn : ContDiff ℝ ∞ (handleFn a r l) := by
  have h1 := contDiff_re
  have h2 := contDiff_im
  unfold handleFn
  fun_prop

/-- The derivative of a function along a line. -/
theorem fderiv_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {q v : E}
    (hG : DifferentiableAt ℝ G q) {d : ℝ} (h : HasDerivAt (fun s : ℝ => G (q + s • v)) d 0) :
    fderiv ℝ G q v = d := by
  have h2 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h3 : HasFDerivAt G (fderiv ℝ G q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hG.hasFDerivAt
  exact (h3.comp_hasDerivAt (0 : ℝ) h2).unique h

/-- A real affine function of one variable. -/
theorem hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

theorem fderiv_handleFn (q : ℂ × ℝ) (u v w : ℝ) :
    fderiv ℝ (handleFn a r l) q (⟨u, v⟩, w) = w + 2 * a * (q.1.re * u - q.1.im * v) -
      2 * Real.exp 1 * (w * expNegInvGlue (1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2)) -
        q.2 * (((1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2)) ^ 2)⁻¹ *
          expNegInvGlue (1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2))) *
          (2 * r ^ 2 * q.2 * w + 2 * l * (q.1.re * u + q.1.im * v))) := by
  refine fderiv_eq_of_line (contDiff_handleFn.differentiable (by simp) q) ?_
  have hx := hasDerivAt_affine q.1.re u
  have hy := hasDerivAt_affine q.1.im v
  have ht := hasDerivAt_affine q.2 w
  have hA := ((((ht.const_mul r).pow 2).const_sub 1).sub (((hx.pow 2).add (hy.pow 2)).const_mul l))
  have hE := HasDerivAt.comp (h₂ := expNegInvGlue) (0 : ℝ) (expNegInvGlue.hasDerivAt _) hA
  have := (ht.add (((hx.pow 2).sub (hy.pow 2)).const_mul a)).sub
    ((ht.const_mul (2 * Real.exp 1)).mul hE)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp
    ring
  · simp [handleFn]

/-- The handle is small in the vertical direction. -/
theorem abs_mul_glue_le {r t l n : ℝ} (hl : 0 ≤ l) (hn : 0 ≤ n) :
    |r * (t * (((1 - (r * t) ^ 2 - l * n) ^ 2)⁻¹ *
      expNegInvGlue (1 - (r * t) ^ 2 - l * n)))| ≤ 2 := by
  set w := 1 - (r * t) ^ 2 - l * n with hw
  have hD : 0 ≤ (w ^ 2)⁻¹ * expNegInvGlue w := mul_nonneg (by positivity) (expNegInvGlue.nonneg w)
  rcases le_or_gt w 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · have h1 : |r * t| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith [mul_nonneg hl hn]
    rw [← mul_assoc, abs_mul, abs_of_nonneg hD]
    have h2 := expNegInvGlue.inv_sq_mul_le w
    nlinarith [abs_nonneg (r * t)]

theorem isSaddleFunction_handleFn (hr : 0 < r) (hl : 0 ≤ l) (h : 11 * l < a * r) :
    IsSaddleFunction (handleFn a r l) := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have key : ∀ q : ℂ × ℝ, |2 * Real.exp 1 * l * (q.2 *
      (((1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2)) ^ 2)⁻¹ *
        expNegInvGlue (1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2))))| < a := fun q => by
    have h1 := abs_mul_glue_le (r := r) (t := q.2) hl (by positivity : 0 ≤ q.1.re ^ 2 + q.1.im ^ 2)
    rw [abs_mul, abs_of_pos hr] at h1
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ h) hr.le
    nlinarith [mul_nonneg hl he0.le]
  refine ⟨contDiff_handleFn, fun q hq => ?_, fun q hq => ?_, fun q hq h0 => ?_⟩
  · have h1 := abs_lt.1 (key q)
    rw [show (1 : ℂ) = ⟨1, 0⟩ from rfl, fderiv_handleFn]
    have h2 : 0 < q.1.re ^ 2 := by positivity
    nlinarith [mul_pos h2 (neg_lt_iff_pos_add.1 h1.1)]
  · have h1 := abs_lt.1 (key q)
    rw [show Complex.I = ⟨0, 1⟩ from rfl, fderiv_handleFn]
    have h2 : 0 < q.1.im ^ 2 := by positivity
    nlinarith [mul_pos h2 (sub_pos.2 h1.2)]
  · rw [show (0 : ℂ) = ⟨0, 0⟩ from rfl, fderiv_handleFn]
    rw [handleFn, hq] at h0
    rw [hq]
    simp only [Complex.zero_re, Complex.zero_im] at h0 ⊢
    generalize q.2 = t at h0 ⊢
    set w := 1 - (r * t) ^ 2 - l * (0 ^ 2 + 0 ^ 2) with hw
    have h2 : t * (1 - 2 * Real.exp 1 * expNegInvGlue w) = 0 := by linear_combination h0
    rcases eq_or_ne t 0 with rfl | ht
    · have h3 : expNegInvGlue w = (Real.exp 1)⁻¹ := by
        rw [hw, expNegInvGlue, if_neg (by norm_num), ← Real.exp_neg]
        norm_num
      rw [h3]
      have h4 : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ he0.ne'
      intro h5
      nlinarith
    · replace h2 := (mul_eq_zero.1 h2).resolve_left ht
      have hE : 0 < expNegInvGlue w := (expNegInvGlue.nonneg w).lt_of_ne fun h3 => by
        rw [← h3] at h2
        norm_num at h2
      have hw0 : 0 < w := by
        by_contra h3
        exact hE.ne' (expNegInvGlue.zero_of_nonpos (not_lt.1 h3))
      have h3 : 0 < 4 * Real.exp 1 * r ^ 2 * t ^ 2 * ((w ^ 2)⁻¹ * expNegInvGlue w) := by positivity
      intro h4
      linarith

/-- Outside a box there is no handle. -/
theorem handleFn_of_nonpos (h : 1 - (r * q.2) ^ 2 - l * (q.1.re ^ 2 + q.1.im ^ 2) ≤ 0) :
    handleFn a r l q = q.2 + a * (q.1.re ^ 2 - q.1.im ^ 2) := by
  rw [handleFn, expNegInvGlue.zero_of_nonpos h, mul_zero, sub_zero]

/-! ### The plane as a saddle -/

/-- This map carries the plane at height `0` to the saddle `t = a (y ^ 2 - x ^ 2)`. -/
def shear (a : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (q.1, q.2 - a * (q.1.re ^ 2 - q.1.im ^ 2))

theorem shear_neg_shear (a : ℝ) (q : ℂ × ℝ) : shear (-a) (shear a q) = q := by
  simp [shear]

theorem contDiff_shear (a : ℝ) : ContDiff ℝ ∞ (shear a) := by
  have h1 := contDiff_re
  have h2 := contDiff_im
  unfold shear
  fun_prop

theorem isWindow_id : IsWindow univ (id : ℂ × ℝ → ℂ × ℝ) :=
  ⟨contDiff_id, injective_id, fun q => by rw [fderiv_id]; exact bijective_id, subset_univ _⟩

theorem isWindow_shear (a : ℝ) : IsWindow univ (shear a) :=
  isWindow_id.comp_of_inverse (contDiff_shear a) (contDiff_shear (-a)) (shear_neg_shear a)
    fun q => by
      have := shear_neg_shear (-a) q
      rwa [neg_neg] at this

/-! ### The handle -/

/-- The plane at height `0` with a handle inside the unit ball. -/
def handle : Set (ℂ × ℝ) := {q | handleFn (1 / 2) 25 1 (shear (1 / 2) q) = 0}

theorem isSaddleFunction_handle : IsSaddleFunction (handleFn (1 / 2) 25 1) :=
  isSaddleFunction_handleFn (by norm_num) zero_le_one (by norm_num)

theorem isClosed_handle : IsClosed handle :=
  isClosed_eq (contDiff_handleFn.continuous.comp (contDiff_shear _).continuous) continuous_const

/-- The plane with a handle is a smooth surface. -/
theorem isSurfaceAt_handle (hq : q ∈ handle) : IsSurfaceAt handle q := by
  refine ⟨univ, fun q => handleFn (1 / 2) 25 1 (shear (1 / 2) q), isOpen_univ, mem_univ q,
    (contDiff_handleFn.comp (contDiff_shear _)).contDiffOn, fun _ _ => Iff.rfl, fun h => ?_⟩
  refine isSaddleFunction_handle.fderiv_ne_zero hq (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := ((isWindow_shear (1 / 2)).bijective_fderiv q).2 v
  have h1 := fderiv_comp (g := handleFn (1 / 2) 25 1) q
    (contDiff_handleFn.differentiable (by simp) (shear (1 / 2) q))
    ((contDiff_shear (1 / 2)).differentiable (by simp) q)
  exact DFunLike.congr_fun (h1.symm.trans h) u

/-- Outside the unit ball the plane with a handle is the plane. -/
theorem mem_handle_iff (hq : q ∉ closedBall (0 : ℂ × ℝ) 1) : q ∈ handle ↔ q.2 = 0 := by
  have h1 : 1 - (25 * (shear (1 / 2) q).2) ^ 2 - 1 * (q.1.re ^ 2 + q.1.im ^ 2) ≤ 0 := by
    have h2 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or, not_le, not_le,
      Real.norm_eq_abs] at hq
    rw [shear]
    rcases le_or_gt 1 (q.1.re ^ 2 + q.1.im ^ 2) with h | h
    · nlinarith [sq_nonneg (25 * (q.2 - 1 / 2 * (q.1.re ^ 2 - q.1.im ^ 2)))]
    · have h3 : 1 < |q.2| := hq.resolve_left fun h3 => by nlinarith
      have h4 : 1 / 2 < |q.2 - 1 / 2 * (q.1.re ^ 2 - q.1.im ^ 2)| := by
        rcases lt_abs.1 h3 with h5 | h5
        · exact lt_abs.2 (Or.inl (by nlinarith [sq_nonneg q.1.im]))
        · exact lt_abs.2 (Or.inr (by nlinarith [sq_nonneg q.1.re]))
      nlinarith [sq_abs (q.2 - 1 / 2 * (q.1.re ^ 2 - q.1.im ^ 2)), sq_nonneg q.1.re,
        sq_nonneg q.1.im]
  have h2 : handleFn (1 / 2) 25 1 (shear (1 / 2) q) = q.2 := by
    rw [handleFn_of_nonpos h1, shear]
    ring
  rw [handle, mem_ofPred_eq, h2]

/-- The rotation about the vertical axis, by the angle `s` in a ball. -/
def turn (s : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.exp ((s * Real.smoothTransition (3 - ‖q.1‖ ^ 2 - q.2 ^ 2) : ℝ) * Complex.I) * q.1, q.2)

theorem norm_turn (s : ℝ) (q : ℂ × ℝ) : ‖(turn s q).1‖ = ‖q.1‖ := by
  rw [turn, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem isSupportedFamily_turn : IsSupportedFamily univ turn := by
  have key : ∀ s q, turn (-s) (turn s q) = q := fun s q => by
    rw [turn, norm_turn, turn]
    simp [← mul_assoc, ← Complex.exp_add]
  have ht : ContDiff ℝ ∞ (uncurry turn) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ =>
        p.1 * Real.smoothTransition (3 - ‖p.2.1‖ ^ 2 - p.2.2 ^ 2) := by
      have := (contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).comp
        (contDiff_fst.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ × ℝ)))
      exact contDiff_fst.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub this).sub ((contDiff_snd.comp contDiff_snd).pow 2)))
    exact ((((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp).mul
      (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  refine ⟨ht, fun q => by simp [turn], ⟨fun s => turn (-s), ht.comp (contDiff_fst.neg.prodMk
    contDiff_snd), fun s q => ⟨key s q, by simpa using key (-s) q⟩⟩, closedBall 0 2,
    isCompact_closedBall _ _, subset_univ _, fun s q hq => ?_⟩
  have h1 : 3 - ‖q.1‖ ^ 2 - q.2 ^ 2 ≤ 0 := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, not_and_or, not_le, not_le,
      Real.norm_eq_abs] at hq
    rcases hq with h | h
    · nlinarith [sq_nonneg q.2]
    · nlinarith [sq_nonneg ‖q.1‖, sq_abs q.2]
  simp [turn, Real.smoothTransition.zero_of_nonpos h1]

theorem isPlaneModel_handle : IsPlaneModel handle where
  mem_iff _ := mem_handle_iff
  conj_mem_iff q := by simp [handle, handleFn, shear]
  isotopicIn_neg := by
    refine ⟨_, isSupportedFamily_turn.reparam (a := fun s => s * (Real.pi / 2)) (by fun_prop)
      (zero_mul _), fun q => ?_⟩
    rcases le_or_gt (‖q.1‖ ^ 2 + q.2 ^ 2) 2 with h | h
    · have h1 : turn (1 * (Real.pi / 2)) q = (Complex.I * q.1, q.2) := by
        rw [turn, Real.smoothTransition.one_of_one_le (by linarith)]
        simp [Complex.exp_pi_div_two_mul_I]
      have h2 : handleFn (1 / 2) 25 1 (shear (1 / 2) (Complex.I * q.1, q.2)) =
          -handleFn (1 / 2) 25 1 (shear (1 / 2) (q.1, -q.2)) := by
        simp only [handleFn, shear, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring_nf
      rw [h1, mem_ofPred_eq, handle, mem_ofPred_eq, mem_ofPred_eq, h2, neg_eq_zero]
    · have h1 : ∀ p : ℂ × ℝ, ‖p.1‖ = ‖q.1‖ → |p.2| = |q.2| → p ∉ closedBall (0 : ℂ × ℝ) 1 :=
        fun p h1 h2 hp => by
          rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff, Real.norm_eq_abs, h1, h2] at hp
          nlinarith [sq_abs q.2, abs_nonneg q.2, norm_nonneg q.1]
      rw [mem_handle_iff (h1 _ (norm_turn _ _) rfl), mem_ofPred_eq,
        mem_handle_iff (h1 (q.1, -q.2) rfl (abs_neg _)), neg_eq_zero]
      rfl

/-- **A small handle depends only on the component.** -/
theorem isotopicIn_implant_handle (hΩ : IsOpen Ω) (hs : ∀ p ∈ U ∩ Ω, IsSurfaceAt U p)
    (he : IsWindow Ω e) (he' : IsWindow Ω e') (hU : ∀ q, e q ∈ U ↔ q.2 = 0)
    (hU' : ∀ q, e' q ∈ U ↔ q.2 = 0) (hc : e' 0 ∈ connectedComponentIn (U ∩ Ω) (e 0)) :
    IsotopicIn Ω (implant e U handle) (implant e' U handle) :=
  isPlaneModel_handle.isotopicIn_implant hΩ hs he he' hU hU' hc

/-! ### A cutoff -/

/-- A function with compact support, which is `1` up to `1 / 2`. -/
def handleCut (x : ℝ) : ℝ := 1 - Real.smoothTransition (2 * x - 1)

theorem contDiff_handleCut : ContDiff ℝ ∞ handleCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem handleCut_nonneg (x : ℝ) : 0 ≤ handleCut x := sub_nonneg.2 (Real.smoothTransition.le_one _)

theorem handleCut_of_ge {x : ℝ} (h : 1 ≤ x) : handleCut x = 0 := by
  rw [handleCut, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem handleCut_of_le {x : ℝ} (h : x ≤ 1 / 2) : handleCut x = 1 := by
  rw [handleCut, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

end RefinedNotions.EmbeddedLocal
