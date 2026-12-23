/-
Three loops in the plane with one marked point.
-/
import Canon.Lemmas.CurveDiagram.PlaneLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three loops in the once-punctured plane

The plane `ℂ` with the marked point `1` is the once-punctured plane. This file builds three curve
diagrams with one loop on it and compares them.

* `CurveDiagram.coreLoop` : the core loop `s ↦ 1 + exp (2πis)`, the unit circle round the
  marked point. It has no crossing and its loop is not trivial.
* `CurveDiagram.kinkedLoop` : the loop `s ↦ exp (2πis) + exp (2πis) ^ 2`, a limaçon. It runs once
  round the marked point and has a small inner loop, which does not surround the marked point, so
  that it has one crossing, at `-1`. It is homotopic to the core loop, and its loop is not
  trivial.
* `CurveDiagram.farLoop` : the circle `s ↦ -1 + exp (2πis) / 2`, which does not surround the
  marked point. It has no crossing, its loop is trivial, and the core loop is not homotopic
  to it.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### The unit circle -/

/-- The map `s ↦ exp (2πis)` is injective on `[0, 1)`. -/
theorem exp_two_pi_I_mul_injOn_Ico {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * s) = Complex.exp (2 * Real.pi * Complex.I * t)) :
    s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : ((s - t - n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination hn
  have h3 : s - t = n := by
    have := (mul_eq_zero.1 h2).resolve_right Complex.two_pi_I_ne_zero
    exact_mod_cast sub_eq_zero.1 (Complex.ofReal_eq_zero.1 this)
  have h4 : n < 1 := by exact_mod_cast h3 ▸ (by linarith [hs.2, ht.1] : s - t < 1)
  have h5 : -1 < n := by exact_mod_cast h3 ▸ (by linarith [hs.1, ht.2] : -1 < s - t)
  have : n = 0 := by omega
  subst this
  simpa [sub_eq_zero] using h3

/-- Each point of the unit circle is `exp (2πis)` for some real `s`. -/
theorem exists_exp_two_pi_I_mul_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ s : ℝ, Complex.exp (2 * Real.pi * Complex.I * s) = w := by
  refine ⟨Complex.arg w / (2 * Real.pi), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at h
  have e : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) =
      Complex.arg w * Complex.I := by
    push_cast
    field_simp
  rw [e, h]

/-- The velocity of `s ↦ exp (2πis)`. -/
theorem hasDerivAt_exp_two_pi_I_mul (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s))
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * s)) s := by
  have h := (((hasDerivAt_id s).ofReal_comp).const_mul (2 * Real.pi * Complex.I)).cexp
  simpa [mul_comm] using h

/-- The map `s ↦ exp (2πis)` is smooth. -/
theorem contDiff_exp_two_pi_I_mul :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s)) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The map `s ↦ exp (2πis)` has period `1`. -/
theorem exp_two_pi_I_mul_add_one (s : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (s + 1 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * s) := by
  simp only [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I]

/-- The point `exp (2πis)` lies on the unit circle. -/
theorem norm_exp_two_pi_I_mul (s : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * s = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The point `exp (2πis)` is `cos (2πs) + i sin (2πs)`. -/
theorem exp_two_pi_I_mul_eq (s : ℝ) : Complex.exp (2 * Real.pi * Complex.I * s) =
    (Real.cos (2 * Real.pi * s) : ℂ) + Real.sin (2 * Real.pi * s) * Complex.I := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * s = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-! ### Circles -/

/-- The circle `s ↦ c + r exp (2πis)` with centre `c` and radius `‖r‖`, as a closed curve in
the plane with marked points `P` off the circle. -/
noncomputable def circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P) : PlaneLoop P where
  curve s := c + r * Complex.exp (2 * Real.pi * Complex.I * s)
  velocity s := r * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * s))
  contDiff := contDiff_const.add (contDiff_const.mul contDiff_exp_two_pi_I_mul)
  hasDerivAt s := ((hasDerivAt_exp_two_pi_I_mul s).const_mul r).const_add c
  velocity_ne_zero s :=
    mul_ne_zero hr (mul_ne_zero Complex.two_pi_I_ne_zero (Complex.exp_ne_zero _))
  periodic s := by simp only [exp_two_pi_I_mul_add_one]
  notMem := hP
  simple s hs t ht _ _ hst _ :=
    Or.inl (exp_two_pi_I_mul_injOn_Ico hs ht (mul_left_cancel₀ hr (add_left_cancel hst)))
  transverse s hs t ht hne hst :=
    absurd (exp_two_pi_I_mul_injOn_Ico hs ht (mul_left_cancel₀ hr (add_left_cancel hst))) hne
  finite := finite_empty.subset fun _ ⟨s, hs, t, ht, hne, hxs, hxt⟩ ↦
    hne (exp_two_pi_I_mul_injOn_Ico hs ht
      (mul_left_cancel₀ hr (add_left_cancel (hxs.trans hxt.symm))))

/-- A circle has no crossing. -/
theorem cross_circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P) :
    (circleLoop P c r hr hP).toCurveDiagram.cross = ∅ :=
  PlaneLoop.cross_toCurveDiagram_eq_empty _ fun _ hs _ ht hst ↦
    exp_two_pi_I_mul_injOn_Ico hs ht (mul_left_cancel₀ hr (add_left_cancel hst))

/-! ### The core loop -/

/-- The core loop of the once-punctured plane: the unit circle `s ↦ 1 + exp (2πis)` round the
marked point `1`. -/
noncomputable def coreLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) :=
  (circleLoop {1} 1 1 one_ne_zero fun s ↦ by simp [Complex.exp_ne_zero]).toCurveDiagram

/-- The core loop is the curve `s ↦ 1 + exp (2πis)`. -/
theorem path_coreLoop (c : Fin coreLoop.nA ⊕ Fin coreLoop.nL) (s : ℝ) :
    coreLoop.path c s = 1 + Complex.exp (2 * Real.pi * Complex.I * s) :=
  congrArg (1 + ·) (one_mul _)

/-- The core loop has no crossing. -/
theorem cross_coreLoop : coreLoop.cross = ∅ :=
  cross_circleLoop _ _ _ _ _

/-- The loop of the core loop is not trivial: it runs once round the marked point. -/
theorem not_isTrivialComponent_coreLoop (c : Fin coreLoop.nA ⊕ Fin coreLoop.nL) :
    ¬ coreLoop.IsTrivialComponent c := by
  rcases c with i | j
  · exact i.elim0
  · exact not_isTrivialComponent_of_path_eq coreLoop j (g := fun _ ↦ 1) continuous_const
      (fun _ ↦ by simp) fun s ↦ by rw [path_coreLoop, mul_one]

/-! ### The far loop -/

/-- The far loop: the circle `s ↦ -1 + exp (2πis) / 2`, which does not surround the marked
point `1` of the once-punctured plane. -/
noncomputable def farLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) :=
  (circleLoop {1} (-1) (1 / 2) (by norm_num) fun s ↦ by
    simp only [Finset.mem_singleton]
    intro h
    have h1 : ‖(1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)‖ = 2 := by
      rw [show (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s) = 2 by
        linear_combination h]
      simp
    rw [norm_mul, norm_exp_two_pi_I_mul] at h1
    norm_num at h1).toCurveDiagram

/-- The far loop is the curve `s ↦ -1 + exp (2πis) / 2`. -/
theorem path_farLoop (c : Fin farLoop.nA ⊕ Fin farLoop.nL) (s : ℝ) :
    farLoop.path c s = -1 + 1 / 2 * Complex.exp (2 * Real.pi * Complex.I * s) :=
  rfl

/-- The far loop has no crossing. -/
theorem cross_farLoop : farLoop.cross = ∅ :=
  cross_circleLoop _ _ _ _ _

/-- The real part of a point of the far loop is at most `-1 / 2`. -/
theorem re_path_farLoop_le (c : Fin farLoop.nA ⊕ Fin farLoop.nL) (s : ℝ) :
    (farLoop.path c s).re ≤ -1 / 2 := by
  have h := (Complex.abs_re_le_norm (Complex.exp (2 * Real.pi * Complex.I * s))).trans_eq
    (norm_exp_two_pi_I_mul s)
  rw [path_farLoop]
  simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.div_re,
    Complex.div_im, Complex.one_im]
  norm_num
  linarith [(abs_le.1 h).2]

/-- The loop of the far loop is trivial: it contracts to its centre. -/
theorem isTrivialComponent_farLoop (c : Fin farLoop.nA ⊕ Fin farLoop.nL) :
    farLoop.IsTrivialComponent c := by
  rcases c with i | j
  · exact i.elim0
  · refine isTrivialComponent_of_segment farLoop j (-1) fun s t ht ↦ ?_
    simp only [Finset.mem_singleton]
    intro h
    have h1 := congrArg Complex.re h
    have h2 := re_path_farLoop_le (.inr j) s
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.neg_re, Complex.one_re] at h1
    nlinarith [ht.1, ht.2]

/-- The core loop is not homotopic to the far loop. -/
theorem not_homotopic_coreLoop_farLoop : ¬ coreLoop.Homotopic farLoop :=
  not_homotopic_of_path_eq (w := -1) (0 : Fin 1) (g := fun _ ↦ 1) continuous_const
    (fun _ ↦ by simp) (fun s ↦ by rw [path_coreLoop, mul_one]) fun c s ↦ by
      have h := re_path_farLoop_le c s
      simp only [div_neg, div_one, Complex.neg_re, Complex.sub_re, Complex.one_re]
      linarith

/-! ### The kinked loop -/

/-- Two points of the unit circle with sum `-1` are the two primitive cube roots of unity: they
have real part `-1 / 2` and opposite imaginary parts of square `3 / 4`. -/
theorem re_im_of_add_eq_neg_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : z + w = -1) :
    z.re = -1 / 2 ∧ z.im ^ 2 = 3 / 4 ∧ w.re = -1 / 2 ∧ w.im = -z.im := by
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rwa [hz, Complex.normSq_apply, one_pow, eq_comm] at this
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rwa [hw, Complex.normSq_apply, one_pow, eq_comm] at this
  have hre : z.re + w.re = -1 := by simpa using congrArg Complex.re h
  have him : z.im + w.im = 0 := by simpa using congrArg Complex.im h
  have hwre : w.re = -1 - z.re := by linarith
  have hwim : w.im = -z.im := by linarith
  rw [hwre, hwim] at hw2
  have hx : z.re = -1 / 2 := by linear_combination (1 / 2) * hw2 - (1 / 2) * hz2
  refine ⟨hx, ?_, by rw [hwre, hx]; norm_num, hwim⟩
  rw [hx] at hz2
  linear_combination hz2

/-- The kinked curve `s ↦ exp (2πis) + exp (2πis) ^ 2` is the core loop `s ↦ 1 + exp (2πis)`
with its radius vector turned and stretched by the factor `1 + 2i sin (2πs)`. -/
theorem exp_add_exp_sq_eq (s : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * s) + Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 =
      1 + Complex.exp (2 * Real.pi * Complex.I * s) *
        (1 + 2 * Real.sin (2 * Real.pi * s) * Complex.I) := by
  have hcs : (Real.cos (2 * Real.pi * s) : ℂ) ^ 2 + (Real.sin (2 * Real.pi * s) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  rw [exp_two_pi_I_mul_eq]
  linear_combination hcs - (Real.sin (2 * Real.pi * s) : ℂ) ^ 2 * Complex.I_sq

/-- The factor `1 + 2i sin (2πs)` is continuous in `s`. -/
theorem continuous_one_add_two_sin_mul_I :
    Continuous fun s : ℝ ↦ (1 : ℂ) + 2 * Real.sin (2 * Real.pi * s) * Complex.I := by
  fun_prop

/-- A complex number `1 + 2ix` with `x` real has real part `1`. -/
theorem re_one_add_two_mul_I (x : ℝ) : ((1 : ℂ) + 2 * x * Complex.I).re = 1 := by
  simp

/-- Two parameters of one period at which the kinked curve passes through the same point
are parameters of two points of the unit circle with sum `-1`. -/
theorem exp_add_exp_eq_neg_one {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hne : s ≠ t)
    (h : Complex.exp (2 * Real.pi * Complex.I * s) +
        Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 =
      Complex.exp (2 * Real.pi * Complex.I * t) +
        Complex.exp (2 * Real.pi * Complex.I * t) ^ 2) :
    Complex.exp (2 * Real.pi * Complex.I * s) + Complex.exp (2 * Real.pi * Complex.I * t) = -1 := by
  have h1 : (Complex.exp (2 * Real.pi * Complex.I * s) -
      Complex.exp (2 * Real.pi * Complex.I * t)) * (1 + Complex.exp (2 * Real.pi * Complex.I * s) +
        Complex.exp (2 * Real.pi * Complex.I * t)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd (exp_two_pi_I_mul_injOn_Ico hs ht (sub_eq_zero.1 h2)) hne
  · linear_combination h2

/-- At a primitive cube root of unity `z`, the value `z + z ^ 2` is `-1`. -/
theorem add_sq_eq_neg_one {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : z + w = -1) :
    z + z ^ 2 = -1 := by
  obtain ⟨h1, h2, -, -⟩ := re_im_of_add_eq_neg_one hz hw h
  apply Complex.ext
  · simp only [Complex.add_re, pow_two, Complex.mul_re, Complex.neg_re, Complex.one_re, h1]
    linear_combination -h2
  · simp only [Complex.add_im, pow_two, Complex.mul_im, Complex.neg_im, Complex.one_im, h1]
    ring

/-- The velocities of the kinked curve at its two passages through its double point are
linearly independent. -/
theorem linearIndependent_velocity {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : z + w = -1) :
    LinearIndependent ℝ ![2 * Real.pi * Complex.I * z * (1 + 2 * z),
      2 * Real.pi * Complex.I * w * (1 + 2 * w)] := by
  obtain ⟨h1, h2, h3, h4⟩ := re_im_of_add_eq_neg_one hz hw h
  have hy : z.im ≠ 0 := fun h0 ↦ by
    rw [h0] at h2
    norm_num at h2
  have ez : 2 * Real.pi * Complex.I * z * (1 + 2 * z) =
      ((2 * Real.pi * z.im : ℝ) : ℂ) + ((-(3 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, h1]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, h1]
      linear_combination (-4 * Real.pi) * h2
  have ew : 2 * Real.pi * Complex.I * w * (1 + 2 * w) =
      ((-(2 * Real.pi * z.im) : ℝ) : ℂ) + ((-(3 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, h3, h4]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, h3, h4]
      linear_combination (-4 * Real.pi) * h2
  rw [ez, ew, LinearIndependent.pair_iff]
  intro a b hab
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, sub_zero, add_zero,
    zero_add] at hre him
  have h5 : (a - b) * (2 * Real.pi * z.im) = 0 := by linear_combination hre
  have h6 : (a + b) * (3 * Real.pi) = 0 := by linear_combination -him
  have h7 : a - b = 0 :=
    (mul_eq_zero.1 h5).resolve_right (mul_ne_zero (by positivity) hy)
  have h8 : a + b = 0 := (mul_eq_zero.1 h6).resolve_right (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- The kinked curve `s ↦ exp (2πis) + exp (2πis) ^ 2`, a limaçon, as a closed curve in the
plane with the marked point `1`. -/
noncomputable def kinkedCurve : PlaneLoop ({1} : Finset ℂ) where
  curve s := Complex.exp (2 * Real.pi * Complex.I * s) +
    Complex.exp (2 * Real.pi * Complex.I * s) ^ 2
  velocity s := 2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * s) *
    (1 + 2 * Complex.exp (2 * Real.pi * Complex.I * s))
  contDiff := contDiff_exp_two_pi_I_mul.add (contDiff_exp_two_pi_I_mul.pow 2)
  hasDerivAt s := by
    have h := hasDerivAt_exp_two_pi_I_mul s
    refine (h.add (h.pow 2)).congr_deriv ?_
    norm_num
    ring
  velocity_ne_zero s := by
    refine mul_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero (Complex.exp_ne_zero _)) fun h ↦ ?_
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * s)‖ = 1 / 2 := by
      rw [show Complex.exp (2 * Real.pi * Complex.I * s) = -(1 / 2) by linear_combination h / 2]
      simp
    rw [norm_exp_two_pi_I_mul] at h1
    norm_num at h1
  periodic s := by simp only [exp_two_pi_I_mul_add_one]
  notMem s := by
    rw [exp_add_exp_sq_eq, Finset.mem_singleton, add_eq_left, mul_eq_zero, not_or]
    exact ⟨Complex.exp_ne_zero _, fun h ↦
      one_ne_zero (α := ℝ) ((re_one_add_two_mul_I _).symm.trans (congrArg Complex.re h))⟩
  simple s hs t ht u hu hst hsu := by
    by_cases h1 : s = t
    · exact Or.inl h1
    by_cases h2 : s = u
    · exact Or.inr (Or.inl h2)
    have e1 := exp_add_exp_eq_neg_one hs ht h1 hst
    have e2 := exp_add_exp_eq_neg_one hs hu h2 hsu
    exact Or.inr (Or.inr (exp_two_pi_I_mul_injOn_Ico ht hu (by linear_combination e1 - e2)))
  transverse s hs t ht hne hst :=
    linearIndependent_velocity (norm_exp_two_pi_I_mul s) (norm_exp_two_pi_I_mul t)
      (exp_add_exp_eq_neg_one hs ht hne hst)
  finite := (finite_singleton (-1 : ℂ)).subset fun x ⟨s, hs, t, ht, hne, hxs, hxt⟩ ↦ by
    rw [mem_singleton_iff, ← hxs]
    exact add_sq_eq_neg_one (norm_exp_two_pi_I_mul s) (norm_exp_two_pi_I_mul t)
      (exp_add_exp_eq_neg_one hs ht hne (hxs.trans hxt.symm))

/-- The kinked loop: the limaçon `s ↦ exp (2πis) + exp (2πis) ^ 2` in the once-punctured plane.
It runs once round the marked point `1` and crosses itself once, at `-1`. -/
noncomputable def kinkedLoop : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) :=
  kinkedCurve.toCurveDiagram

/-- The kinked loop is the curve `s ↦ exp (2πis) + exp (2πis) ^ 2`. -/
theorem path_kinkedLoop (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) (s : ℝ) :
    kinkedLoop.path c s = Complex.exp (2 * Real.pi * Complex.I * s) +
      Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 :=
  rfl

/-- The kinked curve passes through `-1` at the parameter `1 / 3`. -/
theorem exp_add_exp_sq_one_third :
    Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) +
      Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) ^ 2 = -1 := by
  have h3 : Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) ≠ 1 := fun h ↦ by
    have := exp_two_pi_I_mul_injOn_Ico (s := 1 / 3) (t := 0) ⟨by norm_num, by norm_num⟩
      ⟨le_rfl, zero_lt_one⟩ (by simpa using h)
    norm_num at this
  have h0 : (Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) - 1) *
      (Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) +
        Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) ^ 2 + 1) = 0 := by
    linear_combination h3
  linear_combination (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h1)

/-- The kinked curve passes through `-1` at the parameter `2 / 3`. -/
theorem exp_add_exp_sq_two_thirds :
    Complex.exp (2 * Real.pi * Complex.I * (2 / 3 : ℝ)) +
      Complex.exp (2 * Real.pi * Complex.I * (2 / 3 : ℝ)) ^ 2 = -1 := by
  have h2 : Complex.exp (2 * Real.pi * Complex.I * (2 / 3 : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [h2]
  linear_combination exp_add_exp_sq_one_third +
    Complex.exp (2 * Real.pi * Complex.I * (1 / 3 : ℝ)) * h3

/-- The kinked loop has one crossing, at `-1`. -/
theorem cross_kinkedLoop : kinkedLoop.cross = {(-1 : ℂ)} := by
  rw [kinkedLoop, PlaneLoop.cross_toCurveDiagram]
  ext x
  constructor
  · rintro ⟨s, hs, t, ht, hne, hxs, hxt⟩
    rw [mem_singleton_iff, ← hxs]
    exact add_sq_eq_neg_one (norm_exp_two_pi_I_mul s) (norm_exp_two_pi_I_mul t)
      (exp_add_exp_eq_neg_one hs ht hne (hxs.trans hxt.symm))
  · rintro rfl
    exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, 2 / 3, ⟨by norm_num, by norm_num⟩, by norm_num,
      exp_add_exp_sq_one_third, exp_add_exp_sq_two_thirds⟩

/-- The loop of the kinked loop is not trivial: it runs once round the marked point. -/
theorem not_isTrivialComponent_kinkedLoop (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    ¬ kinkedLoop.IsTrivialComponent c := by
  rcases c with i | j
  · exact i.elim0
  · exact not_isTrivialComponent_of_path_eq kinkedLoop j continuous_one_add_two_sin_mul_I
      (fun s ↦ by rw [re_one_add_two_mul_I]; exact one_pos) fun s ↦ exp_add_exp_sq_eq s

/-- The kinked loop is homotopic to the core loop: the kink is pulled tight. -/
theorem homotopic_kinkedLoop_coreLoop : kinkedLoop.Homotopic coreLoop := by
  refine PlaneLoop.homotopic _ _
    (fun q ↦ 1 + Complex.exp (2 * Real.pi * Complex.I * q.2) *
      (1 + 2 * (((1 - q.1) * Real.sin (2 * Real.pi * q.2) : ℝ) : ℂ) * Complex.I))
    (by fun_prop) (fun s ↦ ?_) (fun s ↦ ?_) (fun t s ↦ ?_) fun t _ s ↦ ?_
  · change _ = Complex.exp (2 * Real.pi * Complex.I * s) +
      Complex.exp (2 * Real.pi * Complex.I * s) ^ 2
    rw [exp_add_exp_sq_eq]
    simp
  · change _ = 1 + 1 * Complex.exp (2 * Real.pi * Complex.I * s)
    simp
  · simp only [exp_two_pi_I_mul_add_one, mul_add, mul_one, Real.sin_add_two_pi]
  · rw [Finset.mem_singleton, add_eq_left, mul_eq_zero, not_or]
    exact ⟨Complex.exp_ne_zero _, fun h ↦
      one_ne_zero (α := ℝ) ((re_one_add_two_mul_I _).symm.trans (congrArg Complex.re h))⟩

/-- The core loop is homotopic to the kinked loop: a kink is pushed out. -/
theorem homotopic_coreLoop_kinkedLoop : coreLoop.Homotopic kinkedLoop := by
  refine PlaneLoop.homotopic _ _
    (fun q ↦ 1 + Complex.exp (2 * Real.pi * Complex.I * q.2) *
      (1 + 2 * ((q.1 * Real.sin (2 * Real.pi * q.2) : ℝ) : ℂ) * Complex.I))
    (by fun_prop) (fun s ↦ ?_) (fun s ↦ ?_) (fun t s ↦ ?_) fun t _ s ↦ ?_
  · change _ = 1 + 1 * Complex.exp (2 * Real.pi * Complex.I * s)
    simp
  · change _ = Complex.exp (2 * Real.pi * Complex.I * s) +
      Complex.exp (2 * Real.pi * Complex.I * s) ^ 2
    rw [exp_add_exp_sq_eq]
    simp
  · simp only [exp_two_pi_I_mul_add_one, mul_add, mul_one, Real.sin_add_two_pi]
  · rw [Finset.mem_singleton, add_eq_left, mul_eq_zero, not_or]
    exact ⟨Complex.exp_ne_zero _, fun h ↦
      one_ne_zero (α := ℝ) ((re_one_add_two_mul_I _).symm.trans (congrArg Complex.re h))⟩

end CurveDiagram
