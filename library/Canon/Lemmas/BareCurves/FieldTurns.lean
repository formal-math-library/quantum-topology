/-
Lemmas only: the number of turns between two fields along a closed curve.
-/
import Canon.Lemmas.BareCurves.SkeinValue
import Canon.Lemmas.Braid.ConfLoop.AngularPath

/-!
# Turns between two fields

A vector across an axis is a complex number, with the normal part of a first vector for the real
direction. So two fields transverse to a closed curve differ by a number of turns.

## Main definitions

* `BareCurves.normalCoord T f g`: the vector `g` across the axis `T`, as a complex number.

## Main results

* `BareCurves.exists_hasTurns`: two transverse fields differ by a number of turns.

This file contains definitions for lemmas only.
-/

open Function Set Knot
open scoped ContDiff InnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A continuous logarithm of a function is determined by one value. -/
theorem eqOn_of_exp_eq {S : Set ℝ} (hS : IsPreconnected S) {g h : ℝ → ℂ} (hg : ContinuousOn g S)
    (hh : ContinuousOn h S) (he : ∀ θ ∈ S, Complex.exp (g θ) = Complex.exp (h θ)) {θ₀ : ℝ}
    (h0 : θ₀ ∈ S) (h1 : g θ₀ = h θ₀) : EqOn g h S :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hS hg hh (fun θ hθ => Subtype.ext (he θ hθ)) h0 h1

/-- The normal part of `f` and its quarter turn span the vectors across the axis. -/
theorem eq_normalRot_add {T f g : R3} (hT : T ≠ 0) (hf : normalPart T f ≠ 0) {r θ : ℝ}
    (h0 : ⟪g, normalPart T f⟫_ℝ = r * Real.cos θ)
    (h1 : ⟪g, normalQuarter T (normalPart T f)⟫_ℝ = r * Real.sin θ) :
    g = (r / ‖normalPart T f‖ ^ 2) • normalRot T (normalPart T f) θ +
      (⟪g, T⟫_ℝ / ⟪T, T⟫_ℝ) • T := by
  set ν := normalPart T f with hν
  have hνT : ⟪ν, T⟫_ℝ = 0 := inner_normalPart hT f
  have hn : ‖ν‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hf)
  have hνν : ⟪ν, ν⟫_ℝ = ‖ν‖ ^ 2 := real_inner_self_eq_norm_sq ν
  have hQν := inner_normalQuarter_right T ν
  have hQQ := inner_normalQuarter_self hT hνT
  set w := normalPart T g - (r / ‖ν‖ ^ 2) • normalRot T ν θ with hw
  have hwT : ⟪w, T⟫_ℝ = 0 := by
    rw [hw, inner_sub_left, inner_normalPart hT, real_inner_smul_left, inner_normalRot hνT,
      mul_zero, sub_zero]
  have hwν : ⟪w, ν⟫_ℝ = 0 := by
    rw [hw, inner_sub_left, inner_normalPart_of_inner_eq_zero (by rwa [real_inner_comm]), h0,
      real_inner_smul_left, real_inner_comm, inner_normalRot_right, hνν, real_inner_comm, hQν]
    field_simp
    ring
  have hwQ : ⟪w, normalQuarter T ν⟫_ℝ = 0 := by
    rw [hw, inner_sub_left, inner_normalPart_of_inner_eq_zero
      (by rw [real_inner_comm]; exact inner_normalQuarter_left T ν), h1, real_inner_smul_left,
      real_inner_comm, inner_normalRot_right, hQν, hQQ, hνν]
    field_simp
    ring
  have hw0 : w = 0 := by
    have h := inner_sq_add_inner_normalQuarter_sq hT hwT hνT
    rw [hwν, hwQ, hνν, zero_pow two_ne_zero, add_zero] at h
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_right hn)
  rw [← sub_eq_iff_eq_add, ← sub_eq_zero]
  rw [← hw0, hw, normalPart]

/-- The vector `g` across the axis `T`, as a complex number with the normal part of `f` for the
real direction. -/
def normalCoord (T f g : R3) : ℂ :=
  ⟨⟪g, normalPart T f⟫_ℝ, ⟪g, normalQuarter T (normalPart T f)⟫_ℝ⟩

/-- A vector across an axis has a normal part. -/
theorem normalPart_ne_zero_of_indep {T f : R3} (h : LinearIndependent ℝ ![T, f]) :
    T ≠ 0 ∧ normalPart T f ≠ 0 := by
  have h0 : T ≠ 0 := h.ne_zero 0
  exact ⟨h0, normalPart_ne_zero fun c e => (LinearIndependent.pair_iff' h0).1 h c e.symm⟩

/-- The number of a vector across the axis is not zero. -/
theorem normalCoord_ne_zero {T f g : R3} (h : LinearIndependent ℝ ![T, f])
    (h' : LinearIndependent ℝ ![T, g]) : normalCoord T f g ≠ 0 := fun h0 => by
  obtain ⟨hT, hf⟩ := normalPart_ne_zero_of_indep h
  have e0 := congrArg Complex.re h0
  have e1 := congrArg Complex.im h0
  have e := eq_normalRot_add hT hf (r := 0) (θ := 0) (by simpa [normalCoord] using e0)
    (by simpa [normalCoord] using e1)
  rw [zero_div, zero_smul, zero_add] at e
  exact (LinearIndependent.pair_iff' hT).1 h' _ e.symm

/-- A vector is the first one, turned by the angle of its number. -/
theorem exists_eq_of_normalCoord {T f g : R3} (h : LinearIndependent ℝ ![T, f])
    (h' : LinearIndependent ℝ ![T, g]) {θ : ℝ}
    (hθ : normalCoord T f g = ‖normalCoord T f g‖ * Complex.exp (θ * Complex.I)) :
    ∃ r > (0 : ℝ), ∃ b : ℝ, g = r • normalRot T (normalPart T f) θ + b • T := by
  obtain ⟨hT, hf⟩ := normalPart_ne_zero_of_indep h
  refine ⟨‖normalCoord T f g‖ / ‖normalPart T f‖ ^ 2,
    div_pos (norm_pos_iff.2 (normalCoord_ne_zero h h')) (pow_pos (norm_pos_iff.2 hf) 2),
    ⟪g, T⟫_ℝ / ⟪T, T⟫_ℝ, eq_normalRot_add hT hf ?_ ?_⟩
  · have h1 := congrArg Complex.re hθ
    rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
  · have h1 := congrArg Complex.im hθ
    rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1

/-- The number of a turned vector has the angle of the turn. -/
theorem normalCoord_eq {T f g : R3} (hT : T ≠ 0) {θ r b : ℝ}
    (hg : g = r • normalRot T (normalPart T f) θ + b • T) :
    normalCoord T f g = (r * ‖normalPart T f‖ ^ 2 : ℝ) * Complex.exp (θ * Complex.I) := by
  have h1 := inner_normalPart hT f
  have h2 := inner_normalQuarter_left T (normalPart T f)
  have h3 := inner_normalQuarter_right T (normalPart T f)
  have h4 := inner_normalQuarter_self hT h1
  have h5 := real_inner_self_eq_norm_sq (normalPart T f)
  have h6 := real_inner_comm (normalPart T f) T
  have h7 := real_inner_comm (normalQuarter T (normalPart T f)) T
  have h8 := real_inner_comm (normalQuarter T (normalPart T f)) (normalPart T f)
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hg]
    simp only [normalCoord, normalRot, inner_add_left, real_inner_smul_left, h3, h5, h6, h1]
    ring
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hg]
    simp only [normalCoord, normalRot, inner_add_left, real_inner_smul_left, h8, h3, h4, h5, h7, h2]
    ring

/-- The number depends smoothly on the vectors. -/
theorem contDiff_normalCoord {m : WithTop ℕ∞} {T f g : ℝ → R3} (hT : ContDiff ℝ m T)
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (h0 : ∀ t, T t ≠ 0) :
    ContDiff ℝ m fun t => normalCoord (T t) (f t) (g t) := by
  have h1 := contDiff_normalPart hT hf h0
  have h : (fun t => normalCoord (T t) (f t) (g t)) = fun t =>
      ((⟪g t, normalPart (T t) (f t)⟫_ℝ : ℝ) : ℂ) +
        ((⟪g t, normalQuarter (T t) (normalPart (T t) (f t))⟫_ℝ : ℝ) : ℂ) * Complex.I :=
    funext fun t => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (hg.inner ℝ h1)).add
    ((Complex.ofRealCLM.contDiff.comp (hg.inner ℝ (contDiff_normalQuarter hT h1 h0))).mul
      contDiff_const)

/-- Two transverse fields along a closed curve differ by a number of turns. -/
theorem exists_hasTurns {T f g : ℝ → R3} (hT : Continuous T) (hf : Continuous f) (hg : Continuous g)
    (hT1 : Function.Periodic T 1) (hf1 : Function.Periodic f 1) (hg1 : Function.Periodic g 1)
    (hTf : ∀ t, LinearIndependent ℝ ![T t, f t]) (hTg : ∀ t, LinearIndependent ℝ ![T t, g t]) :
    ∃ k, HasTurns T f g k := by
  have hq : Continuous fun t => normalCoord (T t) (f t) (g t) :=
    (contDiff_normalCoord (contDiff_zero.2 hT) (contDiff_zero.2 hf) (contDiff_zero.2 hg)
      fun t => (hTf t).ne_zero 0).continuous
  have hq0 : ∀ t, normalCoord (T t) (f t) (g t) ≠ 0 := fun t => normalCoord_ne_zero (hTf t) (hTg t)
  obtain ⟨θ, hθ, hθq⟩ : ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, normalCoord (T t) (f t) (g t) =
      ‖normalCoord (T t) (f t) (g t)‖ * Complex.exp (θ t * Complex.I) := by
    obtain ⟨θ, hθ, h⟩ := Braid.exists_continuous_angle (Complex.continuous_re.comp hq)
      (Complex.continuous_im.comp hq) fun t => by
        by_contra! h
        exact hq0 t (Complex.ext h.1 h.2)
    refine ⟨θ, hθ, fun t => ?_⟩
    have e : ‖normalCoord (T t) (f t) (g t)‖ = √((normalCoord (T t) (f t) (g t)).re ^ 2 +
        (normalCoord (T t) (f t) (g t)).im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, e]
      exact (h t).1
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, e]
      exact (h t).2
  have hexp : ∀ t, Complex.exp (θ (t + 1) * Complex.I) = Complex.exp (θ t * Complex.I) := by
    intro t
    have h1 := hθq (t + 1)
    rw [hT1, hf1, hg1] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hq0 t)))
      (h1.symm.trans (hθq t))
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp 0)
  refine ⟨k, θ, hθ, fun t => ?_, fun t => ⟨hTf t, exists_eq_of_normalCoord (hTf t) (hTg t) (hθq t)⟩⟩
  have h := eqOn_of_exp_eq isPreconnected_univ (g := fun t => (θ (t + 1) : ℂ) * Complex.I)
    (h := fun t => (θ t : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I))
    (by fun_prop) (by fun_prop) (fun t _ => by
      rw [hexp t, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]) (mem_univ 0)
    (by simpa using hk) (mem_univ t)
  have h' := congrArg Complex.im h
  simpa using h'

end BareCurves
