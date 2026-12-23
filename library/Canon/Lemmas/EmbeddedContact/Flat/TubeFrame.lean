/-
Frames in the coordinates of a contact tube.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameAlgebra
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrame.Basic

/-!
# Frames in a contact tube

In the coordinates near a closed orbit in which a contact form is `(1 - H) dt + (x dy - y dx) / 2`
we consider frames that are orthonormal for this form, and the almost complex structure that is left
multiplication by the Reeb field in such a frame.

## Main definitions

* `EmbeddedContact.Flat.stdFrame`: the coordinate vectors.
* `EmbeddedContact.Flat.tubeArea`: the derivative of the contact form.
* `EmbeddedContact.Flat.IsTubeFrame ρ H e v`: the frame `e` is orthonormal, and `v` are the
  components of the Reeb field.

## Main results

* `EmbeddedContact.Flat.IsTubeFrame.fderiv_frameMul`: the structure determines the linearised flow.
-/

open Complex Matrix Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

/-! ### The Reeb field -/

theorem gradient_eq_fibreGradient {H : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℂ) :
    gradient (fun w => H (p.1, w)) p.2 = fibreGradient (fderiv ℝ H p) := by
  have h2 (w : ℂ) : w = ⟪w, 1⟫ • 1 + ⟪w, I⟫ • I :=
    Complex.ext (by simp [Complex.inner]) (by simp [Complex.inner])
  refine (h2 _).trans ?_
  rw [inner_gradient hH, inner_gradient hH]
  rfl

/-- The Reeb vector, from the value and the derivative of the function `H` of a contact tube. -/
def reebVec (x : ℂ × ℝ × (ℝ × ℂ →L[ℝ] ℝ)) : ℝ × ℂ :=
  (1 - x.2.1 + x.2.2 (0, x.1) / 2)⁻¹ • (1, I * fibreGradient x.2.2)

theorem reebField_eq {H : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℂ) :
    reebField H p = reebVec (p.2, H p, fderiv ℝ H p) := by
  rw [reebField, ← real_inner_comm, inner_gradient hH, gradient_eq_fibreGradient hH]
  rfl

theorem eventually_contDiffAt_reebVec : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ reebVec x := by
  have h1 : ContDiff ℝ ∞ fun x : ℂ × ℝ × (ℝ × ℂ →L[ℝ] ℝ) => 1 - x.2.1 + x.2.2 (0, x.1) / 2 := by
    fun_prop
  have h2 : ContDiff ℝ ∞ fun x : ℂ × ℝ × (ℝ × ℂ →L[ℝ] ℝ) => ((1 : ℝ), I * fibreGradient x.2.2) := by
    fun_prop
  filter_upwards [h1.continuous.continuousAt.eventually_ne (y := 0) (by simp)] with x hx
  exact (h1.contDiffAt.inv hx).smul h2.contDiffAt

theorem reebField_axis {H : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H) {t : ℝ} (h0 : H (t, 0) = 0)
    (h1 : fderiv ℝ H (t, 0) = 0) : reebField H (t, 0) = (1, 0) := by
  rw [reebField_eq hH, h0, h1]
  simp [reebVec]

/-! ### The area form -/

theorem contDiff_tubeArea : ContDiff ℝ ∞ tubeArea := by
  unfold tubeArea
  fun_prop

theorem tubeArea_self (l : ℝ × ℂ →L[ℝ] ℝ) (u : ℝ × ℂ) : tubeArea l u u = 0 := by
  rw [tubeArea_apply]
  simp [Complex.inner]
  ring

/-- Linear maps are determined by their values on the coordinate vectors. -/
theorem apply_eq_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ × ℂ →L[ℝ] V)
    (w : ℝ × ℂ) : f w = w.1 • f (1, 0) + w.2.re • f (0, 1) + w.2.im • f (0, I) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- The Reeb field spans the kernel of the area form. -/
theorem tubeArea_reebField {H : ℝ × ℂ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℂ) :
    tubeArea (fderiv ℝ H p) (reebField H p) = 0 := by
  rw [reebField_eq hH]
  generalize fderiv ℝ H p = l
  refine ContinuousLinearMap.ext fun w => ?_
  rw [reebVec, map_smul, _root_.smul_apply, tubeArea_apply, apply_eq_sum l (1, _),
    apply_eq_sum l w]
  simp [fibreGradient, Complex.inner]
  right
  ring

/-! ### The structure of a frame -/

/-- The coordinate vectors. -/
def stdFrame : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, I)]

theorem frameSum_vec (R : ℝ × ℂ) (c : Fin 3 → ℝ) :
    frameSum ![R, (0, 1), (0, I)] c = c 0 • R + (0, c 1 + c 2 * I) := by
  rw [frameSum_apply, Fin.sum_univ_three]
  simp [add_assoc]

theorem isInvertible_frameSum_vec {R : ℝ × ℂ} (h0 : R.1 ≠ 0) :
    (frameSum ![R, (0, 1), (0, I)]).IsInvertible := by
  have h1 : Function.Injective (frameSum ![R, (0, 1), (0, I)]) :=
    (injective_iff_map_eq_zero _).2 fun c hc => by
      rw [frameSum_vec] at hc
      have h2 : c 0 = 0 := (mul_eq_zero.1 (by simpa using congrArg Prod.fst hc)).resolve_right h0
      rw [h2, zero_smul, zero_add, Prod.mk_eq_zero, Complex.ext_iff] at hc
      ext i
      fin_cases i
      exacts [h2, by simpa using hc.2.1, by simpa using hc.2.2]
  exact ⟨(LinearEquiv.ofBijective (frameSum ![R, (0, 1), (0, I)]).toLinearMap
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      h1⟩).toContinuousLinearEquiv, rfl⟩

theorem frameSum_stdFrame (c : Fin 3 → ℝ) : frameSum stdFrame c = (c 0, c 1 + c 2 * I) :=
  (frameSum_vec (1, 0) c).trans (by simp)

theorem isInvertible_frameSum_stdFrame : (frameSum stdFrame).IsInvertible :=
  isInvertible_frameSum_vec (R := (1, 0)) one_ne_zero

theorem eventually_isInvertible : ∀ᶠ x in 𝓝 stdFrame, (frameSum x).IsInvertible := by
  obtain ⟨L, hL⟩ := isInvertible_frameSum_stdFrame
  exact contDiff_frameSum.continuous.continuousAt.eventually_mem
    (hL ▸ ContinuousLinearEquiv.nhds L)

theorem contDiff_dotProduct : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 ⬝ᵥ x.2 :=
  ContDiff.sum fun i _ => by fun_prop

theorem contDiff_crossProduct : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 ⨯₃ x.2 := by
  simp_rw [cross_apply]
  refine contDiff_pi.2 fun k => ?_
  fin_cases k <;> simp <;> fun_prop

/-- The structure depends smoothly on the frame. -/
theorem contDiffAt_frameMul {x : (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ)}
    (hx : (frameSum x.1).IsInvertible) :
    ContDiffAt ℝ ∞ (fun x : (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ) => frameMul x.1 x.2) x := by
  have h1 : IsOpen {x : (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ) | (frameSum x.1).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (contDiff_frameSum.continuous.comp continuous_fst)
  refine ContDiffOn.contDiffAt (contDiffOn_clm_apply.2 fun w => ?_) (h1.mem_nhds hx)
  have h2 : ContDiffOn ℝ ∞
      (fun x : (Fin 3 → ℝ × ℂ) × (Fin 3 → ℝ) => (x.2, (frameSum x.1).inverse w.2))
      {x | (frameSum x.1).IsInvertible} := fun x hx => (contDiffAt_snd.prodMk
    ((hx.contDiffAt_map_inverse.comp x (contDiff_frameSum.comp contDiff_fst).contDiffAt).clm_apply
      contDiffAt_const)).contDiffWithinAt
  exact (contDiff_dotProduct.comp_contDiffOn h2).neg.prodMk
    ((contDiff_frameSum.comp contDiff_fst).contDiffOn.clm_apply
      ((contDiff_const.smul contDiff_snd).contDiffOn.add
        (contDiff_crossProduct.comp_contDiffOn h2)))

/-- The structure of the coordinate vectors. -/
theorem frameMul_stdFrame (a b : ℝ) (w : ℂ) :
    frameMul stdFrame ![1, 0, 0] (a, b, w) = (-b, a, I * w) := by
  have h1 : (b, w) = frameSum stdFrame ![b, w.re, w.im] := by
    rw [frameSum_stdFrame]
    simp
  rw [h1, frameMul_apply isInvertible_frameSum_stdFrame, frameSum_stdFrame]
  refine Prod.ext (by simp) (Prod.ext (by simp [cross_apply]) ?_)
  simp [cross_apply, Complex.ext_iff]

namespace IsTubeFrame

variable {ρ : ℝ} {H : ℝ × ℂ → ℝ} {e : ℝ × ℂ → Fin 3 → ℝ × ℂ} {v : ℝ × ℂ → Fin 3 → ℝ}
  (h : IsTubeFrame ρ H e v) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
include h hp

theorem contDiffAt_frameMul : ContDiffAt ℝ ∞ (fun q => frameMul (e q) (v q)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q => (e q, v q)) p :=
    (h.contDiffAt p hp).1.prodMk (h.contDiffAt p hp).2
  have h2 := Flat.contDiffAt_frameMul (x := (e p, v p)) (h.isInvertible p hp)
  exact h2.comp p h1

theorem frameMul_reebField : frameMul (e p) (v p) (0, reebField H p) = (-1, 0) := by
  rw [← h.frameSum_eq p hp, frameMul_apply (h.isInvertible p hp), h.dotProduct_self p hp, zero_smul,
    zero_add, cross_self, map_zero]

theorem frameMul_gradient (hH : ContDiff ℝ ∞ H) :
    (frameMul (e p) (v p) (0, 1, I * fibreGradient (fderiv ℝ H p))).2 = 0 := by
  have h1 := h.frameMul_reebField hp
  rw [reebField, gradient_eq_fibreGradient hH] at h1
  set a := (1 - H p + ⟪p.2, fibreGradient (fderiv ℝ H p)⟫ / 2)⁻¹
  have h2 : ((0 : ℝ), a • ((1 : ℝ), I * fibreGradient (fderiv ℝ H p))) =
      a • (0, 1, I * fibreGradient (fderiv ℝ H p)) := by simp
  rw [h2, map_smul] at h1
  have h3 : a ≠ 0 := fun ha => by
    rw [ha, zero_smul] at h1
    exact absurd (congrArg Prod.fst h1) (by simp)
  exact (smul_eq_zero.1 (congrArg Prod.snd h1)).resolve_left h3

theorem reebField_ne_zero : (reebField H p).1 ≠ 0 := by
  intro h1
  have h2 : reebField H p = 0 := by
    rw [reebField, Prod.smul_fst, smul_eq_mul, mul_one] at h1
    rw [reebField, h1, zero_smul]
  have h3 := h.frameMul_reebField hp
  rw [h2, Prod.mk_zero_zero, map_zero] at h3
  exact absurd (congrArg Prod.fst h3) (by simp)

end IsTubeFrame

/-- The derivative of a structure that takes the vectors `(0, 1, i n)` to multiples of `∂s`. -/
theorem fderiv_apply_of_eq_zero {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {n : ℝ × ℂ → ℂ} {p : ℝ × ℂ}
    (hK : DifferentiableAt ℝ K p) (hn : DifferentiableAt ℝ n p)
    (h : ∀ᶠ q in 𝓝 p, (K q (0, 1, I * n q)).2 = 0) (u : ℝ × ℂ) :
    (fderiv ℝ K p u (0, 1, 0)).2 =
      -(K p (0, 0, I * fderiv ℝ n p u)).2 - (fderiv ℝ K p u (0, 0, I * n p)).2 := by
  have h1 : HasFDerivAt (fun q => ((0 : ℝ), (1 : ℝ), I * n q)) _ p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk ((hasFDerivAt_const (1 : ℝ) p).prodMk
      (hn.hasFDerivAt.const_mul I))
  have h2 := (hK.hasFDerivAt.clm_apply h1).snd
  have h3 := congrArg (· u) (h2.unique ((hasFDerivAt_const (0 : ℝ × ℂ) p).congr_of_eventuallyEq h))
  have h4 : ((0 : ℝ), (1 : ℝ), I * n p) = (0, 1, 0) + (0, 0, I * n p) := by simp
  have h5 : (K p (0, 0, I * fderiv ℝ n p u)).2 + ((fderiv ℝ K p u (0, 1, 0)).2 +
      (fderiv ℝ K p u (0, 0, I * n p)).2) = 0 := by
    refine Eq.trans ?_ h3
    rw [← Prod.snd_add (fderiv ℝ K p u _), ← map_add, ← h4]
    rfl
  rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_comm]
  exact h5

/-- The Reeb field on the axis. -/
theorem IsTubeFrame.field_axis {s : ℝ} {H : ℝ × ℂ → ℝ} {e : ℝ × ℂ → Fin 3 → ℝ × ℂ}
    {v : ℝ × ℂ → Fin 3 → ℝ} (h : IsTubeFrame s H e v) (hs : 0 < s) (hH : ContDiff ℝ ∞ H) {t : ℝ}
    (h0 : H (t, 0) = 0) (h1 : fderiv ℝ H (t, 0) = 0) (he : e (t, 0) = stdFrame) :
    v (t, 0) = ![1, 0, 0] := by
  have h2 := h.frameSum_eq (t, 0) (by simpa using hs)
  rw [reebField_axis hH h0 h1, he] at h2
  obtain ⟨L, hL⟩ := isInvertible_frameSum_stdFrame
  refine L.injective ?_
  change (L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ) _ = (L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ) _
  rw [hL, h2, frameSum_stdFrame]
  simp

/-- The linearised flow of the structure on the axis. -/
theorem IsTubeFrame.fderiv_frameMul {s : ℝ} {H : ℝ × ℂ → ℝ} {e : ℝ × ℂ → Fin 3 → ℝ × ℂ}
    {v : ℝ × ℂ → Fin 3 → ℝ} (h : IsTubeFrame s H e v) (hs : 0 < s) (hH : ContDiff ℝ ∞ H)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) {t : ℝ} (he : e (t, 0) = stdFrame)
    (hv : v (t, 0) = ![1, 0, 0]) (w : ℂ) :
    (fderiv ℝ (fun q => frameMul (e q) (v q)) (t, 0) (0, w) (0, 1, 0)).2.2 = hessian H t w := by
  have hp : ‖((t, 0) : ℝ × ℂ).2‖ < s := by simpa using hs
  have h2 : HasFDerivAt (fun q => fibreGradient (fderiv ℝ H q))
      ((hessian H t).comp (.snd ℝ ℝ ℂ)) (t, 0) :=
    (hasFDerivAt_gradient hH h1 t).congr_of_eventuallyEq
      (.of_forall fun q => (gradient_eq_fibreGradient hH q).symm)
  have h3 := fderiv_apply_of_eq_zero ((h.contDiffAt_frameMul hp).differentiableAt (by simp))
    h2.differentiableAt (by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
      exact h.frameMul_gradient hq hH) (0, w)
  rw [h2.fderiv, h1, map_zero, mul_zero, he, hv, frameMul_stdFrame] at h3
  have h4 := congrArg Prod.snd h3
  rw [Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero] at h4
  refine h4.trans ?_
  change -(I * (I * hessian H t w)) - 0 = _
  rw [← mul_assoc, I_mul_I]
  ring

end EmbeddedContact.Flat
