/-
The integrals of the kernel of the disc over small circles.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Area
import Canon.FieldTheory.BVBFV.Models.Disc.Cayley
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.SphereLimit
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.Manifold.Integral.Shell

/-!
# The normalisation of the kernel of the disc

* `BVBFV.ClosedDisc.chartSign_eq`: the charts of the disc reverse the orientation.
* `BVBFV.ClosedDisc.tendsto_integral_kernel`: the integrals of the kernel over small circles of
  first points tend to one.
-/

open Filter Module Set
open scoped Manifold ContDiff ComplexConjugate Real Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- In the chart at an interior point the complex coordinate has an antilinear differential. -/
theorem exists_mvfderiv_point {y : ClosedBall (1 + 1)} (hy : (𝓡∂ (1 + 1)).IsInteriorPoint y) :
    ∃ c : ℂ, ∀ v : EuclideanSpace ℝ (Fin (1 + 1)),
      mvfderiv (𝓡∂ (1 + 1)) point y v = c * conj (toComplex v) := by
  obtain ⟨σ, -, -, hσ⟩ := exists_point_extChartAt_symm y
  set φ := extChartAt (𝓡∂ (1 + 1)) y
  have hi : φ y ∈ interior φ.target := by
    obtain ⟨R, hR, hball⟩ :=
      exists_closedBall_subset_interior_target (P := closedDisc univ isClopen_univ) hy
    exact hball (Metric.mem_closedBall_self hR.le)
  have h0 : 0 ≤ φ y 0 := by
    have h := extChartAt_target_subset_range y (interior_subset hi)
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have h1 : 1 + conj (toComplex (φ y)) ≠ 0 := one_add_conj_ne_zero (by rwa [re_toComplex])
  refine ⟨-2 * σ / (1 + conj (toComplex (φ y))) ^ 2, fun v => ?_⟩
  have h2 : (point ∘ φ.symm) =ᶠ[𝓝 (φ y)] fun a => cayley σ (toComplex a) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hi) fun a ha => hσ a (interior_subset ha)
  have h3 := (isLocalDiffeomorphAt_extChartAt_symm y hi).contMDiffAt.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) point (φ.symm (φ y)) :=
    (contMDiff_point _).mdifferentiableAt (by simp)
  have h5 := mfderiv_comp_apply (φ y) h4 h3 v
  have h6 := ((hasFDerivAt_cayley σ h1).comp (φ y)
    toComplex.toContinuousLinearEquiv.hasFDerivAt).congr_of_eventuallyEq h2
  rw [mfderiv_extChartAt_symm_self hi v, mfderiv_eq_fderiv, h6.fderiv,
    φ.left_inv (mem_extChartAt_source y)] at h5
  exact h5.symm

/-- At an interior point the charts of the disc reverse the orientation. -/
theorem frameSign_eq {y : ClosedBall (1 + 1)} (hy : (𝓡∂ (1 + 1)).IsInteriorPoint y) :
    frameSign ((ClosedBall.orientation (1 + 1)).toFun y) (fun i =>
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (1 + 1)))) = -1 := by
  obtain ⟨c, hc⟩ := exists_mvfderiv_point hy
  refine if_neg ?_
  rintro ⟨b, hb, ho⟩
  have h := (ClosedBall.orientation_eq_iff_det_pos y b).1 ho
  rw [det_eq_im_conj_mul, ← mvfderiv_point, ← mvfderiv_point, hb] at h
  have h1 := (congrArg₂ (fun a b => (conj a * b).im) (hc (EuclideanSpace.single 0 1))
    (hc (EuclideanSpace.single 1 1))).symm.trans_gt h
  simp [toComplex_apply] at h1
  nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im]

/-- The part of the gap of the points `a = b + r u` and `b` of a chart which does not depend on
the scale `r`. -/
def polarGap (b : ℂ) (p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) : ℂ :=
  conj (toComplex p.2) * ((conj (toComplex p.1) + b) * ((1 + conj (toComplex p.1)) ^ 2)⁻¹)

theorem contDiffAt_polarGap (b : ℂ)
    {p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))}
    (h : 1 + conj (toComplex p.1) ≠ 0) : ContDiffAt ℝ ∞ (polarGap b) p := by
  have h1 : ContDiff ℝ ∞ fun a => conj (toComplex a) :=
    Complex.conjCLE.contDiff.comp toComplex.contDiff
  exact (h1.comp contDiff_snd).contDiffAt.mul
    (((h1.comp contDiff_fst).contDiffAt.add contDiffAt_const).mul
      (((contDiffAt_const.add (h1.comp contDiff_fst).contDiffAt).pow 2).inv (pow_ne_zero 2 h)))

theorem polarGap_ne_zero {b : ℂ} (hb : 0 ≤ b.re)
    {p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))}
    (h1 : 0 < p.1 0) (h2 : p.2 ≠ 0) : polarGap b p ≠ 0 := by
  have h3 : 1 + conj (toComplex p.1) ≠ 0 := one_add_conj_ne_zero (by rw [re_toComplex]; exact h1.le)
  refine mul_ne_zero ((map_ne_zero _).2 ((map_ne_zero_iff _ toComplex.injective).2 h2))
    (mul_ne_zero (fun h => ?_) (inv_ne_zero (pow_ne_zero 2 h3)))
  have h4 := congrArg Complex.re h
  rw [Complex.add_re, Complex.conj_re, re_toComplex, Complex.zero_re] at h4
  linarith

/-- The gap on a small circle is a multiple of its polar part. -/
theorem gap_chartPoint_add {s : ℂ} (hs : s * s = 1) (hs' : conj s = s)
    {b u : EuclideanSpace ℝ (Fin (1 + 1))} {r : ℝ} (ha : 0 ≤ (b + r • u) 0) (hb : 0 ≤ b 0) :
    gap (cayley s (toComplex (b + r • u)), cayley s (toComplex b)) =
      ((4 / Complex.normSq (1 + toComplex b) * r : ℝ) : ℂ) * s *
        polarGap (toComplex b) (b + r • u, u) := by
  have h1 : 1 + conj (toComplex (b + r • u)) ≠ 0 := one_add_conj_ne_zero (by rwa [re_toComplex])
  have h2 : 1 + conj (toComplex b) ≠ 0 := one_add_conj_ne_zero (by rwa [re_toComplex])
  rw [gap_cayley hs hs' h1 h2, polarGap]
  have h4 : conj (toComplex (b + r • u)) - conj (toComplex b) = r * conj (toComplex u) := by
    rw [map_add, map_smul, map_add, add_sub_cancel_left, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
  rw [h4]
  push_cast
  ring

/-- The pair of a point of a chart and of the point with coordinates `b`. -/
def chartPair (s : ℂ) (b : EuclideanSpace ℝ (Fin (1 + 1)))
    (p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) : ℂ × ℂ :=
  (cayley s (toComplex p.1), cayley s (toComplex b))

theorem contDiffAt_chartPair (s : ℂ) (b : EuclideanSpace ℝ (Fin (1 + 1)))
    {p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))}
    (h : 1 + conj (toComplex p.1) ≠ 0) : ContDiffAt ℝ ∞ (chartPair s b) p :=
  ((contDiffAt_cayley s h).comp p (toComplex.contDiff.comp contDiff_fst).contDiffAt).prodMk
    contDiffAt_const

/-- The kernel on small circles about the point with coordinates `b`, extended to the radius
zero. -/
def polarKernel (s : ℂ) (b : EuclideanSpace ℝ (Fin (1 + 1)))
    (p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) :
    EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (Complex.argDeriv (polarGap (toComplex b)) p -
    sweep (chartPair s b p) ∘L fderiv ℝ (chartPair s b) p)

theorem continuousAt_polarKernel (s : ℂ) {b : EuclideanSpace ℝ (Fin (1 + 1))} (hb : 0 ≤ b 0)
    {p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))}
    (h1 : 0 < p.1 0) (h2 : p.2 ≠ 0) : ContinuousAt (polarKernel s b) p := by
  have h3 : 1 + conj (toComplex p.1) ≠ 0 := one_add_conj_ne_zero (by rw [re_toComplex]; exact h1.le)
  have h4 := Complex.contDiffAt_argDeriv (contDiffAt_polarGap (toComplex b) h3)
    (polarGap_ne_zero (by rwa [re_toComplex]) h1 h2)
  have h5 := contDiffAt_chartPair s b h3
  have h6 : ContDiffAt ℝ ∞ (fderiv ℝ (chartPair s b)) p := h5.fderiv_right (by simp)
  exact (h4.continuousAt.sub ((sweep.continuous.continuousAt.comp h5.continuousAt).clm_comp
    h6.continuousAt)).const_smul (2 * π)⁻¹

/-- The coordinates of the points of a small circle and their directions. -/
def polarPair (b : EuclideanSpace ℝ (Fin (1 + 1)))
    (q : ℝ × EuclideanSpace ℝ (Fin (1 + 1))) :
    EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)) :=
  (b + q.1 • q.2, q.2)

theorem contDiff_polarPair (b : EuclideanSpace ℝ (Fin (1 + 1))) : ContDiff ℝ ∞ (polarPair b) :=
  (contDiff_const.add (contDiff_fst.smul contDiff_snd)).prodMk contDiff_snd

/-- At a positive radius the polar kernel is the kernel. -/
theorem planeKernel_fderiv_eq {s : ℂ} (hs : s * s = 1) (hs' : conj s = s)
    {b u : EuclideanSpace ℝ (Fin (1 + 1))} (hb : 0 ≤ b 0) {r : ℝ} (hr : 0 < r)
    (h1 : 0 < (b + r • u) 0) (h2 : u ≠ 0) (d : EuclideanSpace ℝ (Fin (1 + 1))) :
    planeKernel (chartPair s b (polarPair b (r, u)))
        (fderiv ℝ (fun v => chartPair s b (polarPair b (r, v))) u d) =
      polarKernel s b (polarPair b (r, u)) (fderiv ℝ (fun v => polarPair b (r, v)) u d) := by
  obtain ⟨L, hLe⟩ : ∃ L : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin (1 + 1)) ×
      EuclideanSpace ℝ (Fin (1 + 1)), L = fun v => polarPair b (r, v) := ⟨_, rfl⟩
  have hLu : L u = (b + r • u, u) := by rw [hLe]; rfl
  have h3 : 1 + conj (toComplex (L u).1) ≠ 0 :=
    one_add_conj_ne_zero (by rw [re_toComplex, hLu]; exact h1.le)
  have h4 : 1 + conj (toComplex b) ≠ 0 := one_add_conj_ne_zero (by rwa [re_toComplex])
  have h5 : 1 + toComplex b ≠ 0 := fun h => h4 (by rw [← map_one conj, ← map_add, h, map_zero])
  have hL : DifferentiableAt ℝ L u := by
    rw [hLe]
    exact ((contDiff_polarPair b).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) u
  have hH : DifferentiableAt ℝ (chartPair s b) (L u) :=
    (contDiffAt_chartPair s b h3).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (polarGap (toComplex b)) (L u) :=
    (contDiffAt_polarGap (toComplex b) h3).differentiableAt (by simp)
  have hG0 : polarGap (toComplex b) (L u) ≠ 0 :=
    polarGap_ne_zero (by rwa [re_toComplex]) (by rwa [hLu]) (by rwa [hLu])
  have e1 : fderiv ℝ (fun v => chartPair s b (L v)) u =
      fderiv ℝ (chartPair s b) (L u) ∘L fderiv ℝ L u :=
    fderiv_comp u hH hL
  have e2 : Complex.argDeriv (fun v => gap (chartPair s b (L v))) u =
      Complex.argDeriv gap (chartPair s b (L u)) ∘L fderiv ℝ (fun v => chartPair s b (L v)) u :=
    Complex.argDeriv_comp (contDiff_gap.differentiable (by simp) _) (hH.comp u hL)
  have e3 : Complex.argDeriv (fun v => polarGap (toComplex b) (L v)) u =
      Complex.argDeriv (polarGap (toComplex b)) (L u) ∘L fderiv ℝ L u :=
    Complex.argDeriv_comp hG hL
  have hc : ((4 / Complex.normSq (1 + toComplex b) * r : ℝ) : ℂ) * s ≠ 0 := by
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have hn := Complex.normSq_pos.2 h5
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) hs0
  have e4 : Complex.argDeriv (fun v => gap (chartPair s b (L v))) u =
      Complex.argDeriv (fun v => polarGap (toComplex b) (L v)) u := by
    refine Eq.trans (Complex.argDeriv_congr ?_) (Complex.argDeriv_const_mul
      (f := fun v => polarGap (toComplex b) (L v)) (hG.comp u hL) hc hG0)
    have h6 : Continuous fun v : EuclideanSpace ℝ (Fin (1 + 1)) => (b + r • v) 0 := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h6).mem_nhds h1] with v hv
    rw [hLe]
    exact gap_chartPoint_add hs hs' (le_of_lt hv) hb
  have e5 : fderiv ℝ (fun v => chartPair s b (polarPair b (r, v))) u =
      fderiv ℝ (fun v => chartPair s b (L v)) u := by rw [hLe]
  rw [show polarPair b (r, u) = L u by rw [hLe], e5, ← hLe]
  have e6 := DFunLike.congr_fun (e2.symm.trans (e4.trans e3)) d
  have e7 := DFunLike.congr_fun e1 d
  show (2 * π)⁻¹ * (Complex.argDeriv gap (chartPair s b (L u))
      (fderiv ℝ (fun v => chartPair s b (L v)) u d) -
    sweep (chartPair s b (L u)) (fderiv ℝ (fun v => chartPair s b (L v)) u d)) =
    (2 * π)⁻¹ * (Complex.argDeriv (polarGap (toComplex b)) (L u) (fderiv ℝ L u d) -
      sweep (chartPair s b (L u)) (fderiv ℝ (chartPair s b) (L u) (fderiv ℝ L u d)))
  rw [show fderiv ℝ (chartPair s b) (L u) (fderiv ℝ L u d) =
    fderiv ℝ (fun v => chartPair s b (L v)) u d from e7.symm]
  exact congrArg (fun t => (2 * π)⁻¹ * (t - _)) e6

/-- At the radius zero the polar kernel is the opposite of the rotation form. -/
theorem polarKernel_zero (s : ℂ) {b u : EuclideanSpace ℝ (Fin (1 + 1))} (hb : 0 < b 0)
    (hu : ‖u‖ = 1) (d : EuclideanSpace ℝ (Fin (1 + 1))) :
    polarKernel s b (polarPair b (0, u)) (fderiv ℝ (fun v => polarPair b (0, v)) u d) =
      -((2 * π)⁻¹ * (conj (toComplex u) * toComplex d).im) := by
  obtain ⟨L, hLe⟩ : ∃ L : EuclideanSpace ℝ (Fin (1 + 1)) → EuclideanSpace ℝ (Fin (1 + 1)) ×
      EuclideanSpace ℝ (Fin (1 + 1)), L = fun v => polarPair b (0, v) := ⟨_, rfl⟩
  have hLv : ∀ v, L v = (b, v) := fun v => by simp [hLe, polarPair]
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have h3 : 1 + conj (toComplex (L u).1) ≠ 0 :=
    one_add_conj_ne_zero (by rw [re_toComplex, hLv]; exact hb.le)
  have hL : DifferentiableAt ℝ L u := by
    rw [hLe]
    exact ((contDiff_polarPair b).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) u
  have hH : DifferentiableAt ℝ (chartPair s b) (L u) :=
    (contDiffAt_chartPair s b h3).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (polarGap (toComplex b)) (L u) :=
    (contDiffAt_polarGap (toComplex b) h3).differentiableAt (by simp)
  have e1 : fderiv ℝ (chartPair s b) (L u) ∘L fderiv ℝ L u = 0 := by
    refine (fderiv_comp u hH hL).symm.trans ?_
    rw [show chartPair s b ∘ L = fun _ => (cayley s (toComplex b), cayley s (toComplex b)) from
      funext fun v => by rw [Function.comp_apply, hLv]; rfl, fderiv_fun_const]
    rfl
  have hc : (conj (toComplex b) + toComplex b) * ((1 + conj (toComplex b)) ^ 2)⁻¹ ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) (inv_ne_zero (pow_ne_zero 2 (by rwa [hLv] at h3)))
    have h4 := congrArg Complex.re h
    rw [Complex.add_re, Complex.conj_re, re_toComplex, Complex.zero_re] at h4
    linarith
  have e3 : Complex.argDeriv (polarGap (toComplex b)) (L u) ∘L fderiv ℝ L u =
      -Complex.argDeriv toComplex u := by
    refine (Complex.argDeriv_comp hG hL).symm.trans ?_
    rw [← Complex.argDeriv_conj, ← Complex.argDeriv_const_mul (f := fun v => conj (toComplex v))
      (Complex.conjCLE.differentiableAt.comp u toComplex.differentiable.differentiableAt) hc
      ((map_ne_zero _).2 ((map_ne_zero_iff _ toComplex.injective).2 hu0))]
    refine congrArg (fun f => Complex.argDeriv f u) (funext fun v => ?_)
    rw [hLv]
    exact mul_comm _ _
  have e4 : Complex.argDeriv toComplex u d = (conj (toComplex u) * toComplex d).im := by
    have h5 : fderiv ℝ toComplex u d = toComplex d :=
      DFunLike.congr_fun toComplex.toContinuousLinearEquiv.fderiv d
    rw [Complex.argDeriv_apply, h5, Complex.inv_def, Complex.normSq_eq_norm_sq, toComplex.norm_map,
      hu, one_pow, inv_one, Complex.ofReal_one, mul_one]
  rw [show polarPair b (0, u) = L u by rw [hLe], ← hLe]
  have e5 := DFunLike.congr_fun e1 d
  have e6 := DFunLike.congr_fun e3 d
  show (2 * π)⁻¹ * (Complex.argDeriv (polarGap (toComplex b)) (L u) (fderiv ℝ L u d) -
      sweep (chartPair s b (L u)) (fderiv ℝ (chartPair s b) (L u) (fderiv ℝ L u d))) = _
  rw [show fderiv ℝ (chartPair s b) (L u) (fderiv ℝ L u d) = 0 from e5, map_zero, sub_zero,
    show Complex.argDeriv (polarGap (toComplex b)) (L u) (fderiv ℝ L u d) =
      -Complex.argDeriv toComplex u d from e6, e4, mul_neg]

/-- The polar kernel as a form. -/
def polarForm (s : ℂ) (b : EuclideanSpace ℝ (Fin (1 + 1)))
    (p : EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) :
    (EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) ℝ (0 : Fin 1)
    (polarKernel s b p)

/-- The differential of the restriction of a function to the circle. -/
theorem mfderiv_comp_coe_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : EuclideanSpace ℝ (Fin (1 + 1)) → V}
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    (hg : DifferentiableAt ℝ g v) (w : TangentSpace (𝓡 1) v) :
    mfderiv (𝓡 1) 𝓘(ℝ, V)
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 => g v) v w =
      fderiv ℝ g v (mvfderiv (𝓡 1) (Subtype.val :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 →
          EuclideanSpace ℝ (Fin (1 + 1))) v w) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have h := mfderiv_comp_apply v hg.mdifferentiableAt
    ((contMDiff_coe_sphere (n := 1) (m := ∞) v).mdifferentiableAt (by simp)) w
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- The polar form pulled back to the unit circle. -/
theorem pullback_polarForm_apply (s : ℂ) (b : EuclideanSpace ℝ (Fin (1 + 1))) (r : ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) (w : Fin 1 → TangentSpace (𝓡 1) v) :
    Manifold.pullback (𝓡 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)))
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 => polarPair b (r, v))
        (polarForm s b) v w =
      polarKernel s b (polarPair b (r, v)) (fderiv ℝ (fun u => polarPair b (r, u)) v
        (mvfderiv (𝓡 1) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 →
          EuclideanSpace ℝ (Fin (1 + 1))) v (w 0))) := by
  rw [← mfderiv_comp_coe_sphere (g := fun u => polarPair b (r, u)) v
    (((contDiff_polarPair b).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)]
  rfl

/-- At the radius zero the polar form is the opposite of the rotation form. -/
theorem pullback_polarForm_zero (s : ℂ) {b : EuclideanSpace ℝ (Fin (1 + 1))} (hb : 0 < b 0) :
    Manifold.pullback (𝓡 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)))
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 => polarPair b (0, v))
        (polarForm s b) =
      (-1 : ℝ) • pullback (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) turn := by
  funext v
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [pullback_polarForm_apply, polarKernel_zero s hb (mem_sphere_zero_iff_norm.1 v.2)]
  refine (neg_one_mul _).symm.trans (congrArg (-1 * ·)
    (Eq.trans ?_ (turn_sphereInclusion v w).symm))
  rw [det_eq_im_conj_mul]
  rfl

variable {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)} (hs : IsClopen s)

/-- The sign of the charts of the disc at interior points. -/
theorem chartSign_eq {y : (closedDisc s hs).M} (hy : (𝓡∂ (1 + 1)).IsInteriorPoint y) :
    chartSign (closedDisc s hs) y = -1 :=
  frameSign_eq hy

/-- The kernel on the pairs of points of the polarised disc. -/
def propagator : (closedDisc s hs).PairForm 1 :=
  kernel

/-- **The normalisation of the kernel.** -/
theorem tendsto_integral_kernel {y : (closedDisc s hs).M} (hy : (𝓡∂ (1 + 1)).IsInteriorPoint y) :
    Tendsto (fun r => chartSign (closedDisc s hs) y *
      Manifold.integral (𝓡 1) (Manifold.sphereOrientation 1)
        (Manifold.pullback (𝓡 1) ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1)))
          (spherePair (closedDisc s hs) y r) (propagator hs)))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨R, hR, hball⟩ := exists_closedBall_subset_interior_target hy
  obtain ⟨σ, hσ, hσ', hpt⟩ := exists_point_extChartAt_symm y
  set φ := extChartAt (𝓡∂ (1 + 1)) y with hφ
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin (1 + 1)), b = φ y := ⟨_, rfl⟩
  rw [← hb] at hball
  have hδ : 0 < R / 2 := half_pos hR
  -- the points of the small circles
  have hpos : ∀ a ∈ Metric.closedBall b (R / 2), 0 < a 0 := fun a ha => by
    have h1 : a - EuclideanSpace.single 0 (R / 2) ∈ Metric.closedBall b R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at ha ⊢
      rw [sub_right_comm]
      refine (norm_sub_le _ _).trans ?_
      rw [PiLp.norm_single, Real.norm_of_nonneg hδ.le]
      linarith
    have h2 := extChartAt_target_subset_range y (interior_subset (hball h1))
    rw [range_modelWithCornersEuclideanHalfSpace] at h2
    have h3 : 0 ≤ a 0 - R / 2 := by simpa using h2
    linarith
  have hmem : ∀ r ∈ Icc 0 (R / 2), ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
      b + r • (v : EuclideanSpace ℝ (Fin (1 + 1))) ∈ Metric.closedBall b (R / 2) := fun r hr v => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hb0 : 0 < b 0 := hpos b (Metric.mem_closedBall_self hδ.le)
  have hne : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
      (v : EuclideanSpace ℝ (Fin (1 + 1))) ≠ 0 := fun v => ne_zero_of_mem_unit_sphere v
  -- the limit of the polar form
  have hQ : ContinuousOn (polarForm σ b) {p | 0 < p.1 0 ∧ p.2 ≠ 0} := fun p hp =>
    ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).continuous.continuousAt.comp
      (continuousAt_polarKernel σ hb0.le hp.1 hp.2)).continuousWithinAt
  have hlim := continuousOn_integral_pullback_sphere (k := 1) finrank_euclideanSpace_fin.symm
    (contDiff_polarPair b) hQ (δ := R / 2) fun r hr v => ⟨hpos _ (hmem r hr v), hne v⟩
  have hlim0 := (hlim 0 (left_mem_Icc.2 hδ.le)).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioc_mem_nhdsGT hδ) Ioc_subset_Icc_self : Icc 0 (R / 2) ∈ 𝓝[>] (0 : ℝ))
  have h0 : Manifold.integral (𝓡 1) (sphereOrientation 1) (Manifold.pullback (𝓡 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1)))
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 => polarPair b (0, v))
      (polarForm σ b)) = -1 := by
    rw [pullback_polarForm_zero σ hb0, integral_smul_top _ finrank_euclideanSpace_fin.symm,
      integral_turn, smul_eq_mul, mul_one]
  have hfin := hlim0.tendsto.const_mul (-1 : ℝ)
  rw [h0, neg_one_mul, neg_neg] at hfin
  refine hfin.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hδ, eventually_contMDiff_spherePair hy] with r hr hsp
  rw [chartSign_eq hs hy]
  refine congrArg (fun t => -1 * Manifold.integral (𝓡 1) (sphereOrientation 1) t) ?_
  funext v
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (pullback_polarForm_apply σ b r v w).trans ?_
  have hrI : r ∈ Icc 0 (R / 2) := ⟨hr.1.le, hr.2⟩
  have hav := hpos _ (hmem r hrI v)
  have hF : pointPair ∘ spherePair (closedDisc s hs) y r =
      fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 =>
        chartPair σ b (polarPair b (r, v)) := by
    funext v
    refine Prod.ext ?_ ?_
    · show point (φ.symm (φ y + r • (v : EuclideanSpace ℝ (Fin (1 + 1))))) = _
      rw [← hb]
      exact hpt _ (interior_subset (hball (Metric.closedBall_subset_closedBall (by linarith)
        (hmem r hrI v))))
    · have hy0 : φ.symm b = y := by
        rw [hb]
        exact φ.left_inv (mem_extChartAt_source y)
      exact (congrArg point hy0).symm.trans
        (hpt b (interior_subset (hball (Metric.mem_closedBall_self hR.le))))
  have hd : DifferentiableAt ℝ (fun u => chartPair σ b (polarPair b (r, u)))
      (v : EuclideanSpace ℝ (Fin (1 + 1))) :=
    DifferentiableAt.comp (g := chartPair σ b) (f := fun u => polarPair b (r, u)) _
      ((contDiffAt_chartPair σ b (p := polarPair b (r, v)) (one_add_conj_ne_zero (by
        rw [re_toComplex]
        exact hav.le))).differentiableAt (by simp))
      (((contDiff_polarPair b).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)
  rw [← planeKernel_fderiv_eq hσ hσ' hb0.le hr.1 hav (hne v), ← mfderiv_comp_coe_sphere v hd, ← hF]
  have h1 := mfderiv_comp_apply v ((contMDiff_pointPair _).mdifferentiableAt (by simp))
    (hsp.1.mdifferentiableAt (x := v) (by simp)) (w 0)
  exact congrArg₂ (fun (q t : ℂ × ℂ) => planeKernel q t) (congrFun hF v).symm h1

end BVBFV.ClosedDisc
