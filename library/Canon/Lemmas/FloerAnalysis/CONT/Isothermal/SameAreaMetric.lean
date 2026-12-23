/-
The Hermitian metric of a pulled back area form.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.WirtingerMap
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The Hermitian metric of a pulled back area form

Let `h : T → S` be a smooth map of Riemann surfaces with positive determinant everywhere, and `g`
a Hermitian metric of `S`, with area form `η(v, w) = g(i v, w)`.  Then `T` has a Hermitian metric
with the area form `h^* η`, namely `(v, w) ↦ η(dh v, dh (i w))`.  This gives every complex
structure of the same surface and orientation the metric with the same area form.

## Main results

* `FloerAnalysis.Beltrami.exists_hermitianMetric_sameArea`: the metric exists.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Bundle Filter Set

noncomputable section

namespace FloerAnalysis.Beltrami

/-- A symmetric form of which `i` is an isometry is a multiple of the flat one. -/
theorem hermitian_apply {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v)
    (hI : ∀ v w, B (Complex.I * v) (Complex.I * w) = B v w) (v w : ℂ) :
    B v w = B 1 1 * (v.re * w.re + v.im * w.im) := by
  have hi : B Complex.I Complex.I = B 1 1 := by simpa using hI 1 1
  have hc : B 1 Complex.I = 0 := by
    have h := hI 1 Complex.I
    rw [mul_one, Complex.I_mul_I, map_neg, hs Complex.I 1] at h
    linarith
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.real_smul],
    show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.real_smul]]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, hi, hc, hs Complex.I 1]
  ring

/-- The area form of the flat metric transforms by the determinant. -/
theorem flat_map (N : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    (Complex.I * N v).re * (N (Complex.I * w)).re + (Complex.I * N v).im * (N (Complex.I * w)).im =
      N.det * (v.re * w.re + v.im * w.im) := by
  rw [det_eq, map_eq_dz_add_dbar N v, map_eq_dz_add_dbar N (Complex.I * w), Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- The trivializations of the tangent bundle of a Riemann surface are complex linear. -/
theorem trivializationAt_symm_mul_I {x₀ x : S} (hx : x ∈ (chartAt ℂ x₀).source) (v : ℂ) :
    (show ℂ from (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symm x (Complex.I * v)) =
      Complex.I * (show ℂ from (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀).symm x v) := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ with he
  have hx' : x ∈ e.baseSet := hx
  set u : ℂ := e.symm x v with hu
  have h1 : (e ⟨x, (show TangentSpace 𝓘(ℝ, ℂ) x from Complex.I * u)⟩).2 = Complex.I * v := by
    have h := HeegaardFloer.ComplexStructurePath.trivializationAt_smul_I (E := ℂ) hx u
    simp only [smul_eq_mul] at h
    rw [h]
    congr 1
    exact congrArg Prod.snd (e.apply_mk_symm hx' v)
  rw [← h1]
  exact e.symm_apply_apply_mk hx' _

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The Hermitian metric of a pulled back area form.** -/
theorem exists_hermitianMetric_sameArea {h : T → S} (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h)
    (hdet : ∀ q, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h q : ℂ →L[ℝ] ℂ).det)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    (hg : ∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w) :
    ∃ g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : T => TangentSpace 𝓘(ℝ, ℂ) x,
      (∀ (x : T) (v w : ℂ), g'.inner x (Complex.I * v) (Complex.I * w) = g'.inner x v w) ∧
      ∀ (x : T) (v w : ℂ), g'.inner x (Complex.I * v) w =
        g.inner (h x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x w) := by
  set mI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ with hmI
  set N : T → ℂ →L[ℝ] ℂ := fun q => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h q with hN
  set G : S → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun p => g.inner p with hG
  set B : T → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun q =>
    (G (h q)).bilinearComp (mI ∘L N q) (N q ∘L mI) with hB
  have hGf : ∀ (p : S) (v w : ℂ), G p v w = G p 1 1 * (v.re * w.re + v.im * w.im) :=
    fun p => hermitian_apply (fun v w => g.symm p v w) (hg p)
  have hBf : ∀ (q : T) (v w : ℂ),
      B q v w = G (h q) 1 1 * (N q).det * (v.re * w.re + v.im * w.im) := by
    intro q v w
    rw [mul_assoc, ← flat_map, ← hGf]
    rfl
  have hpos : ∀ q, 0 < G (h q) 1 1 * (N q).det := fun q =>
    mul_pos (g.pos (h q) _ (one_ne_zero (α := ℂ))) (hdet q)
  refine ⟨⟨fun q => B q, fun q v w => ?_, fun q v hv => ?_, fun q => ?_, fun x₀ => ?_⟩,
    fun q v w => ?_, fun q v w => ?_⟩
  · change B q v w = B q w v
    rw [hBf, hBf]
    ring
  · change 0 < B q v v
    rw [hBf]
    refine mul_pos (hpos q) ?_
    rw [← Complex.normSq_apply]
    exact Complex.normSq_pos.2 hv
  · change Bornology.IsVonNBounded ℝ {v : ℂ | B q v v < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ ℂ (Real.sqrt (1 / (G (h q) 1 1 * (N q).det)))).subset
      fun v hv => ?_
    rw [mem_ofPred_eq, hBf, ← Complex.normSq_apply, mul_comm, ← lt_div_iff₀ (hpos q)] at hv
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_def]
    exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg v) hv
  · rw [contMDiffAt_section]
    set A : T → ℂ →L[ℝ] ℂ :=
      inTangentCoordinates 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id h N x₀ with hA
    set G' : S → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun p =>
      (trivializationAt (ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
        (fun x : S => TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ) (h x₀)
        ⟨p, g.inner p⟩).2 with hG'
    have hAs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ A x₀ :=
      (hh x₀).mfderiv_const (by simp)
    have hG's : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞ (fun q => G' (h q)) x₀ :=
      ((contMDiffAt_section (h x₀)).1 (g.contMDiff (h x₀))).comp x₀
        (hh x₀)
    set P : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ →L[ℝ] ℝ :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip with hP
    have hR : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ∞ (fun q =>
        (P (A q ∘L mI)).comp ((G' (h q)).comp (mI ∘L A q))) x₀ :=
      (P.contDiff.contDiffAt.comp_contMDiffAt (hAs.clm_comp contMDiffAt_const)).clm_comp
        (hG's.clm_comp (contMDiffAt_const.clm_comp hAs))
    refine hR.congr_of_eventuallyEq ?_
    have hnhds : (chartAt ℂ x₀).source ∩ h ⁻¹' (chartAt ℂ (h x₀)).source ∈ 𝓝 x₀ :=
      ((chartAt ℂ x₀).open_source.inter (hh.continuous.isOpen_preimage _
        (chartAt ℂ (h x₀)).open_source)).mem_nhds ⟨mem_chart_source ℂ x₀, mem_chart_source ℂ _⟩
    filter_upwards [hnhds] with q hq
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x₀ with he
    set e' := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (h x₀) with he'
    have hq1 : q ∈ e.baseSet := hq.1
    have hq2 : h q ∈ e'.baseSet := hq.2
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have hAv : ∀ u : ℂ, (show ℂ from e'.symm (h q) (A q u)) = N q (e.symm q u) := fun u => by
      have h1 : A q u = e'.continuousLinearMapAt ℝ (h q) (N q (e.symmL ℝ q u)) := rfl
      rw [h1, ← Trivialization.symmL_apply (R := ℝ) e' hq2,
        e'.symmL_continuousLinearMapAt (R := ℝ) hq2, Trivialization.symmL_apply (R := ℝ) e hq1]
    have htr : ∀ r : ℝ, (trivializationAt ℝ (fun _ : T => ℝ) x₀).linearMapAt ℝ q r = r :=
      fun r => by
        rw [Trivialization.linearMapAt_apply]
        exact if_pos (mem_univ _)
    have htr' : ∀ r : ℝ, (trivializationAt ℝ (fun _ : S => ℝ) (h x₀)).linearMapAt ℝ (h q) r = r :=
      fun r => by
        rw [Trivialization.linearMapAt_apply]
        exact if_pos (mem_univ _)
    rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hq1 hq1 (mem_univ _)]
    refine (htr _).trans ?_
    show B q (e.symm q v) (e.symm q w) = G' (h q) (Complex.I * A q v) (A q (Complex.I * w))
    rw [hG']
    dsimp only
    rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hq2 hq2 (mem_univ _)]
    refine Eq.trans ?_ (htr' _).symm
    show G (h q) (Complex.I * N q (e.symm q v)) (N q (Complex.I * (show ℂ from e.symm q w))) =
      G (h q) (show ℂ from e'.symm (h q) (Complex.I * A q v))
        (show ℂ from e'.symm (h q) (A q (Complex.I * w)))
    rw [← hAv v, ← trivializationAt_symm_mul_I hq.2, ← trivializationAt_symm_mul_I hq.1, ← hAv]
  · change B q _ _ = B q v w
    rw [hBf, hBf]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · change B q _ w = G (h q) (Complex.I * N q v) (N q w)
    have hw : G (h q) (Complex.I * N q v) (N q w) = B q v (-Complex.I * w) := by
      show _ = G (h q) (Complex.I * N q v) (N q (Complex.I * (-Complex.I * w)))
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hw, hBf, hBf]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    ring

end FloerAnalysis.Beltrami
