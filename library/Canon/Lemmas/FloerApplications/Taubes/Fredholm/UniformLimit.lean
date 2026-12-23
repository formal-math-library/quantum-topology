/-
Uniform limits of solutions of linear Cauchy-Riemann equations are smooth solutions.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Modulus

/-!
# Uniform limits of solutions

Let `S` be a smooth term of order zero on an open set of the plane.  If smooth functions `f n` and
their images under the operator `∂ₛ + i ∂ₜ + S` converge uniformly and the limit of the images is
smooth, then the limit of the `f n` is a smooth solution: it is a weak solution of a system of Dirac
type.

## Main results

* `FarFloer.Taubes.contDiffOn_of_tendstoUniformlyOn`: the limit is a smooth solution.
* `FarFloer.Taubes.cylinderOperator_eq_of_tendstoUniformlyOn`: the image of a smooth limit.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {Ω : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℂ}

private theorem support_inner_subset (F : ℝ × ℝ → ℂ) :
    Function.support (fun x => ⟪φ x, F x⟫) ⊆ Function.support φ :=
  fun x hx h => hx (by simp [h])

/-- The product of a function supported in an open set and a function on this set. -/
private theorem continuous_inner (hΩ : IsOpen Ω) (hφ : Continuous φ) (hs : tsupport φ ⊆ Ω)
    {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F Ω) : Continuous fun x => ⟪φ x, F x⟫ :=
  (hφ.continuousOn.inner (𝕜 := ℝ) hF).continuous_of_tsupport_subset hΩ
    ((closure_mono (support_inner_subset F)).trans hs)

private theorem hasCompactSupport_inner (hc : HasCompactSupport φ) (F : ℝ × ℝ → ℂ) :
    HasCompactSupport fun x => ⟪φ x, F x⟫ :=
  hc.mono (support_inner_subset F)

/-- Integrals against a test function under uniform convergence. -/
private theorem tendsto_integral_inner (hΩ : IsOpen Ω) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) {F : ℕ → ℝ × ℝ → ℂ} {G : ℝ × ℝ → ℂ}
    (hF : ∀ n, ContinuousOn (F n) Ω) (h : TendstoUniformlyOn F G atTop Ω)
    {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContinuousOn B Ω) :
    Tendsto (fun n => ∫ x, ⟪φ x, B x (F n x)⟫) atTop (𝓝 (∫ x, ⟪φ x, B x (G x)⟫)) := by
  have hG : ContinuousOn G Ω := h.continuousOn (Frequently.of_forall hF)
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn (hG.mono hs)
  obtain ⟨N, hN⟩ := hc.isCompact.exists_bound_of_continuousOn (hB.mono hs)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (N * (M + 1)))
    (Eventually.of_forall fun n =>
      (continuous_inner hΩ hφ hs (hB.clm_apply (hF n))).aestronglyMeasurable) ?_
    ((hφ.norm.integrable_of_hasCompactSupport hc.norm).mul_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 h 1 one_pos] with n hn
    refine ae_of_all _ fun x => (norm_inner_le_norm _ _).trans ?_
    by_cases hx : x ∈ tsupport φ
    · refine mul_le_mul_of_nonneg_left (((B x).le_of_opNorm_le (hN x hx) _).trans ?_)
        (norm_nonneg _)
      have h1 := hn x (hs hx)
      rw [dist_comm, dist_eq_norm] at h1
      refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hN x hx))
      linarith [norm_le_norm_add_norm_sub' (F n x) (G x), hM x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · by_cases hx : x ∈ Ω
    · exact tendsto_const_nhds.inner (((B x).continuous.tendsto _).comp (h.tendsto_at hx))
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]

/-- Integration by parts on an open set. -/
private theorem integral_inner_fderiv (hΩ : IsOpen Ω) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ 1 f Ω)
    (A : ℂ →L[ℝ] ℂ) (v : ℝ × ℝ) :
    ∫ x, ⟪φ x, A (fderiv ℝ f x v)⟫ = -∫ x, ⟪fderiv ℝ φ x v, A (f x)⟫ := by
  have h0 (x : ℝ × ℝ) (hx : x ∉ Ω) : φ =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
  have hh : ContDiff ℝ 1 fun x => ⟪φ x, A (f x)⟫ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Ω
    · exact hφ.contDiffAt.inner ℝ (A.contDiff.contDiffAt.comp x (hf.contDiffAt (hΩ.mem_nhds hx)))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h0 x hx] with y hy
      rw [hy, inner_zero_left]
  have hd (x : ℝ × ℝ) : fderiv ℝ (fun x => ⟪φ x, A (f x)⟫) x v =
      ⟪φ x, A (fderiv ℝ f x v)⟫ + ⟪fderiv ℝ φ x v, A (f x)⟫ := by
    by_cases hx : x ∈ Ω
    · have h1 := (hφ.differentiable one_ne_zero x).hasFDerivAt.inner ℝ (A.hasFDerivAt.comp x
        ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt)
      exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h1.fderiv).trans (by simp)
    · have h1 : (fun x => ⟪φ x, A (f x)⟫) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [h0 x hx] with y hy
        rw [hy, inner_zero_left]
      rw [h1.fderiv_eq, (h0 x hx).fderiv_eq, (h0 x hx).self_of_nhds]
      simp
  have h1 := DiracSystem.integral_fderiv_apply_eq_zero (μ := volume) hh
    (hasCompactSupport_inner hc _) v
  have hd' : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun x => ⟪φ x, A (fderiv ℝ f x v)⟫ :=
    (continuous_inner hΩ hφ.continuous hs (A.continuous.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)))
        |>.integrable_of_hasCompactSupport (hasCompactSupport_inner hc _)
  have i2 : Integrable fun x => ⟪fderiv ℝ φ x v, A (f x)⟫ :=
    (continuous_inner hΩ hd' ((tsupport_fderiv_apply_subset ℝ v).trans hs)
      (A.continuous.comp_continuousOn hf.continuousOn)).integrable_of_hasCompactSupport
        (hasCompactSupport_inner (hc.fderiv_apply ℝ v) _)
  simp only [hd] at h1
  rw [integral_add i1 i2] at h1
  exact eq_neg_of_add_eq_zero_left h1

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}

/-- The equation of a smooth field against a test function. -/
private theorem integral_inner_cylinderOperator (hΩ : IsOpen Ω)
    (hS : ContinuousOn (fun q : ℝ × ℝ => S q.1 q.2) Ω) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => f q.1 q.2) Ω) :
    ∫ x : ℝ × ℝ, ⟪φ x, cylinderOperator S f x.1 x.2⟫ =
      -((∫ x : ℝ × ℝ, ⟪fderiv ℝ φ x (1, 0), ContinuousLinearMap.id ℝ ℂ (f x.1 x.2)⟫) +
        ∫ x : ℝ × ℝ, ⟪fderiv ℝ φ x (0, 1), mulI (f x.1 x.2)⟫) +
          ∫ x : ℝ × ℝ, ⟪φ x, S x.1 x.2 (f x.1 x.2)⟫ := by
  set F : ℝ × ℝ → ℂ := fun q => f q.1 q.2
  have hi (A : ℝ × ℝ → ℂ) (hA : ContinuousOn A Ω) : Integrable fun x => ⟪φ x, A x⟫ :=
    (continuous_inner hΩ hφ.continuous hs hA).integrable_of_hasCompactSupport
      (hasCompactSupport_inner hc A)
  have hd (v : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ F x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have h1 (x : ℝ × ℝ) : ⟪φ x, cylinderOperator S f x.1 x.2⟫ =
      ⟪φ x, ContinuousLinearMap.id ℝ ℂ (fderiv ℝ F x (1, 0))⟫ +
        ⟪φ x, mulI (fderiv ℝ F x (0, 1))⟫ + ⟪φ x, S x.1 x.2 (F x)⟫ := by
    by_cases hx : x ∈ Ω
    · have h2 := dbarField_eq ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
      rw [← inner_add_right, ← inner_add_right]
      exact congrArg (fun z => ⟪φ x, z + S x.1 x.2 (F x)⟫) h2
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
  have i1 : Integrable fun x => ⟪φ x, ContinuousLinearMap.id ℝ ℂ (fderiv ℝ F x (1, 0))⟫ :=
    hi _ (hd _)
  have i2 : Integrable fun x => ⟪φ x, mulI (fderiv ℝ F x (0, 1))⟫ :=
    hi _ (mulI.continuous.comp_continuousOn (hd _))
  have i3 : Integrable fun x => ⟪φ x, ContinuousLinearMap.id ℝ ℂ (fderiv ℝ F x (1, 0))⟫ +
      ⟪φ x, mulI (fderiv ℝ F x (0, 1))⟫ := i1.add i2
  simp only [h1]
  rw [integral_add i3 (hi _ (hS.clm_apply hf.continuousOn)), integral_add i1 i2,
    integral_inner_fderiv hΩ hφ hc hs hf, integral_inner_fderiv hΩ hφ hc hs hf, neg_add]

/-- The images of smooth fields are continuous. -/
private theorem continuousOn_cylinderOperator (hΩ : IsOpen Ω)
    (hS : ContinuousOn (fun q : ℝ × ℝ => S q.1 q.2) Ω) {f : ℝ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) Ω) :
    ContinuousOn (fun q : ℝ × ℝ => cylinderOperator S f q.1 q.2) Ω := by
  have hd (v : ℝ × ℝ) : ContinuousOn (fun x => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  refine (((hd (1, 0)).add ((continuousOn_const (c := I)).mul (hd (0, 1)))).add
    (hS.clm_apply hf.continuousOn)).congr fun x hx => ?_
  exact congrArg (· + S x.1 x.2 (f x.1 x.2))
    (dbarField_eq ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)))

section Limit

variable (hΩ : IsOpen Ω) (hS : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => S q.1 q.2) Ω) {f : ℕ → ℝ → ℝ → ℂ}
  (hf : ∀ n, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f n q.1 q.2) Ω) {g h : ℝ → ℝ → ℂ}
  (hg : TendstoUniformlyOn (fun n (q : ℝ × ℝ) => f n q.1 q.2) (fun q => g q.1 q.2) atTop Ω)
  (hh : TendstoUniformlyOn (fun n (q : ℝ × ℝ) => cylinderOperator S (f n) q.1 q.2)
    (fun q => h q.1 q.2) atTop Ω)

include hΩ hS hf hg hh

/-- The limit of smooth fields is a weak solution. -/
private theorem integral_inner_of_tendstoUniformlyOn (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) : ∫ x : ℝ × ℝ, ⟪φ x, h x.1 x.2⟫ =
      -((∫ x : ℝ × ℝ, ⟪fderiv ℝ φ x (1, 0), ContinuousLinearMap.id ℝ ℂ (g x.1 x.2)⟫) +
        ∫ x : ℝ × ℝ, ⟪fderiv ℝ φ x (0, 1), mulI (g x.1 x.2)⟫) +
          ∫ x : ℝ × ℝ, ⟪φ x, S x.1 x.2 (g x.1 x.2)⟫ := by
  have hd (v : ℝ × ℝ) : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ht (v : ℝ × ℝ) {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContinuousOn B Ω) :=
    tendsto_integral_inner hΩ (hd v) (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hs) (fun n => (hf n).continuousOn) hg hB
  refine tendsto_nhds_unique ?_ (((ht (1, 0) continuousOn_const).add
    (ht (0, 1) continuousOn_const)).neg.add (tendsto_integral_inner hΩ hφ.continuous hc hs
      (fun n => (hf n).continuousOn) hg hS.continuousOn))
  refine (tendsto_integral_inner hΩ hφ.continuous hc hs
    (fun n => continuousOn_cylinderOperator hΩ hS.continuousOn (hf n)) hh
    (B := fun _ => .id ℝ ℂ) continuousOn_const).congr fun n => ?_
  exact integral_inner_cylinderOperator hΩ hS.continuousOn (hφ.of_le (by simp)) hc hs
    ((hf n).of_le (by simp))

/-- **Limits of the images.**  If smooth fields and their images under the operator `∂ₛ + i ∂ₜ + S`
converge uniformly on an open set and the limit of the fields is smooth, then its image is the limit
of the images. -/
theorem cylinderOperator_eq_of_tendstoUniformlyOn
    (hgs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) Ω) :
    ∀ q ∈ Ω, cylinderOperator S g q.1 q.2 = h q.1 q.2 := by
  have hop {f : ℝ → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) Ω) :=
    continuousOn_cylinderOperator hΩ hS.continuousOn hf
  have hhc : ContinuousOn (fun q : ℝ × ℝ => h q.1 q.2) Ω :=
    hh.continuousOn (Frequently.of_forall fun n => hop (hf n))
  have h1 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (((hop hgs).sub hhc).locallyIntegrableOn hΩ.measurableSet) fun w hw' hwc hws => ?_
  · have h2 : (fun q : ℝ × ℝ => cylinderOperator S g q.1 q.2) =ᵐ[volume.restrict Ω]
        fun q => h q.1 q.2 := (ae_restrict_iff' hΩ.measurableSet).2
      (h1.mono fun x hx hxΩ => sub_eq_zero.1 (hx hxΩ))
    exact Measure.eqOn_open_of_ae_eq h2 hΩ (hop hgs) hhc
  · refine ext_inner_left ℝ fun c => ?_
    have hφ : ContDiff ℝ ∞ fun x => w x • c := hw'.smul contDiff_const
    have hφc : HasCompactSupport fun x => w x • c := hwc.smul_right
    have hφs : tsupport (fun x => w x • c) ⊆ Ω := (tsupport_smul_subset_left w _).trans hws
    have hi {A : ℝ × ℝ → ℂ} (hA : ContinuousOn A Ω) : Integrable fun x => ⟪w x • c, A x⟫ :=
      (continuous_inner hΩ hφ.continuous hφs hA).integrable_of_hasCompactSupport
        (hasCompactSupport_inner hφc A)
    have h2 := (integral_inner_cylinderOperator hΩ hS.continuousOn (hφ.of_le (by simp)) hφc hφs
      (hgs.of_le (by simp))).trans
        (integral_inner_of_tendstoUniformlyOn hΩ hS hf hg hh hφ hφc hφs).symm
    rw [← sub_eq_zero, ← integral_sub (hi (hop hgs)) (hi hhc)] at h2
    rw [inner_zero_right, ← integral_inner, ← h2]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [real_inner_smul_left, real_inner_smul_right, Pi.sub_apply, inner_sub_right]
      ring
    · exact ((hw'.continuous.continuousOn.smul ((hop hgs).sub
        hhc)).continuous_of_tsupport_subset hΩ ((tsupport_smul_subset_left w _).trans
          hws)).integrable_of_hasCompactSupport hwc.smul_right

/-- **Uniform limits of solutions.**  If smooth fields and their images under the operator
`∂ₛ + i ∂ₜ + S` converge uniformly on an open set and the limit of the images is smooth, then the
limit of the fields is a smooth solution. -/
theorem contDiffOn_of_tendstoUniformlyOn (hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => h q.1 q.2) Ω) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) Ω ∧
      ∀ q ∈ Ω, cylinderOperator S g q.1 q.2 = h q.1 q.2 := by
  have hgc : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2) Ω :=
    hg.continuousOn (Frequently.of_forall fun n => (hf n).continuousOn)
  have hgs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.1 q.2) Ω := fun x hx => by
    obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
    have hb : Metric.ball x r ⊆ Metric.closedBall x r := Metric.ball_subset_closedBall
    set w := (Metric.closedBall x r).indicator fun q : ℝ × ℝ => g q.1 q.2
    have hwm : MemLp w 2 volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall x r)) :=
        ⟨by simpa using (isCompact_closedBall x r).measure_lt_top⟩
      obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hgc.mono hrΩ)
      exact (memLp_indicator_iff_restrict measurableSet_closedBall).2 (.of_bound
        ((hgc.mono hrΩ).aestronglyMeasurable measurableSet_closedBall) C
          (ae_restrict_of_forall_mem measurableSet_closedBall hC))
    have hww (φ : ℝ × ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
        (hs : tsupport φ ⊆ Metric.ball x r) :
        -(∑ i, ∫ q, (⟪fderiv ℝ φ q (Module.Basis.finTwoProd ℝ i),
              (![fun _ => ContinuousLinearMap.id ℝ ℂ, fun _ => mulI] :
                Fin 2 → ℝ × ℝ → ℂ →L[ℝ] ℂ) i q (w q)⟫ +
            ⟪φ q, fderiv ℝ ((![fun _ => ContinuousLinearMap.id ℝ ℂ, fun _ => mulI] :
              Fin 2 → ℝ × ℝ → ℂ →L[ℝ] ℂ) i) q (Module.Basis.finTwoProd ℝ i) (w q)⟫)) +
          ∫ q, ⟪φ q, S q.1 q.2 (w q)⟫ = ∫ q : ℝ × ℝ, ⟪φ q, h q.1 q.2⟫ := by
      have hwg {ψ : ℝ × ℝ → ℂ} (hψ : tsupport ψ ⊆ Metric.ball x r) (B : ℝ × ℝ → ℂ →L[ℝ] ℂ) :
          ∫ q, ⟪ψ q, B q (w q)⟫ = ∫ q, ⟪ψ q, B q (g q.1 q.2)⟫ := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        by_cases hq : q ∈ Metric.ball x r
        · simp only [show w q = g q.1 q.2 from indicator_of_mem (hb hq) _]
        · simp [image_eq_zero_of_notMem_tsupport fun h => hq (hψ h)]
      have h1 (v : ℝ × ℝ) := hwg ((tsupport_fderiv_apply_subset ℝ v).trans hs)
      rw [integral_inner_of_tendstoUniformlyOn hΩ hS hf hg hh hφ hc (hs.trans (hb.trans hrΩ)),
        ← hwg hs fun q => S q.1 q.2,
        ← h1 (1, 0) fun _ => .id ℝ ℂ, ← h1 (0, 1) fun _ => mulI]
      simp [Fin.sum_univ_two]
    obtain ⟨u, hu, hgu⟩ := DiracSystem.exists_contDiffOn_ae_eq_of_weak_eq (μ := volume)
      (Module.Basis.finTwoProd ℝ) (Metric.isOpen_ball (x := x) (ε := r))
      ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure
        (closure_minimal hb Metric.isClosed_closedBall))
      (fun i => by fin_cases i <;> exact contDiffOn_const)
      (G := fun i j _ => if i = j then 1 else 0) (fun i j => contDiffOn_const)
      (fun i j z _ p p' => by
        fin_cases i <;> fin_cases j <;> simp [mulI, Complex.inner] <;> ring)
      (fun z _ p hp => by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
        exact Finset.sum_pos' (fun i _ => real_inner_self_nonneg) ⟨i, Finset.mem_univ i,
          real_inner_self_pos.2 hi⟩)
      (hS.mono (hb.trans hrΩ)) (hsm.mono (hb.trans hrΩ)) hwm hww
    have h1 : (fun q : ℝ × ℝ => g q.1 q.2) =ᵐ[volume.restrict (Metric.ball x r)] u := by
      filter_upwards [hgu, ae_restrict_mem measurableSet_ball] with q h1 h2
      rw [← h1, show w q = g q.1 q.2 from indicator_of_mem (hb h2) _]
    exact ((hu.congr (Measure.eqOn_open_of_ae_eq h1 Metric.isOpen_ball (hgc.mono (hb.trans hrΩ))
      hu.continuousOn)).contDiffAt (Metric.ball_mem_nhds x hr)).contDiffWithinAt
  exact ⟨hgs, cylinderOperator_eq_of_tendstoUniformlyOn hΩ hS hf hg hh hgs⟩

end Limit

end FarFloer.Taubes
