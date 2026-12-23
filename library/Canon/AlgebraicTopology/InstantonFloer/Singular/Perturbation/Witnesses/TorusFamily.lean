/-
Holonomy perturbation data on the flat torus.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Perturbation.Witnesses.ClosedFamily
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisDerivative
import Canon.Lemmas.InstantonFloer.ModelTubes

/-!
# Holonomy perturbations on the flat torus

For the empty link in the flat three-torus there are holonomy perturbation data, with all weights
`2`, whose cylinder functions depend on holonomies and have explicit values or gradients.

* `InstantonFloer.exists_pairFamily`: the trace of the product of the holonomies around two loops.
* `InstantonFloer.exists_axisFamily`: functions of the trace of one holonomy, with gradients.
-/

open Set MeasureTheory Manifold InstantonFloer.Closed GaugeAnalysis.TorusTrajectory
open Manifold.FlatTorus (proj)
open SingularInstanton (imUnit re_imUnit norm_imUnit)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace InstantonFloer

/-- The speed of the winding loops, which rest for the times in `[-π/2, π/2]`. -/
def windingSpeed (t : ℝ) : ℝ := Real.smoothTransition (-Real.cos t)

theorem contDiff_windingSpeed : ContDiff ℝ ∞ windingSpeed :=
  Real.smoothTransition.contDiff.comp Real.contDiff_cos.neg

theorem integral_windingSpeed_pos : 0 < ∫ t in (0 : ℝ)..2 * Real.pi, windingSpeed t :=
  intervalIntegral.integral_pos Real.two_pi_pos contDiff_windingSpeed.continuous.continuousOn
    (fun t _ => Real.smoothTransition.nonneg _) ⟨Real.pi,
      ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
      by simp [windingSpeed, Real.smoothTransition.one_of_one_le]⟩

/-- A smooth function that grows by `1` in each period `2π` and rests at `0` for the times in
`[-π/2, π/2]`. -/
def winding (τ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..τ, windingSpeed t) / ∫ t in (0 : ℝ)..2 * Real.pi, windingSpeed t

theorem hasDerivAt_winding (τ : ℝ) : HasDerivAt winding
    (windingSpeed τ / ∫ t in (0 : ℝ)..2 * Real.pi, windingSpeed t) τ :=
  (contDiff_windingSpeed.continuous.integral_hasStrictDerivAt 0 τ).hasDerivAt.div_const _

theorem contDiff_winding : ContDiff ℝ ∞ winding := by
  refine contDiff_infty_iff_deriv.2 ⟨fun τ => (hasDerivAt_winding τ).differentiableAt, ?_⟩
  rw [funext fun τ => (hasDerivAt_winding τ).deriv]
  exact contDiff_windingSpeed.div_const _

theorem winding_add_two_pi (τ : ℝ) : winding (τ + 2 * Real.pi) = winding τ + 1 := by
  have hi : ∀ a b, IntervalIntegrable windingSpeed volume a b := fun a b =>
    contDiff_windingSpeed.continuous.intervalIntegrable a b
  have hp : Function.Periodic windingSpeed (2 * Real.pi) := fun t => by simp [windingSpeed]
  rw [winding, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 τ) (hi τ _),
    hp.intervalIntegral_add_eq τ 0, zero_add, add_div, div_self integral_windingSpeed_pos.ne']
  rfl

theorem winding_eq_zero {τ : ℝ} (hτ : |τ| ≤ Real.pi / 2) : winding τ = 0 := by
  rw [winding, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_,
    intervalIntegral.integral_zero, zero_div]
  have h : |t| ≤ |τ| := by simpa using abs_sub_left_of_mem_uIcc ht
  exact Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (Real.cos_nonneg_of_mem_Icc
    ⟨(abs_le.1 (h.trans hτ)).1, (abs_le.1 (h.trans hτ)).2⟩))

/-- Two loops through each point of the disc, which coincide for the times in `[-π/2, π/2]`: one
runs round the first circle of the torus, the other one round the first and the second.  The
function of their holonomies is `2 re (w 0 * w 1)`. -/
def windingPair : Closed.CylinderData (FlatTorus 3) where
  l := 2
  q := ![tube, swayingTube winding]
  h w := 2 * (w 0 * w 1).re
  μ := axisDensity
  contMDiff_q j := by
    fin_cases j
    · exact contMDiff_tube_comp contDiff_id
    · exact contMDiff_swayingTube contDiff_winding
  periodic_q j y τ := by
    fin_cases j
    · exact tube_add_two_pi τ y
    · show tube (τ + 2 * Real.pi) _ = tube τ _
      rw [tube_add_two_pi, winding_add_two_pi, add_smul, one_smul, ← add_assoc]
      refine (congrArg proj ?_).trans (Manifold.FlatTorus.proj_add_single_one _ (1 : Fin 3))
      rw [tubeMap_apply, tubeMap_apply]
      ext i
      fin_cases i <;> simp
  immersion_q j τ y _ := by
    fin_cases j
    · exact injective_mfderiv_tube τ y
    · exact injective_mfderiv_swayingTube (contDiff_winding.differentiable (by simp)) τ y
  base_q := ⟨Real.pi / 2, by positivity, fun j j' τ y hτ _ => by
    have e : ∀ i : Fin 2, (![tube, swayingTube winding] : Fin 2 → _) i τ y = tube τ y := by
      intro i
      fin_cases i
      · rfl
      · simp [swayingTube, winding_eq_zero hτ]
    rw [e j, e j']⟩
  contDiff_h := by
    have h : ContDiff ℝ ∞ fun w : Fin 2 → ℍ[ℝ] => 2 * reMap (w 0 * w 1) := contDiff_const.mul
      (reMap.contDiff.comp ((contDiff_apply ℝ ℍ[ℝ] 0).mul (contDiff_apply ℝ ℍ[ℝ] 1)))
    simpa only [reMap_apply] using h
  invariant_h g w hg := by
    have hg' : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
    have hs : star g * g = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg]; simp
    have e : g * w 0 * star g * (g * w 1 * star g) = g * (w 0 * w 1) * star g := by
      simp only [mul_assoc]
      rw [← mul_assoc (star g) g, hs, one_mul]
    rw [e]
    simp
    linear_combination ((w 0).re * (w 1).re - (w 0).imI * (w 1).imI - (w 0).imJ * (w 1).imJ -
      (w 0).imK * (w 1).imK) * hg'
  contDiff_μ := contDiff_axisDensity
  nonneg_μ := axisDensity_nonneg
  support_μ := ⟨3 / 4, by norm_num, fun _ hy => axisDensity_eq_zero hy⟩
  integral_μ := integral_axisDensity

/-- The holonomy of a constant abelian connection is the exponential of its integral. -/
theorem holonomy_abelian_proj (r : Fin 3 → ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) :
    Closed.holonomy torusModel (fun a _ => r a • imUnit 0) (fun τ => proj (γ τ)) =
      turn (imUnit 0) (∑ a, r a * (γ (2 * Real.pi) a - γ 0 a)) := by
  have hd : ∀ τ, HasDerivAt γ (deriv γ τ) τ := fun τ =>
    (hγ.differentiable (by simp) τ).hasDerivAt
  have hc : ∀ τ, alongCurve torusModel (fun a _ => r a • imUnit 0) (fun τ => proj (γ τ)) τ =
      (∑ a, r a * deriv γ τ a) • imUnit 0 := fun τ => by
    have h1 := mfderiv_comp τ
      ((Manifold.FlatTorus.contMDiff_proj (d := 3) 1 (γ τ)).mdifferentiableAt one_ne_zero)
      (hd τ).differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hd τ).hasFDerivAt.fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => proj (γ τ)) τ (1 : ℝ) = deriv γ τ :=
      (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans (one_smul ℝ _)
    have h3 : ∀ k, torusModel.isFrame.coeff k (proj (γ τ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => proj (γ τ)) τ (1 : ℝ)) = deriv γ τ k := fun k => by
      rw [h2]
      have hv : deriv γ τ = ∑ j, deriv γ τ j • (EuclideanSpace.single j (1 : ℝ)) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      show torusModel.isFrame.coeff k (proj (γ τ))
        (∑ j, deriv γ τ j • torusModel.toFun j (proj (γ τ)) : TangentSpace (𝓡 3) (proj (γ τ))) = _
      rw [map_sum]
      simp only [map_smul, coeff_torusModel, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [alongCurve, h3, smul_smul, ← Finset.sum_smul, mul_comm]
  refine (holonomy_eq_of_isTransport torusModel (fun _ => continuous_const)
    ((Manifold.FlatTorus.contMDiff_proj 1).comp (hγ.of_le (by simp)).contMDiff)
    (u := fun τ => turn (imUnit 0) (∑ a, r a * (γ τ a - γ 0 a))) ⟨by simp [turn], fun τ _ => ?_⟩)
  have h4 : HasDerivAt (fun τ => ∑ a, r a * (γ τ a - γ 0 a)) (∑ a, r a * deriv γ τ a) τ :=
    HasDerivAt.fun_sum fun a _ => (((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt τ
      (hd τ)).sub_const _).const_mul _
  have h5 := (hasDerivAt_turn (re_imUnit 0) (norm_imUnit 0) 1
    (∑ a, r a * (γ τ a - γ 0 a))).scomp τ h4
  simp only [one_mul, one_smul] at h5
  refine (h5.congr_deriv ?_).hasDerivWithinAt
  rw [show proj ∘ γ = fun τ => proj (γ τ) from rfl, hc, neg_mul, neg_mul, smul_neg, smul_mul_assoc]

/-- The value of the cylinder function of the pair at a constant abelian connection. -/
theorem eval_windingPair (r : Fin 3 → ℝ) :
    windingPair.eval torusModel (fun a _ => r a • imUnit 0) = 2 * Real.cos (2 * r 0 + r 1) := by
  have hw0 : winding 0 = 0 := winding_eq_zero (by rw [abs_zero]; positivity)
  have hw1 : winding (2 * Real.pi) = 1 := by simpa [hw0] using winding_add_two_pi 0
  have h0 : ∀ y, Closed.holonomy torusModel (fun a _ => r a • imUnit 0) (fun τ => tube τ y) =
      turn (imUnit 0) (r 0) := fun y => by
    refine (holonomy_abelian_proj r (γ := fun τ => tubeMap (τ, y))
      (tubeMap.contDiff.comp (contDiff_id.prodMk contDiff_const))).trans ?_
    simp [tubeMap_apply]
  have h1 : ∀ y, Closed.holonomy torusModel (fun a _ => r a • imUnit 0)
      (fun τ => swayingTube winding τ y) = turn (imUnit 0) (r 0 + r 1) := fun y => by
    refine (holonomy_abelian_proj r
      (γ := fun τ => tubeMap (τ, y + winding τ • EuclideanSpace.single 0 1))
      (tubeMap.contDiff.comp (contDiff_id.prodMk
        (contDiff_const.add (contDiff_winding.smul contDiff_const))))).trans ?_
    simp [tubeMap_apply, Fin.sum_univ_three, hw0, hw1]
  have h : ∀ y, windingPair.h (fun j => Closed.holonomy torusModel (fun a _ => r a • imUnit 0)
      fun τ => windingPair.q j τ y) = 2 * Real.cos (2 * r 0 + r 1) := fun y => by
    show 2 * (Closed.holonomy torusModel (fun a _ => r a • imUnit 0) (fun τ => tube τ y) *
      Closed.holonomy torusModel (fun a _ => r a • imUnit 0)
        (fun τ => swayingTube winding τ y)).re = _
    rw [h0, h1, show 2 * r 0 + r 1 = r 0 + (r 0 + r 1) by ring, Real.cos_add]
    have hi : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    simp [turn, hi]
  simp only [Closed.CylinderData.eval, h, integral_const_mul]
  exact (congrArg _ integral_axisDensity).trans (mul_one _)

/-- The real part of the trace of the matrix of a quaternion. -/
theorem re_trace_toMatrix (w : ℍ[ℝ]) : (Quaternion.toMatrix w).trace.re = 2 * w.re := by
  simp [Matrix.trace_fin_two, Quaternion.toMatrix_apply]
  ring

/-- The density of the axis loops on the plane of complex numbers. -/
def axisDisc : DiscDensity where
  toFun z := axisDensity (Complex.orthonormalBasisOneI.repr z)
  contDiff := contDiff_axisDensity.comp
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff
  nonneg _ := axisDensity_nonneg _
  tsupport_subset := by
    refine (closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (show (3 / 4 : ℝ) < 1 by norm_num))
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hz (axisDensity_eq_zero (by simpa using (not_le.1 h).le))
  integral_eq_one := by
    rw [← integral_axisDensity]
    exact (Complex.orthonormalBasisOneI.measurePreserving_repr).integral_comp
      Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding _

/-- The real part of the trace of a matrix is a smooth class function. -/
theorem isSmoothClassFunction_trace :
    IsSmoothClassFunction fun x : Fin 1 → U2 => (x 0 : Matrix (Fin 2) (Fin 2) ℂ).trace.re := by
  refine ⟨fun g x => ?_, fun H => (H 0 0 0).re + (H 0 1 1).re, ?_, fun x => ?_⟩
  · simp only [Matrix.UnitaryGroup.mul_val]
    rw [Matrix.trace_mul_cycle, ← Matrix.UnitaryGroup.mul_val, ← Matrix.UnitaryGroup.mul_val,
      inv_mul_cancel, one_mul]
  · have h : ∀ a b, ContDiff ℝ ∞ fun H : Fin 1 → Fin 2 → Fin 2 → ℂ => (H 0 a b).re := fun a b =>
      Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ b).comp
        ((contDiff_apply ℝ (Fin 2 → ℂ) a).comp (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) 0)))
    exact (h 0 0).add (h 1 1)
  · simp [Matrix.trace_fin_two]

/-- The real part of the trace of the product of two matrices is a smooth class function. -/
theorem isSmoothClassFunction_trace_mul : IsSmoothClassFunction fun x : Fin 2 → U2 =>
    ((x 0 * x 1 : U2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re := by
  refine ⟨fun g x => ?_, fun H => ∑ a, ∑ b, ((H 0 a b).re * (H 1 b a).re -
    (H 0 a b).im * (H 1 b a).im), ?_, fun x => ?_⟩
  · have h : (g * x 0 * g⁻¹) * (g * x 1 * g⁻¹) = g * (x 0 * x 1) * g⁻¹ := by group
    simp only [h]
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, Matrix.trace_mul_cycle,
      ← Matrix.UnitaryGroup.mul_val, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel, one_mul]
  · have h : ∀ j a b, ContDiff ℝ ∞ fun H : Fin 2 → Fin 2 → Fin 2 → ℂ => H j a b := fun j a b =>
      (contDiff_apply ℝ ℂ b).comp ((contDiff_apply ℝ (Fin 2 → ℂ) a).comp
        (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j))
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      ((Complex.reCLM.contDiff.comp (h 0 a b)).mul (Complex.reCLM.contDiff.comp (h 1 b a))).sub
        ((Complex.imCLM.contDiff.comp (h 0 a b)).mul (Complex.imCLM.contDiff.comp (h 1 b a)))
  · simp only [Matrix.trace, Matrix.diag, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply,
      Complex.re_sum, Complex.mul_re]

/-- A smooth function of a smooth class function is one. -/
theorem IsSmoothClassFunction.comp {l : ℕ} {h : (Fin l → U2) → ℝ} (hh : IsSmoothClassFunction h)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : IsSmoothClassFunction (f ∘ h) := by
  obtain ⟨H, hH, hx⟩ := hh.2
  exact ⟨fun g x => congrArg f (hh.1 g x), f ∘ H, hf.comp hH, fun x => congrArg f (hx x)⟩

/-- **Holonomy perturbation data on the flat torus** for the empty link, with the weights `2`, whose
cylinder functions are the axis functions. -/
theorem exists_axisFamily {k : ℕ} (hk : 3 ≤ k) :
    ∃ d : HolonomyPerturbationData (Manifold.FlatTorus.isLocalFrameOn_torusFrame (d := 3))
      (fun _ _ => 0) k, (∀ i, d.weight i = 2) ∧ ∀ (i : ℕ) (A : Form (FlatTorus 3)),
        IsConnection A → d.gradient i A = (8⁻¹ : ℝ) • axisGradient (Fin.ofNat 3 i) A := by
  obtain ⟨P, d, hP, -, -, hd⟩ := exists_data_of_closed (e := torusModel) (B₀ := fun _ _ => 0) hk
    (fun _ => ⟨contMDiff_const, fun _ => rfl⟩) axisDatum (Fin.ofNat 3) (fun _ => one_pos)
    (h := fun _ => (fun t => profileFun (t / 2)) ∘ _)
    (fun _ => isSmoothClassFunction_trace.comp (contDiff_profileFun.comp (contDiff_id.div_const 2)))
    (μ := axisDisc) (fun _ _ => rfl) fun a x w hx => by
      refine congrArg profileFun ?_
      rw [reMap_apply]
      exact (congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.trace.re / 2) (hx (0 : Fin 1))).trans
        (by rw [re_trace_toMatrix, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)])
  refine ⟨d, fun i => (hd i).1, fun i A hA => ?_⟩
  rw [(hd i).2.2 A hA, grad_axisDatum (hP (Fin.ofNat 3 i)) hA]

/-- **Holonomy perturbation data on the flat torus** for the empty link, with the weights `2`, whose
cylinder functions are the mean of `re tr (x₀ x₁)` for the holonomies around two loops. -/
theorem exists_pairFamily {k : ℕ} (hk : 3 ≤ k) :
    ∃ d : HolonomyPerturbationData (Manifold.FlatTorus.isLocalFrameOn_torusFrame (d := 3))
      (fun _ _ => 0) k, ∀ i, d.weight i = 2 ∧
        (∃ h : 2 = (d.cylinder i).len, ∀ x, (d.cylinder i).classFunction x =
          ((x (Fin.cast h 0) * x (Fin.cast h 1) : U2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re) ∧
        ∀ r : Fin 3 → ℝ, cylinderFunction (Manifold.FlatTorus.isLocalFrameOn_torusFrame (d := 3))
          d.det d.density (d.cylinder i) (fun a _ => r a • imUnit 0) =
            2 * Real.cos (2 * r 0 + r 1) := by
  have hD : ∀ (x : Fin 2 → U2) (w : Fin 2 → ℍ[ℝ]),
      (∀ i, (x i : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix (w i)) →
        ((x 0 * x 1 : U2) : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 * (w 0 * w 1).re :=
    fun x w hx => by
      rw [Matrix.UnitaryGroup.mul_val, hx, hx, ← map_mul, re_trace_toMatrix]
  obtain ⟨P, d, -, h1, h2, hd⟩ := exists_data_of_closed (e := torusModel) (B₀ := fun _ _ => 0)
    hk (fun _ => ⟨contMDiff_const, fun _ => rfl⟩) (fun _ : Fin 1 => windingPair) (fun _ => 0)
    (fun _ => two_pos) (fun _ => isSmoothClassFunction_trace_mul) (μ := axisDisc) (fun _ _ => rfl)
    fun _ => hD
  refine ⟨d, fun i => ⟨(hd i).1, ?_, fun r => ?_⟩⟩
  · rw [(hd i).2.1]
    exact ⟨rfl, fun x => rfl⟩
  · rw [h1, h2, (hd i).2.1, ← eval_windingPair]
    exact cylinderFunction_singularData (e := torusModel) windingPair two_pos
      isSmoothClassFunction_trace_mul (μ := axisDisc) (fun _ => rfl) hD
        fun a => ⟨contMDiff_const, fun _ => by simp [re_imUnit]⟩

end InstantonFloer
