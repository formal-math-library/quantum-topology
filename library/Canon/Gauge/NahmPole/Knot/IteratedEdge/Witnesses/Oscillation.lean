/-
A flat connection on the closed four-ball that oscillates at the boundary.
-/
import Canon.Gauge.NahmPole.Knot.IteratedEdge
import Canon.Gauge.NahmPole.PolyhomogeneousFields.Witnesses.BallFields
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.StatementNotions.NahmPole.PolyhomogeneityCounterexample

/-!
# A solution on the closed four-ball that oscillates at the boundary

Let `r = 1 - ‖x‖²` on the closed four-ball, with the product bundle of a group `G`, and let `X` be
in the Lie algebra.  The connection `d (r² sin (1/r)) X`, with the one-form zero, is a gauge
transform of zero, hence a solution of the equations, and it is bounded.  So the coefficients of
`y L` are continuous up to the boundary.  That of order zero is `y` times a function without limit
there, so it is not of class `C¹`.

## Main results

* `ComparisonTheorems.IteratedEdge.isSolution_waveFields`: the fields `waveFields` solve the equations.
* `ComparisonTheorems.IteratedEdge.isEdgeElliptic_waveFields`: `y L` is elliptic uniformly degenerate.
* `ComparisonTheorems.IteratedEdge.not_contDiffOn_knotBlowUp`: along a knot its term of order zero is not
  `C¹` up to the faces of the blow-up.
-/

open Set Filter KapustinWitten KapustinWitten.BallModel
open KapustinWitten.StatementNotions (angle angleDeriv hasDerivAt_angle contDiffAt_angle)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComparisonTheorems.IteratedEdge

/-- The function `r² sin (1/r)` of `r = 1 - ‖x‖²`. -/
def wave (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  angle (1 - ‖x‖ ^ 2)

/-- It is smooth in the open ball. -/
theorem contDiffOn_wave : ContDiffOn ℝ ∞ wave (Metric.ball 0 1) := fun x hx => by
  have h : 1 - ‖x‖ ^ 2 ≠ 0 := by
    have := mem_ball_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  exact ((contDiffAt_angle h).comp x
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt)).contDiffWithinAt

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The fields with connection `d (r² sin (1/r)) X` and one-form zero. -/
def waveFields (X : 𝔸) (hX : X ∈ Gauge.lieAlgebra G) : Fields (bundle G) where
  connection :=
    { form := fun _ x => (ContinuousLinearMap.toSpanSingleton ℝ X).compContinuousAlternatingMap
        (ambientForm (fderiv ℝ wave) x)
      smoothOn := fun _ x₀ =>
        ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 4)) ℝ 𝔸
          (Fin 1) (ContinuousLinearMap.toSpanSingleton ℝ X)).contDiff.comp_contDiffOn
            (contDiffOn_formInChartB_ambientForm
              (contDiffOn_wave.fderiv_of_isOpen Metric.isOpen_ball le_rfl) x₀)).mono
                inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ t => by
        rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
        exact hX _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun i j x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := 0

variable {X : 𝔸} {hX : X ∈ Gauge.lieAlgebra G}
  {φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4)} {i : (bundle G).ι} {z : Coord}

/-- Their one-form is zero. -/
theorem higgsIn_waveFields : (waveFields X hX).higgsIn φ i = 0 := by
  funext z μ
  simp only [Fields.higgsIn, component]
  split_ifs <;> rfl

variable (φ) in
/-- The function `r = 1 - ‖x‖²` in a chart. -/
def depth (z : Coord) : ℝ :=
  1 - ‖(param φ z).val‖ ^ 2

/-- It is smooth up to the boundary. -/
theorem contDiffOn_depth (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) :
    ContDiffOn ℝ ∞ (depth φ) (domain φ) :=
  contDiffOn_const.sub ((contMDiffOn_iff_contDiffOn.1
    (Manifold.ClosedBall.contMDiff_val.comp_contMDiffOn (contMDiffOn_param hφ))).norm_sq ℝ)

/-- It is positive exactly where `y` is. -/
theorem depth_pos_iff (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (hz : z ∈ domain φ) :
    0 < depth φ z ↔ 0 < z 3 := by
  rw [← param_mem_interior_iff hφ hz, Manifold.ClosedBall.interior_eq, depth, sub_pos,
    sq_lt_one_iff₀ (norm_nonneg _)]
  rfl

/-- The components of the connection. -/
theorem connectionIn_waveFields (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball)
    (hz : z ∈ domain φ) (hy : 0 < z 3) (μ : Fin 4) :
    (waveFields X hX).connectionIn φ i z μ =
      fderiv ℝ (fun w => angle (depth φ w)) z (Pi.single μ 1) • X := by
  have hp : param φ z ∈ interiorOpens Ball := (param_mem_interior_iff hφ hz).2 hy
  have hnhds : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩) inter_subset_left
  set P : Coord → EuclideanSpace ℝ (Fin 4) := fun w => (param φ w).val with hP
  have hPd : DifferentiableAt ℝ P z :=
    ((contMDiffOn_iff_contDiffOn.1 (Manifold.ClosedBall.contMDiff_val.comp_contMDiffOn
      (contMDiffOn_param hφ))).contDiffAt hnhds).differentiableAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin z
    ((Manifold.ClosedBall.contMDiff_val (param φ z)).mdifferentiableAt (by simp))
    ((contMDiffOn_param hφ z hz).mdifferentiableWithinAt (by simp))
    ((uniqueDiffOn_domain φ z hz).uniqueMDiffWithinAt)
  rw [mfderivWithin_eq_fderivWithin] at h1
  have h2 : fderiv ℝ P z (Pi.single μ 1) = valDeriv (param φ z) (frame φ z μ) := by
    rw [← fderivWithin_of_mem_nhds (f := P) hnhds,
      show P = Manifold.ClosedBall.val ∘ param φ from rfl, h1]
    rfl
  have hlt : P z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    have hi := (param_mem_interior_iff hφ hz).2 hy
    rw [Manifold.ClosedBall.interior_eq] at hi
    exact mem_ball_zero_iff.2 hi
  have h3 := fderiv_comp z ((contDiffOn_wave.contDiffAt
    (Metric.isOpen_ball.mem_nhds hlt)).differentiableAt (by simp)) hPd
  rw [show (fun w => angle (depth φ w)) = wave ∘ P from rfl, h3, ContinuousLinearMap.comp_apply, h2]
  show component φ (fun x => (ContinuousLinearMap.toSpanSingleton ℝ X).compContinuousAlternatingMap
    (ambientForm (fderiv ℝ wave) x)) z μ = _
  rw [component, dif_pos hp]
  rfl

/-- **They solve the equations**, for every metric. -/
theorem isSolution_waveFields
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)) (o : Manifold.Orientation (𝓡∂ 4) Ball) :
    IsSolution g o (waveFields X hX) := fun φ hφ i z hz hy _ => by
  set u : Coord → ℝ := fun w => angle (depth φ w)
  have hU := (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩
  have hu : ContDiffAt ℝ ∞ u z := (contDiffAt_angle ((depth_pos_iff hφ.1 hz).2 hy).ne').comp z
    ((contDiffOn_depth hφ.1).contDiffAt (mem_of_superset hU inter_subset_left))
  have hA : ∀ ν, (fun v => (waveFields X hX).connectionIn φ i v ν) =ᶠ[𝓝 z]
      fun v => fderiv ℝ u v (Pi.single ν 1) • X := fun ν => by
    filter_upwards [hU] with w hw using connectionIn_waveFields hφ.1 hw.1 hw.2 ν
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hj : ∀ μ ν, (jet ((waveFields X hX).connectionIn φ i) z).2 μ ν =
      fderiv ℝ (fderiv ℝ u) z (Pi.single μ 1) (Pi.single ν 1) • X := fun μ ν => by
    show fderiv ℝ (fun v => (waveFields X hX).connectionIn φ i v ν) z (Pi.single μ 1) = _
    rw [(hA ν).fderiv_eq, ((hd.hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single ν (1 : ℝ)) z)).smul_const X).fderiv]
    simp
  have hsymm : ∀ μ ν : Fin 4, fderiv ℝ (fderiv ℝ u) z (Pi.single μ 1) (Pi.single ν 1) =
      fderiv ℝ (fderiv ℝ u) z (Pi.single ν 1) (Pi.single μ 1) := fun μ ν =>
    (hu.isSymmSndFDerivAt (by simp; norm_cast)).eq _ _
  have hΦ : jet ((waveFields X hX).higgsIn φ i) z = 0 := by
    rw [higgsIn_waveFields]
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    show fderiv ℝ (fun _ : Coord => (0 : 𝔸)) z (Pi.single μ 1) = 0
    simp
  rw [equations, hΦ]
  refine Prod.ext (funext₂ fun μ ν => ?_) ?_
  · have h1 : ∀ μ, (jet ((waveFields X hX).connectionIn φ i) z).1 μ =
        fderiv ℝ u z (Pi.single μ 1) • X := connectionIn_waveFields hφ.1 hz hy
    simp [jetEquations, starTwo, hj, hsymm μ ν, h1, smul_smul, mul_comm]
  · simp [jetEquations, divergence]

/-- In the interior the partial derivatives of `r² sin (1/r)` are a bounded function times
functions that are smooth up to the boundary. -/
theorem fderiv_angle_depth (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) (hz : z ∈ domain φ)
    (hy : 0 < z 3) (v : Coord) : fderiv ℝ (fun w => angle (depth φ w)) z v =
      angleDeriv (depth φ z) * fderivWithin ℝ (depth φ) (domain φ) z v := by
  have hnhds : domain φ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hy⟩) inter_subset_left
  have h := (hasDerivAt_angle ((depth_pos_iff hφ hz).2 hy).ne').comp_hasFDerivAt z
    (((contDiffOn_depth hφ).contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  rw [fderivWithin_of_mem_nhds hnhds, show (fun w => angle (depth φ w)) = angle ∘ depth φ from rfl,
    h.fderiv]
  rfl

/-- `y` times that bounded function is continuous up to the boundary. -/
theorem continuousOn_mul_angleDeriv (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball) :
    ContinuousOn (fun z : Coord => z 3 * angleDeriv (depth φ z)) (domain φ) := fun z hz => by
  rcases (nonneg_of_mem_domain hz).eq_or_lt with h | h
  · have h0 : Tendsto (fun w : Coord => w 3 * 3) (𝓝[domain φ] z) (𝓝 0) :=
      ((show Continuous fun w : Coord => w 3 * 3 by fun_prop).tendsto' z 0
        (by rw [← h, zero_mul])).mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, ← h, zero_mul]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun w hw => ?_) h0
    rw [norm_mul, Real.norm_of_nonneg (nonneg_of_mem_domain hw)]
    refine mul_le_mul_of_nonneg_left ?_ (nonneg_of_mem_domain hw)
    have h1 : |depth φ w| ≤ 1 := by
      rw [depth, abs_le]
      constructor <;> nlinarith [(param φ w).norm_val_le, norm_nonneg (param φ w).val]
    have h2 := Real.abs_sin_le_one (depth φ w)⁻¹
    have h3 := Real.abs_cos_le_one (depth φ w)⁻¹
    calc |angleDeriv (depth φ w)| ≤ |2 * depth φ w * Real.sin (depth φ w)⁻¹| +
          |Real.cos (depth φ w)⁻¹| := abs_sub _ _
      _ ≤ 2 * 1 * 1 + 1 := by
          rw [abs_mul, abs_mul, abs_two]
          gcongr
      _ = 3 := by norm_num
  · exact (continuous_apply 3).continuousWithinAt.mul
      (ContinuousAt.comp_continuousWithinAt (f := depth φ)
        (StatementNotions.contDiffAt_angleDeriv ((depth_pos_iff hφ hz).2 h).ne').continuousAt
        ((contDiffOn_depth hφ).continuousOn z hz))

/-- **The operator `y L` of these fields is elliptic uniformly degenerate**, for every metric. -/
theorem isEdgeElliptic_waveFields [FiniteDimensional ℝ 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) Ball}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    IsEdgeElliptic g o (waveFields X hX) :=
  isEdgeElliptic_of_continuousOn hlie fun φ hφ i _ =>
    ⟨fun z μ => (z 3 * angleDeriv (depth φ z) *
        fderivWithin ℝ (depth φ) (domain φ) z (Pi.single μ 1)) • X, 0,
      continuousOn_pi.2 fun μ => ((continuousOn_mul_angleDeriv hφ.1).mul
        (((contDiffOn_depth hφ.1).continuousOn_fderivWithin (uniqueDiffOn_domain φ)
          (by simp)).clm_apply continuousOn_const)).smul continuousOn_const, continuousOn_const,
      fun z hz hy => ⟨funext fun μ => by
        rw [Pi.smul_apply, connectionIn_waveFields hφ.1 hz hy, fderiv_angle_depth hφ.1 hz hy,
          smul_smul, ← mul_assoc], by rw [higgsIn_waveFields]; simp⟩⟩

/-- The derivative of `r² sin (1/r)` has no limit at zero, along any path. -/
theorem not_tendsto_angleDeriv {r : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hr : ContinuousOn r (Ioo 0 δ))
    (hpos : ∀ s ∈ Ioo 0 δ, 0 < r s) (h0 : Tendsto r (𝓝[>] 0) (𝓝 0)) (l : ℝ) :
    ¬ Tendsto (fun s => angleDeriv (r s)) (𝓝[>] 0) (𝓝 l) := fun h => by
  have h1 : Tendsto (fun s => 2 * r s * Real.sin (r s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun s => 2 * |r s|) (fun s => ?_)
      (by simpa using h0.abs.const_mul 2)
    rw [norm_mul, norm_mul, Real.norm_two]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have h2 : Tendsto (fun s => Real.cos (r s)⁻¹) (𝓝[>] 0) (𝓝 (0 - l)) :=
    (h1.sub h).congr fun s => sub_sub_cancel _ _
  obtain ⟨ε, hε, hεδ⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hδ).1
    (h2 (Metric.ball_mem_nhds _ one_half_pos))
  have hsub : Ioo 0 ε ⊆ Ioo 0 δ := Ioo_subset_Ioo_right hε.2
  have h3 : Tendsto (fun s => (r s)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h0,
      mem_of_superset (Ioo_mem_nhdsGT hδ) hpos⟩)
  have h4 := isPreconnected_Ioo.intermediate_value_Ici (a := ε / 2)
    ⟨half_pos hε.1, half_lt_self hε.1⟩ (le_principal_iff.2 (Ioo_mem_nhdsGT hε.1))
    ((hr.mono hsub).inv₀ fun s hs => (hpos s (hsub hs)).ne') h3
  obtain ⟨n, hn⟩ := exists_nat_gt (r (ε / 2))⁻¹
  have hn' : (r (ε / 2))⁻¹ ≤ n * (2 * Real.pi) :=
    hn.le.trans (le_mul_of_one_le_right n.cast_nonneg (by linarith [Real.two_le_pi]))
  obtain ⟨s, hs, es⟩ := h4 hn'
  obtain ⟨t, ht, et⟩ := h4 (hn'.trans (le_add_of_nonneg_right Real.pi_pos.le))
  have hs' : |Real.cos (r s)⁻¹ - (0 - l)| < 1 / 2 := hεδ hs
  have ht' : |Real.cos (r t)⁻¹ - (0 - l)| < 1 / 2 := hεδ ht
  rw [show (r s)⁻¹ = _ from es, Real.cos_nat_mul_two_pi, abs_lt] at hs'
  rw [show (r t)⁻¹ = _ from et, Real.cos_add_pi, Real.cos_nat_mul_two_pi, abs_lt] at ht'
  linarith [hs'.2, ht'.1]

/-- At the boundary the differential of `r` is not zero. -/
theorem exists_fderivWithin_depth_ne_zero {o : Manifold.Orientation (𝓡∂ 4) Ball}
    (hφ : IsOrientedChart o φ) (hz : z ∈ domain φ) (hy : z 3 = 0) :
    ∃ μ : Fin 4, fderivWithin ℝ (depth φ) (domain φ) z (Pi.single μ 1) ≠ 0 := by
  by_contra! h
  have hd := ((contDiffOn_ambient hφ.1).differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hsum : depth φ = fun w => 1 - ∑ k, ambient φ w k ^ 2 := funext fun w =>
    congrArg (1 - ·) (EuclideanSpace.real_norm_sq_eq _)
  have hD := ((HasFDerivWithinAt.fun_sum (u := Finset.univ) fun k _ =>
    (hasFDerivWithinAt_pi'.1 hd k).pow 2).const_sub 1).fderivWithin (uniqueDiffOn_domain φ z hz)
  have h0 : Matrix.mulVec (ambientDeriv φ z) (ambient φ z) = 0 := funext fun μ => by
    have h' := h μ
    rw [hsum, hD] at h'
    simpa [Matrix.mulVec, dotProduct, ambientDeriv_eq hφ.1 hz, mul_assoc, ← Finset.mul_sum,
      mul_comm (ambient φ z _)] using h'
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero (det_ambientDeriv_ne_zero hφ hz) h0
  refine hy.not_gt ((depth_pos_iff hφ.1 hz).1 ?_)
  rw [hsum]
  simp [h1]

/-- In the interior a component of `y L` on a constant one-form is a bounded function without limit
at the boundary, times `y`. -/
theorem scaledLinearization_waveFields (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Ball)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)) (hz : z ∈ domain φ) (hy : 0 < z 3) {μ ν : Fin 4}
    (hμ : μ ≠ ν) {Y : 𝔸} {v : fieldValues G}
    (hv : (v : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) = (Pi.single ν Y, 0)) :
    (scaledLinearization g (waveFields X hX) φ i (fun _ => v) z).1 μ ν =
      (z 3 * (angleDeriv (depth φ z) * fderivWithin ℝ (depth φ) (domain φ) z (Pi.single μ 1))) •
        (X * Y - Y * X) := by
  simp [scaledLinearization, hy, linearization, jetLinearization, higgsIn_waveFields, hv, starTwo,
    connectionIn_waveFields hφ hz hy, fderiv_angle_depth hφ hz hy, hμ, mul_smul, smul_sub]

variable (hX) in
/-- On some constant pair the value of `y L` has no derivative at the boundary in the direction of
the normal coordinate. -/
theorem exists_not_differentiableWithinAt {o : Manifold.Orientation (𝓡∂ 4) Ball}
    (hφ : IsOrientedChart o φ) (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : Ball => TangentSpace (𝓡∂ 4) x)) (hz : z ∈ domain φ)
    (hz0 : z 3 = 0) {Y : 𝔸} (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (hXY : X * Y ≠ Y * X) :
    ∃ v : fieldValues G, ∀ f : ℝ → Target 𝔸,
      (∀ᶠ s in 𝓝[>] (0 : ℝ), f s =
        scaledLinearization g (waveFields X hX) φ i (fun _ => v) (z + s • Pi.single 3 1)) →
      ¬ DifferentiableWithinAt ℝ f (Ioi 0) 0 := by
  obtain ⟨μ, hμ⟩ := exists_fderivWithin_depth_ne_zero hφ hz hz0
  obtain ⟨ν, hν⟩ := exists_ne μ
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) (sub_ne_zero.2 hXY)
  obtain ⟨v, hv⟩ : ∃ v : fieldValues G, (v : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) = (Pi.single ν Y, 0) :=
    ⟨⟨_, fun κ => ⟨by
      by_cases h : κ = ν
      · simpa [h] using hY
      · simp [h], zero_mem _⟩⟩, rfl⟩
  refine ⟨v, fun f hf hd => ?_⟩
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  set γ : ℝ → Coord := fun s => z + s • Pi.single 3 1 with hγ
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = z := by simp [hγ]
  have hγ3 : ∀ s, γ s 3 = s := fun s => by simp [hγ, hz0]
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 (hU.preimage hγc) 0 (by
    rw [mem_preimage, hγ0]; exact (hUe ▸ hz).1)
  have hδ' : ∀ s ∈ Ioo 0 δ, γ s ∈ domain φ := fun s hs => hUe ▸ ⟨hδU (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hs.1]; exact hs.2),
      (hs.1.trans_eq (hγ3 s).symm).le⟩
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have hγT : Tendsto γ (𝓝[>] 0) (𝓝[domain φ] z) := tendsto_nhdsWithin_iff.2
    ⟨(hγc.tendsto' 0 z hγ0).mono_left nhdsWithin_le_nhds, hev.mono hδ'⟩
  have h1 := (continuousOn_mul_angleDeriv hφ.1 z hz).tendsto.comp hγT
  have h2 := (((contDiffOn_depth hφ.1).continuousOn_fderivWithin (uniqueDiffOn_domain φ)
    (by simp)).clm_apply (continuousOn_const (c := Pi.single μ (1 : ℝ))) z hz).tendsto.comp hγT
  set Λ : Target 𝔸 →L[ℝ] ℝ := l ∘L ContinuousLinearMap.proj ν ∘L ContinuousLinearMap.proj μ ∘L
    ContinuousLinearMap.fst ℝ _ _
  have hd' := (Λ.differentiableAt.comp_differentiableWithinAt (0 : ℝ) hd).hasDerivWithinAt
  have hF : ∀ᶠ s in 𝓝[>] (0 : ℝ), s * (angleDeriv (depth φ (γ s)) *
      fderivWithin ℝ (depth φ) (domain φ) (γ s) (Pi.single μ 1)) = (Λ ∘ f) s := by
    filter_upwards [hf, hev] with s hs hs'
    have e := scaledLinearization_waveFields (X := X) (hX := hX) (i := i) hφ.1 g (hδ' s hs')
      (by rw [hγ3]; exact hs'.1) hν.symm hv
    rw [Function.comp_apply, hs]
    refine ((congrArg l e).trans ?_).symm
    rw [map_smul, hl, smul_eq_mul, mul_one, hγ3]
  have hF0 : (Λ ∘ f) 0 = 0 := by
    refine tendsto_nhds_unique hd'.continuousWithinAt.tendsto (Tendsto.congr' hF ?_)
    simpa [hγ3, hz0, mul_assoc, Function.comp_def] using h1.mul h2
  refine not_tendsto_angleDeriv hδ ((contDiffOn_depth hφ.1).continuousOn.comp hγc.continuousOn hδ')
    (fun s hs => (depth_pos_iff hφ.1 (hδ' s hs)).2 (by rw [hγ3]; exact hs.1)) ?_ _
    ((((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd').div h2 hμ).congr' ?_)
  · have h0 : depth φ z = 0 := ((sub_nonneg.2 (pow_le_one₀ (norm_nonneg _)
      (param φ z).norm_val_le)).eq_or_lt.resolve_right fun h =>
        hz0.not_gt ((depth_pos_iff hφ.1 hz).1 h)).symm
    have h := ((contDiffOn_depth hφ.1).continuousOn z hz).tendsto.comp hγT
    rwa [h0] at h
  · filter_upwards [hF, self_mem_nhdsWithin, h2 (isOpen_ne.mem_nhds hμ)] with s hs (h0 : 0 < s) hm
    rw [Pi.div_apply, slope_def_field, hF0, ← hs, sub_zero, sub_zero, mul_div_cancel_left₀ _ h0.ne']
    exact mul_div_cancel_right₀ _ hm

variable (hX) in
/-- In a chart with a knot along its axis, no function on the blow-up of class `C¹` up to the faces
is the term of order zero of `y L`. -/
theorem not_contDiffOn_knotBlowUp {o : Manifold.Orientation (𝓡∂ 4) Ball}
    (hφ : IsOrientedChart o φ) (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞
      (EuclideanSpace ℝ (Fin 4)) (fun x : Ball => TangentSpace (𝓡∂ 4) x)) {t : ℝ}
    (ht : Pi.single 0 t ∈ domain φ) {Y : 𝔸} (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hXY : X * Y ≠ Y * X) {b : ℝ × ℝ × (Fin 3 → ℝ) → fieldValues G →L[ℝ] equationValues G}
    (hb : ∀ v, ∀ p ∈ knotBlowUp φ, 0 < knotBlowDown p 3 → (b p v : Target 𝔸) =
      scaledLinearization g (waveFields X hX) φ i (fun _ => v) (knotBlowDown p)) :
    ¬ ContDiffOn ℝ 1 b (knotBlowUp φ) := fun h => by
  obtain ⟨v, hv⟩ := exists_not_differentiableWithinAt hX (i := i) hφ g ht (by simp) hY hXY
  set c : ℝ → ℝ × ℝ × (Fin 3 → ℝ) := fun s => (t, s, Pi.single 2 1) with hc
  have hdown : ∀ s, knotBlowDown (c s) = Pi.single 0 t + s • Pi.single 3 1 := fun s => by
    ext μ
    fin_cases μ <;> simp [knotBlowDown, hc]
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hcont : Continuous fun s : ℝ => (Pi.single 0 t + s • Pi.single 3 1 : Coord) := by fun_prop
  have hmem : ∀ᶠ s in 𝓝[≥] (0 : ℝ), c s ∈ knotBlowUp φ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hU.preimage hcont).mem_nhds (x := 0) (by simpa using (hUe ▸ ht).1))] with s hs hsU
    exact ⟨hs, by simp [hc, Fin.sum_univ_three], by simp [hc], by
      rw [hdown, hUe]; exact ⟨hsU, by simpa using hs⟩⟩
  have hmem' := hmem.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine hv (fun s => b (c s) v) ?_ ?_
  · filter_upwards [hmem', self_mem_nhdsWithin] with s hs h0
    rw [hb v _ hs (by rw [hdown]; simpa using h0), hdown]
  · have hd := (h.differentiableOn one_ne_zero _ (hmem.self_of_nhdsWithin self_mem_Ici)).comp
      (0 : ℝ) (show DifferentiableWithinAt ℝ c (c ⁻¹' knotBlowUp φ) 0 by fun_prop)
      (mapsTo_preimage _ _)
    exact (equationValues G).subtypeL.differentiableAt.comp_differentiableWithinAt (0 : ℝ)
      ((hd.mono_of_mem_nhdsWithin hmem').clm_apply (differentiableWithinAt_const v))

end ComparisonTheorems.IteratedEdge

end
