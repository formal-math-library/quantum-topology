/-
Test paths along a trajectory of index two.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.KernelOrbit
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientPath

/-!
# Test paths along a trajectory of index two

Along a trajectory with the kernel spanned by the velocity and a section `k` a bump times the
velocity and a bump times the gradient of a perturbation are smooth paths of forms of compact
support orthogonal to the orbits whose pairings with the two kernel sections form a regular
matrix.  So the adjoint equation is solvable up to them with one bound.

## Main results

* `FarTopology.InstantonClosed.exists_bump_integral_ne_zero`: a bump detects a continuous function.
* `FarTopology.InstantonClosed.exists_testPaths`: the test paths.
* `FarTopology.InstantonClosed.exists_adjoint_bound_of_testPaths`: the adjoint solutions up to
  test paths.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A bump about a point where a continuous function does not vanish has a nonzero integral
against it. -/
theorem exists_bump_integral_ne_zero {F : ℝ → ℝ} (hF : Continuous F) {t : ℝ} (ht : F t ≠ 0) :
    ∃ (ρ : ℝ → ℝ) (a b : ℝ), ContDiff ℝ ∞ ρ ∧ a ≤ b ∧ (∀ s, s ∉ Icc a b → ρ s = 0) ∧
      ∫ s, ρ s * F s ≠ 0 := by
  obtain ⟨δ, hδ, hsign⟩ := Metric.eventually_nhds_iff_ball.1
    (((hF.mul continuous_const).tendsto t).eventually
      (eventually_gt_nhds (mul_self_pos.2 ht)))
  let ρ : ContDiffBump t := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hsupp : ∀ s, s ∉ Icc (t - δ) (t + δ) → ρ s = 0 := fun s hs =>
    ρ.zero_of_le_dist (le_of_not_gt fun h => hs
      (Real.closedBall_eq_Icc ▸ Metric.mem_closedBall.2 h.le))
  have hc : Continuous fun s => ρ s * F s * F t := (ρ.continuous.mul hF).mul continuous_const
  have hpos : 0 < ∫ s, ρ s * F s * F t :=
    integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport
        ((ρ.hasCompactSupport.mul_right).mul_right)) (fun s => by
        by_cases h : s ∈ Metric.ball t δ
        · rw [mul_assoc]
          exact mul_nonneg ρ.nonneg (hsign s h).le
        · simp [ρ.zero_of_le_dist (le_of_not_gt fun h' => h (Metric.mem_ball.2 h'))]) (x := t)
      (by
        rw [ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le), one_mul]
        exact mul_ne_zero ht ht)
  refine ⟨ρ, t - δ, t + δ, ρ.contDiff, by linarith, hsupp, fun h0 => hpos.ne' ?_⟩
  rw [integral_mul_const, h0, zero_mul]

/-- Test paths pairing regularly with bounded paths take up the components of a forcing along
these, with coefficients bounded by its integral. -/
theorem exists_testCoefficients {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {h w : ι → ℝ → E} {a b : ℝ} (hh : ∀ i, Continuous (h i))
    (hhs : ∀ i t, t ∉ Icc a b → h i t = 0) (hwc : ∀ j, Continuous (w j)) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ j t, ‖w j t‖ ≤ S) (hdet : (Matrix.of fun i j => ∫ t, ⟪h i t, w j t⟫).det ≠ 0) :
    ∃ K, 0 ≤ K ∧ ∀ (ρ : ℝ → ℝ) (f : E) (l r : ℝ), l ≤ r → Continuous ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) → ∃ m : ι → ℝ,
        (∀ i, |m i| ≤ K * ∫ t in l..r, ‖ρ t • f‖) ∧
        ∀ j, Integrable (fun t => ⟪∑ i, m i • h i t - ρ t • f, w j t⟫) ∧
          ∫ t, ⟪∑ i, m i • h i t - ρ t • f, w j t⟫ = 0 := by
  set J := Matrix.of fun i j => ∫ t, ⟪h i t, w j t⟫
  refine ⟨(∑ i, ∑ j, |J⁻¹ j i|) * S, by positivity, fun ρ f l r hlr hρc hρs => ?_⟩
  set q : ι → ℝ := fun j => ∫ t, ρ t * ⟪f, w j t⟫
  have hq : ∀ j, |q j| ≤ S * ∫ t in l..r, ‖ρ t • f‖ := fun j => by
    simp only [q]
    rw [integral_eq_intervalIntegral_of_forall hlr fun t ht => by rw [hρs t ht, zero_mul],
      ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hlr).trans
      (intervalIntegral.integral_mono_on hlr
        ((hρc.mul (continuous_const.inner (hwc j))).abs.intervalIntegrable _ _)
        (((hρc.smul continuous_const).norm.const_mul S).intervalIntegrable _ _) fun t _ => ?_)
    rw [abs_mul, norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_comm S, mul_assoc, mul_comm S]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hS j t) (norm_nonneg _))) (abs_nonneg _)
  have hint : ∀ {F : ℝ → ℝ} {p p' : ℝ}, Continuous F → (∀ t, t ∉ Icc p p' → F t = 0) →
      Integrable F := fun {F p p'} hF hs =>
    hF.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := p) (b := p')) hs)
  have hI : 0 ≤ ∫ t in l..r, ‖ρ t • f‖ :=
    intervalIntegral.integral_nonneg hlr fun t _ => norm_nonneg _
  refine ⟨Matrix.vecMul q J⁻¹, fun i => ?_, fun j => ⟨?_, ?_⟩⟩
  · refine le_trans (Finset.abs_sum_le_sum_abs (fun j => q j * J⁻¹ j i) Finset.univ) ?_
    calc ∑ j, |q j * J⁻¹ j i| ≤ ∑ j, |J⁻¹ j i| * (S * ∫ t in l..r, ‖ρ t • f‖) :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (hq j) (abs_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun i => ∑ j, |J⁻¹ j i|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
            (Finset.mem_univ i)) (by positivity)
  · refine hint (((continuous_finsetSum _ fun i _ => (hh i).const_smul _).sub
      (hρc.smul continuous_const)).inner (hwc j)) (p := min a l) (p' := max b r) fun t ht => ?_
    rw [hρs t fun h => ht ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩,
      Finset.sum_eq_zero fun i _ => by rw [hhs i t fun h =>
        ht ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩, smul_zero],
      zero_smul, sub_zero, inner_zero_left]
  · have hi : ∀ i, Integrable fun t => Matrix.vecMul q J⁻¹ i * ⟪h i t, w j t⟫ := fun i =>
      (hint (F := fun t => ⟪h i t, w j t⟫) ((hh i).inner (hwc j))
        (fun t ht => by rw [hhs i t ht, inner_zero_left])).const_mul _
    have hi' : Integrable fun t => ρ t * ⟪f, w j t⟫ :=
      hint (hρc.mul (continuous_const.inner (hwc j))) fun t ht => by rw [hρs t ht, zero_mul]
    simp only [inner_sub_left, sum_inner, real_inner_smul_left]
    rw [integral_sub (integrable_finsetSum _ fun i _ => hi i) hi',
      integral_finsetSum _ fun i _ => hi i, sub_eq_zero]
    simp only [integral_const_mul]
    show Matrix.vecMul (Matrix.vecMul q J⁻¹) J j = q j
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {Z : ℝ → Form M} {k : PairPath M}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The field of the velocity is that of the vector field. -/
theorem fieldPath_velocity (hZ : IsFlowLine P π α β Z) (t : ℝ) :
    (isBddPairPath_of_mem_sections (velocity_mem_sections hZ)).fieldPath t =
      (vectorFieldForm P π (hZ.1 t) : PairFields e) :=
  toPair_injective (by
    rw [IsBddPairPath.toPair_fieldPath, toPair_vectorFieldForm_flowLine hZ])

omit [T2Space M] [ConnectedSpace M] in
/-- A section in the kernel moves by the Hessian. -/
theorem timeDeriv_fieldPath_of_kernel (hZ : IsFlowLine P π α β Z) (hk : k ∈ sections e)
    (hk0 : linearizedOperator P π Z k = 0) (t : ℝ) :
    (isBddPairPath_of_mem_sections hk).timeDeriv.fieldPath t =
      hessianEnd P π (hZ.1 t) ((isBddPairPath_of_mem_sections hk).fieldPath t) :=
  toPair_injective (by
    rw [IsBddPairPath.toPair_fieldPath, toPair_hessianEnd, IsBddPairPath.toPair_fieldPath]
    exact sub_eq_zero.1 (congrFun hk0 t))

/-- The pairings of paths of forms with the velocity and with a section. -/
def testPairing (hZ : IsFlowLine P π α β Z) (hk : k ∈ sections e)
    (h : Fin 2 → ℝ → formFields e) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => ∫ t, ⟪h i t, (![vectorFieldForm P π (hZ.1 t),
    formProj ((isBddPairPath_of_mem_sections hk).fieldPath t)] j : formFields e)⟫

/-- **The test paths.**  Along a trajectory of irreducible connections with moving velocity and a
second section of the kernel two smooth paths of forms of compact support, orthogonal to the
orbits, pair regularly with the velocity and the section. -/
theorem exists_testPaths (hZ : IsFlowLine P π α β Z) (hα : IsConnection α) (hβ : IsConnection β)
    (hirr : ∀ t, IsIrreducible e (Z t)) {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖gaugeEnd (hZ.1 t) ψ‖)
    (hv : ∃ t, vectorFieldForm P π (hZ.1 t) ≠ 0) (hk : k ∈ sections e)
    (hk0 : linearizedOperator P π Z k = 0) (hkv : ∀ r : ℝ, k ≠ r • velocity Z) :
    ∃ (h : Fin 2 → ℝ → formFields e) (a b : ℝ), a ≤ b ∧ (∀ i, Continuous (h i)) ∧
      (∀ i t, t ∉ Icc a b → h i t = 0) ∧ (∀ i t ψ, ⟪h i t, gaugeEnd (hZ.1 t) ψ⟫ = 0) ∧
      (∀ i, (fun t => toPair (h i t : PairFields e)) ∈ smoothPaths M) ∧
      (testPairing hZ hk h).det ≠ 0 := by
  obtain ⟨Q⟩ := InstantonFloer.Closed.nonempty_perturbationSpace (e := e)
  have hV : IsBddPairPath e (velocity Z) := isBddPairPath_of_mem_sections (velocity_mem_sections hZ)
  have hK : IsBddPairPath e k := isBddPairPath_of_mem_sections hk
  set V : ℝ → formFields e := fun t => vectorFieldForm P π (hZ.1 t) with hVdef
  set a : ℝ → formFields e := fun t => formProj (hK.fieldPath t) with hadef
  have hVc : Continuous V := (exists_norm_vectorFieldForm_le hZ hα hβ).1
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_formProj_of_kernel hZ hK (timeDeriv_fieldPath_of_kernel hZ hk hk0) t).continuousAt
  -- the first window
  obtain ⟨t₁, ht₁⟩ := hv
  obtain ⟨ρ₁, a₁, b₁, hρ₁, hab₁, hρ₁s, hJ⟩ := exists_bump_integral_ne_zero
    (F := fun t => ⟪V t, V t⟫) (hVc.inner hVc) (t := t₁) (inner_self_ne_zero.2 ht₁)
  set J := ∫ t, ρ₁ t * ⟪V t, V t⟫
  set μ := (∫ t, ρ₁ t * ⟪V t, a t⟫) / J
  -- the second window
  have hk' : k - μ • velocity Z ∈ sections e := by
    simp only [← coe_sectionsSubmodule] at hk ⊢
    refine sub_mem hk (Submodule.smul_mem _ _ ?_)
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact velocity_mem_sections hZ
  have hK' := isBddPairPath_of_mem_sections hk'
  have hfield : ∀ t, hK'.fieldPath t = hK.fieldPath t - μ • (V t : PairFields e) := fun t =>
    toPair_injective (by
      rw [map_sub, map_smul, IsBddPairPath.toPair_fieldPath, IsBddPairPath.toPair_fieldPath,
        toPair_vectorFieldForm_flowLine hZ]
      rfl)
  obtain ⟨ρ, t₂, ht₂⟩ := exists_inner_gradient_ne_zero Q hZ hα hβ hirr hκ hκd hK'
    (fun t => by
      rw [(hasDerivAt_fields hK' t).unique (((hasDerivAt_fields hK t).sub
          ((hasDerivAt_fields hV t).const_smul μ)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by rw [hfield, ← fieldPath_velocity hZ]; rfl)),
        timeDeriv_fieldPath_of_kernel hZ hk hk0,
        timeDeriv_fieldPath_of_kernel hZ (velocity_mem_sections hZ)
          (linearizedOperator_velocity hZ), hfield, map_sub, map_smul, fieldPath_velocity hZ])
    (tendsto_norm_fieldPath_of_mem_sections hK' hk') (by
      by_contra! h0
      exact hkv μ (sub_eq_zero.1 (funext fun t => by
        rw [← IsBddPairPath.toPair_fieldPath hK' t, h0 t, map_zero]; rfl)))
  set g : ℝ → formFields e := fun t => gradientFieldForm Q.toPerturbationFamily ρ (hZ.1 t)
  have hG : IsBddPairPath e fun t => toPair (g t : PairFields e) :=
    isBddPairPath_toPair hα (isBddFieldPath_gradient Q.toPerturbationFamily hα hZ.1
      (isBddPairPath_sub_of_isFlowLine hZ hα hβ hα) ρ).1
  have hgc : Continuous g := by
    refine continuous_induced_rng.2 ((continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_fields hG t).continuousAt).congr fun t => toPair_injective ?_)
    rw [IsBddPairPath.toPair_fieldPath]
    rfl
  have hne : ⟪a t₂ - μ • V t₂, g t₂⟫ ≠ 0 := by
    rw [hfield, map_sub, map_smul, formProj_coe] at ht₂
    exact ht₂
  obtain ⟨ρ₂, a₂, b₂, hρ₂, hab₂, hρ₂s, hint⟩ := exists_bump_integral_ne_zero
    (F := fun t => ⟪a t - μ • V t, g t⟫) ((hac.sub (hVc.const_smul μ)).inner hgc) hne
  refine ⟨![fun t => ρ₁ t • V t, fun t => ρ₂ t • g t], min a₁ a₂, max b₁ b₂,
    (min_le_left _ _).trans (hab₁.trans (le_max_left _ _)), ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨hρ₁.continuous.smul hVc, hρ₂.continuous.smul hgc⟩
  · refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · simp [hρ₁s t fun h => ht ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩]
    · simp [hρ₂s t fun h => ht ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]
  · refine Fin.forall_fin_two.2 ⟨fun t ψ => ?_, fun t ψ => ?_⟩
    · show ⟪ρ₁ t • vectorFieldForm P π (hZ.1 t), _⟫ = 0
      rw [real_inner_smul_left, inner_vectorFieldForm_gaugeEnd, mul_zero]
    · show ⟪ρ₂ t • gradientFieldForm Q.toPerturbationFamily ρ (hZ.1 t), _⟫ = 0
      rw [real_inner_smul_left, inner_gradientFieldForm_gaugeEnd, mul_zero]
  · have hsm : ∀ {r : ℝ → ℝ}, ContDiff ℝ ∞ r → ∀ {w : PairPath M}, IsBddPairPath e w →
        (fun t => r t • w t) ∈ smoothPaths M := fun {r} hr {w} hw =>
      ⟨isSmoothPairPath_smul ⟨hw.smooth_fst, hw.smooth_snd⟩ hr, fun t x =>
        ⟨by simp [(hw.re_eq_zero t x).1], fun i => by simp [(hw.re_eq_zero t x).2 i]⟩⟩
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · convert hsm hρ₁ hV using 1
      funext t
      simp [V, toPair_vectorFieldForm_flowLine hZ]
    · convert hsm hρ₂ hG using 1
      funext t
      simp
  · have hi : ∀ {p : ℝ → ℝ} {l r : ℝ}, (∀ s, s ∉ Icc l r → p s = 0) → Continuous p →
        ∀ {q : ℝ → ℝ}, Continuous q → Integrable fun s => p s * q s := fun {p l r} hs hp {q} hq =>
      (hp.mul hq).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_Icc (a := l) (b := r))
        fun s hs' => by simp [hs s hs'])
    have hμ : ∫ t, ρ₁ t * ⟪V t, a t⟫ = μ * J := (div_mul_cancel₀ _ hJ).symm
    have h22 : ∫ t, ρ₂ t * ⟪a t - μ • V t, g t⟫ =
        (∫ t, ρ₂ t * ⟪g t, a t⟫) - μ * ∫ t, ρ₂ t * ⟪g t, V t⟫ := by
      rw [← integral_const_mul, ← integral_sub (hi hρ₂s hρ₂.continuous (hgc.inner hac))
        ((hi hρ₂s hρ₂.continuous (hgc.inner hVc)).const_mul μ)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [real_inner_comm (g t)]
      simp only [inner_sub_right, real_inner_smul_right]
      ring
    rw [Matrix.det_fin_two]
    simp only [testPairing, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_smul_left]
    change J * (∫ t, ρ₂ t * ⟪g t, a t⟫) - (∫ t, ρ₁ t * ⟪V t, a t⟫) * (∫ t, ρ₂ t * ⟪g t, V t⟫) ≠ 0
    rw [hμ, show J * (∫ t, ρ₂ t * ⟪g t, a t⟫) - μ * J * (∫ t, ρ₂ t * ⟪g t, V t⟫) =
      J * ∫ t, ρ₂ t * ⟪a t - μ • V t, g t⟫ by rw [h22]; ring]
    exact mul_ne_zero hJ hint

/-- **The adjoint solutions asked for uniqueness** along a regular trajectory whose kernel is
spanned by the velocity and a section, up to test paths pairing regularly with the two. -/
theorem exists_adjoint_bound_of_testPaths (hZ : IsFlowLine P π α β Z) (hα : IsConnection α)
    (hβ : IsConnection β) (hreg : IsRegular P π Z)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hk : k ∈ sections e)
    (hk0 : linearizedOperator P π Z k = 0)
    (hspan : ∀ u ∈ sections e, linearizedOperator P π Z u = 0 →
      ∃ r s : ℝ, u = r • velocity Z + s • k)
    {h : Fin 2 → ℝ → formFields e} {a b : ℝ} (hab : a ≤ b) (hh : ∀ i, Continuous (h i))
    (hhs : ∀ i t, t ∉ Icc a b → h i t = 0)
    (hsm : ∀ i, (fun t => toPair (h i t : PairFields e)) ∈ smoothPaths M)
    (hdet : (testPairing hZ hk h).det ≠ 0) :
    ∃ c, 0 ≤ c ∧ ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u) (m : Fin 2 → ℝ),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t, hu.timeDeriv.fieldPath t + hessianEnd P π (hZ.1 t) (hu.fieldPath t) =
          ((∑ i, m i • h i t - ρ t • f : formFields e) : PairFields e)) ∧
        ∀ R, 0 ≤ R → ∫ t in -R..R, ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_formProj_le hZ hα hβ hreg hinjα hinjβ
  have hK : IsBddPairPath e k := isBddPairPath_of_mem_sections hk
  set w : Fin 2 → ℝ → formFields e := fun j t =>
    ![vectorFieldForm P π (hZ.1 t), formProj (hK.fieldPath t)] j
  have hwc : ∀ j, Continuous (w j) := Fin.forall_fin_two.2
    ⟨(exists_norm_vectorFieldForm_le hZ hα hβ).1, continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_formProj_of_kernel hZ hK (timeDeriv_fieldPath_of_kernel hZ hk hk0)
          t).continuousAt⟩
  obtain ⟨S, hS0, hS⟩ : ∃ S, 0 ≤ S ∧ ∀ j t, ‖w j t‖ ≤ S := by
    obtain ⟨-, S₁, hS₁, h₁⟩ := exists_norm_vectorFieldForm_le hZ hα hβ
    obtain ⟨D, hD⟩ := hK.exists_bound 0 []
    refine ⟨max S₁ |2 * meanNorm e.toFun (fun _ : M => (1 : ℝ)) * max D 0|,
      le_max_of_le_left hS₁, Fin.forall_fin_two.2 ⟨fun t => (h₁ t).trans (le_max_left _ _),
        fun t => (norm_formProj_le _).trans ?_⟩⟩
    refine ((norm_fields_le _ (le_max_right D 0) fun x => ?_).trans (le_abs_self _)).trans
      (le_max_right _ _)
    rw [IsBddPairPath.toPair_fieldPath]
    exact ⟨(hD t x).1.trans (le_max_left _ _), fun i => ((hD t x).2 i).trans (le_max_left _ _)⟩
  obtain ⟨K, hK0, hK'⟩ := exists_testCoefficients hh hhs hwc hS0 hS hdet
  set H₁ := ∑ i, ∫ t in a..b, ‖h i t‖
  have hH₁ : 0 ≤ H₁ := Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  refine ⟨C * (K * H₁ + 1), by positivity, fun ρ f l r hlr hρ hρs => ?_⟩
  set I := ∫ t in l..r, ‖ρ t • f‖
  have hρc := hρ.continuous
  obtain ⟨m, hmb, hzero⟩ := hK' ρ f l r hlr hρc hρs
  have hg₂ : (fun t => ρ t • toPair (f : PairFields e)) ∈ smoothPaths M := by
    obtain ⟨hf1, hfr, hf2⟩ := isSmoothPair_toPair (f : PairFields e)
    exact ⟨isSmoothPairPath_smul ⟨hf1.comp contMDiff_snd, fun a => (hf2 a).1.comp contMDiff_snd⟩ hρ,
      fun t x => ⟨by simp [hfr x], fun a => by simp [(hf2 a).2 x]⟩⟩
  set g : smoothPaths M := (∑ i, m i • ⟨_, hsm i⟩) - ⟨_, hg₂⟩
  have hfield : ∀ t, smoothField e ⟨(g : PairPath M), g.2⟩ t =
      ((∑ i, m i • h i t - ρ t • f : formFields e) : PairFields e) :=
      fun t => toPair_injective <| by
    rw [toPair_smoothField]
    simp [g, Fin.sum_univ_two]
  have hgR : ∀ t, |a| + |b| + |l| + |r| < |t| → (g : PairPath M) t = 0 := fun t ht => by
    have h1 : ∀ i, h i t = 0 := fun i => hhs i t fun h => ht.not_ge
      (abs_le.2 ⟨by linarith [h.1, neg_abs_le a, abs_nonneg b, abs_nonneg l, abs_nonneg r],
        by linarith [h.2, le_abs_self b, abs_nonneg a, abs_nonneg l, abs_nonneg r]⟩)
    have h2 : ρ t = 0 := hρs t fun h => ht.not_ge
      (abs_le.2 ⟨by linarith [h.1, neg_abs_le l, abs_nonneg b, abs_nonneg a, abs_nonneg r],
        by linarith [h.2, le_abs_self r, abs_nonneg a, abs_nonneg l, abs_nonneg b]⟩)
    simp [g, Fin.sum_univ_two, h1, h2]
  have hgc : Continuous fun t => ∑ i, m i • h i t - ρ t • f :=
    (continuous_finsetSum _ fun i _ => (hh i).const_smul (m i)).sub (hρc.smul continuous_const)
  obtain ⟨u, hu, hus, heq⟩ := exists_adjointSolution_orthogonal_sections hZ hα hβ hinjα hinjβ g.2
    hgR (fun v hv => by
      obtain ⟨r', s', hrs⟩ := hspan _ (mem_sections v) hv
      have hvf : ∀ t, smoothField e ⟨v, sectionsSubmodule_le_smoothPaths v.2⟩ t =
          r' • (vectorFieldForm P π (hZ.1 t) : PairFields e) + s' • hK.fieldPath t := fun t =>
        toPair_injective (by
          rw [toPair_smoothField, map_add, map_smul, map_smul,
            toPair_vectorFieldForm_flowLine hZ, IsBddPairPath.toPair_fieldPath]
          exact congrFun hrs t)
      have hpr : ∀ (x : formFields e) (y : PairFields e),
          ⟪(x : PairFields e), y⟫ = ⟪x, formProj y⟫ := fun x y => by
        rw [real_inner_comm, ← inner_formProj, real_inner_comm]
      calc _ = ∫ t, (r' * ⟪∑ i, m i • h i t - ρ t • f, w 0 t⟫ +
            s' * ⟪∑ i, m i • h i t - ρ t • f, w 1 t⟫) := by
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            dsimp only
            rw [hfield, hvf, inner_add_right, real_inner_smul_right, real_inner_smul_right, hpr,
              hpr, formProj_coe]
            rfl
        _ = 0 := by
            rw [integral_add ((hzero 0).1.const_mul r') ((hzero 1).1.const_mul s'),
                integral_const_mul,
              integral_const_mul, (hzero 0).2, (hzero 1).2, mul_zero, mul_zero, add_zero])
  refine ⟨u, hu, m, tendsto_norm_fieldPath_of_mem_sections hu hus,
    tendsto_norm_fieldPath_of_mem_sections hu.timeDeriv (timeDeriv_mem_sections hus),
    fun t => (heq t).trans (hfield t), fun R hR => ?_⟩
  refine (hC hu _ ((K * H₁ + 1) * I) (tendsto_norm_fieldPath_of_mem_sections hu hus) hgc
    (fun t => (heq t).trans (hfield t)) (fun R' hR' => ?_) R hR).trans_eq (by ring)
  have hi : ∀ {k : ℝ → formFields e} {p q : ℝ}, Continuous k → p ≤ q →
      (∀ t, t ∉ Icc p q → k t = 0) → ∫ t in -R'..R', ‖k t‖ ≤ ∫ t in p..q, ‖k t‖ :=
    fun {k p q} hk hpq h => by
      rw [← integral_eq_intervalIntegral_of_forall hpq fun t ht => by rw [h t ht, norm_zero],
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral (hk.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.intro isCompact_Icc fun t ht => by rw [h t ht, norm_zero]))
        (ae_of_all _ fun t => norm_nonneg _)
  have hc₁ : Continuous fun t => ρ t • f := hρc.smul continuous_const
  calc ∫ t in -R'..R', ‖∑ i, m i • h i t - ρ t • f‖
      ≤ ∫ t in -R'..R', ((∑ i, |m i| * ‖h i t‖) + ‖ρ t • f‖) :=
        intervalIntegral.integral_mono_on (by linarith) (hgc.norm.intervalIntegrable _ _)
          (((continuous_finsetSum _ fun i _ => (hh i).norm.const_mul _).add
            hc₁.norm).intervalIntegrable _ _) fun t _ => (norm_sub_le _ _).trans
              (add_le_add ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
                rw [norm_smul, Real.norm_eq_abs])) le_rfl)
    _ ≤ (K * I) * H₁ + I := by
        rw [intervalIntegral.integral_add ((continuous_finsetSum _ fun i _ =>
            (hh i).norm.const_mul _).intervalIntegrable _ _) (hc₁.norm.intervalIntegrable _ _),
          intervalIntegral.integral_finsetSum fun i _ =>
            ((hh i).norm.const_mul _).intervalIntegrable _ _, Finset.mul_sum]
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
          (hi hc₁ hlr fun t ht => by rw [hρs t ht, zero_smul])
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul (hmb i) (hi (hh i) hab (hhs i))
          (intervalIntegral.integral_nonneg (by linarith) fun t _ => norm_nonneg _)
          ((abs_nonneg _).trans (hmb i))
    _ = _ := by ring

end FarTopology.InstantonClosed
