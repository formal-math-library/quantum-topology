/-
The gap of small perturbations on forms at the trivial connection, modulo exact forms.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.ScheduledData
import Canon.InstantonFloer.Closed.Proofs.Trajectory.SliceGap
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FrameInterior
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingSides
import Canon.InstantonFloer.Closed.Proofs.Grading.TrivialKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerOrbit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFamily

/-!
# The gap at the trivial connection modulo exact forms

At the trivial connection exact forms are killed by the curl and by the derivative of every
gradient.  For a small perturbation a form differs from an exact one by a coclosed form, so it is
bounded, modulo exact forms, by its image under the linearised curvature and gradient, with one
constant for all multiples in `[0, 1]`.  The same holds where the second perturbation is still
small or the first is switched off.

## Main results

* `FarTopology.InstantonClosed.gradientDeriv_covDeriv_trivial`: exact forms are killed.
* `FarTopology.InstantonClosed.exists_sub_exact_le_of_isSmall`: the gap of a small perturbation.
* `FarTopology.InstantonClosed.exists_sub_exact_le_switched`: the gap while switching.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- An exact form of imaginary functions at the trivial connection. -/
theorem isConnection_exact {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) : IsConnection (covDeriv e 0 ξ) :=
  Casson.isConnection_covDeriv_of_smooth isConnection_trivial hξ hre

omit [T2Space M] in
/-- **The derivative of every gradient kills exact forms** at the trivial connection. -/
theorem gradientDeriv_covDeriv_trivial (P : PerturbationFamily e) (ρ : P.Element) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) :
    P.gradientDeriv ρ 0 (covDeriv e 0 ξ) = 0 := by
  obtain ⟨g, hg, hgs, hg0, hv, -⟩ := exists_gauge_path (e := e) isConnection_trivial hξ hre
  funext a x
  have h := hasDerivAt_gradient_path (P := P) (π := ρ) hgs
    (fun s => isConnection_gaugeTransform e (hg s) isConnection_trivial) 0 a x
  rw [hg0, hv] at h
  refine h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq
    (.of_forall fun s => ?_))
  beta_reduce
  rw [P.gradient_gaugeTransform ρ (hg s) isConnection_trivial, gradient_zero P ρ]
  simp

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The curl of an exact form at the trivial connection vanishes. -/
theorem starCovCurl_covDeriv_trivial {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) : starCovCurl e 0 (covDeriv e 0 ξ) = 0 := by
  funext a x
  rw [Casson.starCovCurl_covDeriv_eq_lie isConnection_trivial hξ hre]
  have h0 : ∀ a x, e.deriv a (0 : M → ℍ[ℝ]) x = 0 := fun a x => deriv_const' e a 0 x
  simp [starCurvature, h0, Ring.lie_def]

omit [T2Space M] in
/-- The derivative of the gradient of a multiple of a perturbation. -/
theorem gradientDeriv_smul_element (P : PerturbationFamily e) (c : ℝ) (π : P.Element) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) :
    P.gradientDeriv (c • π) A b = c • P.gradientDeriv π A b := by
  funext a x
  refine ((hasDerivAt_gradient_zero P π hA hb a x).const_smul c
    |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).deriv
  rw [gradient_smul_element P c π (hA.add (hb.smul r))]
  rfl

omit [T2Space M] in
/-- A derivative of a gradient does not see exact forms. -/
theorem gradientDeriv_sub_exact (P : PerturbationFamily e) (ρ : P.Element) {b : Form M}
    (hb : IsConnection b) {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) :
    P.gradientDeriv ρ 0 (b - covDeriv e 0 ξ) = P.gradientDeriv ρ 0 b := by
  have h := gradientDeriv_add P ρ isConnection_trivial (hb.sub (isConnection_exact (e := e) hξ hre))
    (isConnection_exact (e := e) hξ hre)
  rwa [sub_add_cancel, gradientDeriv_covDeriv_trivial P ρ hξ hre, add_zero, eq_comm] at h

/-- **A form is bounded, modulo exact forms, by its image** under the curl plus the derivative of
the gradient of a non-degenerate perturbation. -/
theorem exists_sub_exact_le_of_isNondegenerate (hnd : IsNondegenerate P π 0) :
    ∃ C > 0, ∀ b : Form M, IsConnection b → ∃ ξ : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
        l2Inner e (b - covDeriv e 0 ξ) (b - covDeriv e 0 ξ) ≤
          C * l2Inner e (starCovCurl e 0 b + P.gradientDeriv π 0 b)
            (starCovCurl e 0 b + P.gradientDeriv π 0 b) := by
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  obtain ⟨C, hC, hgap⟩ := exists_gap_of_isNondegenerate P h0 hnd
  refine ⟨C, hC, fun b hb => ?_⟩
  obtain ⟨u, hu, -⟩ := (solvableOperator_hessianEnd P π h0).exists_apply_sub_eq 0
    (f := formField e b hb) fun z hz => by
      rw [zero_smul] at hz
      have hz' : hessian P π 0 (toPair z) = 0 := by rw [← toPair_hessianEnd P π h0, hz, map_zero]
      rw [inner_formField, (hnd _ (isSmoothPair_toPair z) hz').1]
      simp [l2Inner]
  rw [zero_smul, sub_zero] at hu
  have hu' := congrArg toPair hu
  rw [toPair_hessianEnd, toPair_formField] at hu'
  set ξ := (toPair u).1 with hξdef
  set v := (toPair u).2 with hvdef
  obtain ⟨hξ, hre, hv⟩ := isSmoothPair_toPair u
  have h2 : covDeriv e 0 ξ + starCovCurl e 0 v + P.gradientDeriv π 0 v = b := congrArg Prod.snd hu'
  set b' := b - covDeriv e 0 ξ with hb'def
  have hdξ : IsConnection (covDeriv e 0 ξ) := isConnection_exact hξ hre
  have hb' : IsConnection b' := hb.sub hdξ
  have hb'v : b' = starCovCurl e 0 v + P.gradientDeriv π 0 v := by
    rw [hb'def, ← h2]
    abel
  refine ⟨ξ, hξ, hre, ?_⟩
  -- the rest is coclosed
  have hco : covAdjoint e 0 b' = 0 :=
    covAdjoint_eq_zero_of_forall_l2Inner h0 hb' fun ψ hψ hψre => by
    have hdψ : IsConnection (covDeriv e 0 ψ) := isConnection_exact hψ hψre
    have h1 := l2Inner_add_smul_left e
      (fun a => (isConnection_starCovCurl_zero (e := e) hv a).1.continuous)
      (fun a => (isConnection_gradientDeriv P π h0 hv a).1.continuous)
      (fun a => (hdψ a).1.continuous) 1 1
    rw [one_smul, one_smul, one_mul, one_mul] at h1
    rw [hb'v, h1, l2Inner_starCovCurl_comm e h0 hv hdψ, l2Inner_gradientDeriv_comm P π h0 hv hdψ,
      gradientDeriv_covDeriv_trivial P π hψ hψre, starCovCurl_covDeriv_trivial hψ hψre]
    simp [l2Inner]
  -- the image is that of the form
  have himage : starCovCurl e 0 b' + P.gradientDeriv π 0 b' =
      starCovCurl e 0 b + P.gradientDeriv π 0 b := by
    have h := starCovCurl_zero_add (e := e) hb' hdξ
    rw [hb'def, sub_add_cancel, starCovCurl_covDeriv_trivial hξ hre, add_zero] at h
    rw [hb'def, gradientDeriv_sub_exact P π hb hξ hre, h]
  have hpair : hessian P π 0 ((0 : M → ℍ[ℝ]), b') =
      ((0 : M → ℍ[ℝ]), starCovCurl e 0 b + P.gradientDeriv π 0 b) := by
    rw [← himage, ← snd_extendedHessian_zero]
    refine Prod.ext ?_ rfl
    simpa [hessian, extendedHessian] using hco
  have h := hgap ((0 : M → ℍ[ℝ]), b') ⟨contMDiff_const, fun _ => by simp, hb'⟩ rfl
  rw [hpair] at h
  simpa [pairInner, l2Inner, b'] using h

/-- **The gap of a small perturbation modulo exact forms**, for all its multiples in `[0, 1]`. -/
theorem exists_sub_exact_le_of_isSmall (hπ : IsSmall P π) :
    ∃ C > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b : Form M, IsConnection b → ∃ ξ : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
        l2Inner e (b - covDeriv e 0 ξ) (b - covDeriv e 0 ξ) ≤
          C * l2Inner e (starCovCurl e 0 b + P.gradientDeriv (s • π) 0 b)
            (starCovCurl e 0 b + P.gradientDeriv (s • π) 0 b) := by
  obtain ⟨r, hπr, hball⟩ := hπ
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  obtain ⟨K, -, hK⟩ := exists_l2_gradientDeriv_le P
  set U := (K * P.norm π) ^ 2
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).induction_on
    (p := fun S => ∃ C > 0, ∀ s ∈ S, ∀ b : Form M, IsConnection b → ∃ ξ : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
        l2Inner e (b - covDeriv e 0 ξ) (b - covDeriv e 0 ξ) ≤
          C * l2Inner e (starCovCurl e 0 b + P.gradientDeriv (s • π) 0 b)
            (starCovCurl e 0 b + P.gradientDeriv (s • π) 0 b))
    ⟨1, one_pos, fun s hs => hs.elim⟩ (fun S T hST ⟨C, hC, h⟩ => ⟨C, hC, fun s hs => h s (hST hs)⟩)
    (fun S T ⟨C, hC, h⟩ ⟨D, hD, h'⟩ => ⟨C + D, by positivity, fun s hs b hb => ?_⟩)
    fun s₀ hs₀ => ?_
  · rcases hs with hs | hs
    · obtain ⟨ξ, h1, h2, h3⟩ := h s hs b hb
      exact ⟨ξ, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (by linarith) (l2Inner_self_nonneg _))⟩
    · obtain ⟨ξ, h1, h2, h3⟩ := h' s hs b hb
      exact ⟨ξ, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (by linarith) (l2Inner_self_nonneg _))⟩
  have hn : P.norm (s₀ • π) < r := (norm_smul_le_of_mem_Icc P π hs₀).trans_lt hπr
  obtain ⟨C, hC, hC'⟩ := exists_sub_exact_le_of_isNondegenerate (hball _ hn).2.1
  set ε := 1 / (4 * C * (U + 1) + 1)
  have hU : 0 ≤ U := sq_nonneg _
  refine ⟨Icc (0 : ℝ) 1 ∩ Metric.ball s₀ (min ε 1), inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (lt_min (by positivity) one_pos))), 4 * C,
    by positivity, fun s hs b hb => ?_⟩
  obtain ⟨ξ, hξ, hre, hle⟩ := hC' b hb
  refine ⟨ξ, hξ, hre, ?_⟩
  set b' := b - covDeriv e 0 ξ
  have hb' : IsConnection b' := hb.sub (isConnection_exact (e := e) hξ hre)
  set S := starCovCurl e 0 b + P.gradientDeriv (s • π) 0 b
  set D := P.gradientDeriv π 0 b'
  have hsplit : starCovCurl e 0 b + P.gradientDeriv (s₀ • π) 0 b = S + (s₀ - s) • D := by
    simp only [S, D, b', gradientDeriv_sub_exact P π hb hξ hre,
      gradientDeriv_smul_element P _ π h0 hb]
    module
  have hD : l2Inner e D D ≤ U * l2Inner e b' b' := by
    have h := hK π 0 b' h0 hb'
    simpa [l2Inner] using h
  have hSc : ∀ a, Continuous (S a) := fun a =>
    (isConnection_starCovCurl_zero (e := e) hb a).1.continuous.add
      (isConnection_gradientDeriv P _ h0 hb a).1.continuous
  have hDc : IsConnection ((s₀ - s) • D) := (isConnection_gradientDeriv P π h0 hb').smul _
  have h2 := l2Inner_add_self_le (e := e) hSc (z := (s₀ - s) • D) fun a => (hDc a).1.continuous
  have hsc : l2Inner e ((s₀ - s) • D) ((s₀ - s) • D) = (s₀ - s) ^ 2 * l2Inner e D D := by
    simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← Finset.mul_sum, integral_const_mul]
    ring
  rw [hsc] at h2
  rw [hsplit] at hle
  have hd : |s₀ - s| < min ε 1 := by
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using Metric.mem_ball.1 hs.2
  have hsq : (s₀ - s) ^ 2 ≤ ε := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (s₀ - s), hd.trans_le (min_le_left _ _), hd.trans_le (min_le_right _ _)]
  have hε : C * ε * U ≤ 1 / 4 := by
    rw [show C * ε * U = C * U / (4 * C * (U + 1) + 1) by simp only [ε]; field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC.le hU]
  have hb0 : 0 ≤ l2Inner e b' b' := l2Inner_self_nonneg _
  have h3 := hle.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have h4 := mul_le_mul hsq hD (l2Inner_self_nonneg _) (le_trans (sq_nonneg _) hsq)
  nlinarith [mul_le_mul_of_nonneg_left h4 hC.le, mul_le_mul_of_nonneg_right hε hb0]

/-- The linearised sum of the curvature and the gradients of `s π` and of `σ π'` moved to the
frame `e`, at the trivial connection. -/
def switchedHessian (P : PerturbationFamily e) (π : P.Element) {P' : PerturbationFamily e'}
    (π' : P'.Element) (s σ : ℝ) (b : Form M) : Form M :=
  starCovCurl e 0 b + s • P.gradientDeriv π 0 b +
    σ • matForm (cofactorField e' e) (P'.gradientDeriv π' 0 (matForm (e.transition e') b))

/-- **The gap while switching**: the second perturbation still small or the first switched off. -/
theorem exists_sub_exact_le_switched (hπ : IsSmall P π) (hπ' : IsSmall P' π') :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ s σ : ℝ, s ∈ Icc (0 : ℝ) 1 → σ ∈ Icc (0 : ℝ) 1 →
      s = 0 ∨ σ ≤ η → ∀ b : Form M, IsConnection b → ∃ ξ : M → ℍ[ℝ],
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
          l2Inner e (b - covDeriv e 0 ξ) (b - covDeriv e 0 ξ) ≤
            C * l2Inner e (switchedHessian P π π' s σ b) (switchedHessian P π π' s σ b) := by
  set h0 : IsConnection (0 : Form M) := isConnection_trivial
  set T := e.transition e'
  obtain ⟨G, hG, hgap⟩ := exists_sub_exact_le_of_isSmall (P := P) hπ
  obtain ⟨G', hG', hgap'⟩ := exists_sub_exact_le_of_isSmall (P := P') hπ'
  obtain ⟨X, hX0, hX⟩ := exists_l2Inner_matForm_cofactorField_le e e'
  obtain ⟨X', hX'0, hX'⟩ := exists_l2Inner_matForm_cofactorField_le e' e
  obtain ⟨Y, hY0, hY⟩ := exists_l2Inner_matForm_le e' e (C := e'.transition e)
    fun a b => (contMDiff_transition e' e a b).continuous
  obtain ⟨Y', hY'0, hY'⟩ := exists_l2Inner_matForm_le e e' (C := T)
    fun a b => (contMDiff_transition e e' a b).continuous
  obtain ⟨K, -, hK⟩ := exists_l2_gradientDeriv_le P'
  set U := X' * ((K * P'.norm π') ^ 2 * Y')
  have hU : 0 ≤ U := by positivity
  refine ⟨4 * G + Y * G' * X, 1 / (4 * G * (U + 1)), by positivity, by positivity,
    fun s σ hs hσ hsσ b hb => ?_⟩
  set Z := switchedHessian P π π' s σ b
  set E := l2Inner e Z Z
  have hE : 0 ≤ E := l2Inner_self_nonneg _
  have hTb : IsConnection (matForm T b) := isConnection_matForm e e' hb
  have hg' : IsConnection (P'.gradientDeriv π' 0 (matForm T b)) :=
    isConnection_gradientDeriv P' π' h0 hTb
  have hZ : IsConnection Z := ((isConnection_starCovCurl_zero (e := e) hb).add
    ((isConnection_gradientDeriv P π h0 hb).smul s)).add
      ((isConnection_matForm_cofactor e' e hg').smul σ)
  have hT0 : matForm T (0 : Form M) = 0 := matForm_zero_right _
  rcases hsσ with rfl | hσ'
  · -- the first perturbation is switched off
    obtain ⟨ξ, hξ, hre, hle⟩ := hgap' σ hσ _ hTb
    refine ⟨ξ, hξ, hre, ?_⟩
    have hd : covDeriv e' 0 ξ = matForm T (covDeriv e 0 ξ) := by
      rw [← covDeriv_matForm e e' 0 ξ, hT0]
    have himage : starCovCurl e' 0 (matForm T b) + P'.gradientDeriv (σ • π') 0 (matForm T b) =
        matForm (cofactorField e e') Z := by
      have h := starCovCurl_matForm_transition e e' 0 (b := b) fun l => (hb l).1
      rw [hT0] at h
      simp only [Z, switchedHessian, zero_smul, add_zero, matForm_add, matForm_smul, T,
        matForm_cofactorField_symm, h, gradientDeriv_smul_element P' σ π' h0 hTb]
    rw [hd, ← matForm_sub, himage] at hle
    have hb' : IsConnection (b - covDeriv e 0 ξ) := hb.sub (isConnection_exact (e := e) hξ hre)
    have h1 := hY _ fun a => (isConnection_matForm e e' hb' a).1.continuous
    rw [matForm_transition_symm e e'] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_left
      (hX Z fun a => (hZ a).1.continuous) hG'.le)) hY0)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hE
  · -- the cut-off is small
    obtain ⟨ξ, hξ, hre, hle⟩ := hgap s hs b hb
    refine ⟨ξ, hξ, hre, ?_⟩
    set b' := b - covDeriv e 0 ξ
    have hb' : IsConnection b' := hb.sub (isConnection_exact (e := e) hξ hre)
    have hTb' : IsConnection (matForm T b') := isConnection_matForm e e' hb'
    have hsame : P'.gradientDeriv π' 0 (matForm T b) = P'.gradientDeriv π' 0 (matForm T b') := by
      simp only [b', matForm_sub, ← covDeriv_matForm e e' 0 ξ, hT0, T]
      exact (gradientDeriv_sub_exact P' π' hTb hξ hre).symm
    set g := P'.gradientDeriv π' 0 (matForm T b')
    have hg : IsConnection g := isConnection_gradientDeriv P' π' h0 hTb'
    set Gσ := σ • matForm (cofactorField e' e) g
    have hGσ : IsConnection Gσ := (isConnection_matForm_cofactor e' e hg).smul σ
    have himage : starCovCurl e 0 b + P.gradientDeriv (s • π) 0 b = Z + -Gσ := by
      simp only [Z, switchedHessian, Gσ, g, ← hsame, T, gradientDeriv_smul_element P s π h0 hb]
      abel
    have hsc : l2Inner e (-Gσ) (-Gσ) =
        σ ^ 2 * l2Inner e (matForm (cofactorField e' e) g) (matForm (cofactorField e' e) g) := by
      simp only [Gσ, l2Inner, Pi.neg_apply, inner_neg_neg, Pi.smul_apply, real_inner_smul_left,
        real_inner_smul_right, ← Finset.mul_sum, integral_const_mul]
      ring
    have h2 := l2Inner_add_self_le (e := e) (fun a => (hZ a).1.continuous) (z := -Gσ)
      fun a => (hGσ a).1.continuous.neg
    have hb₂ : l2Inner e (-Gσ) (-Gσ) ≤ σ ^ 2 * (U * l2Inner e b' b') := by
      rw [hsc]
      refine mul_le_mul_of_nonneg_left ((hX' g fun a => (hg a).1.continuous).trans ?_) (sq_nonneg _)
      have h := hK π' 0 _ h0 hTb'
      have h' : l2Inner e' g g ≤
          (K * P'.norm π') ^ 2 * l2Inner e' (matForm T b') (matForm T b') := by
        simpa [l2Inner, g] using h
      exact (mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_left
        (hY' b' fun a => (hb' a).1.continuous) (sq_nonneg _))) hX'0).trans_eq
          (by simp only [U]; ring)
    have hsmall : G * (σ ^ 2 * U) ≤ 1 / 4 := by
      have h := mul_le_mul_of_nonneg_left hσ' (show 0 ≤ G * (U + 1) by positivity)
      rw [show G * (U + 1) * (1 / (4 * G * (U + 1))) = 1 / 4 by field_simp] at h
      nlinarith [mul_nonneg (mul_nonneg hG.le hU) (mul_nonneg hσ.1 (sub_nonneg.2 hσ.2)),
        mul_nonneg hG.le hσ.1]
    rw [himage] at hle
    have h3 := hle.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hb₂ zero_le_two))) hG.le)
    have hb0 : 0 ≤ l2Inner e b' b' := l2Inner_self_nonneg _
    have hYGX : 0 ≤ Y * G' * X * E := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsmall hb0]

end FarTopology.InstantonClosed

end
