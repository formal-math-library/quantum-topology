/-
Conjugations of pair fields by gauge transformations that converge in square mean.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.BracketTerm
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GradientDerivContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SystemConjugation
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# Conjugations by approximated gauge transformations

Conjugation of pair fields by a unit quaternion commutes with the symbol of the extended Hessian
and by a gauge transformation carries the Hessian at `A` to the Hessian at `g · A`.  When gauge
transformations converge in square mean with their derivatives to continuous limits, the
transforms of a connection converge in square mean, so the Hessians along a fixed field do.

## Main results

* `FarTopology.InstantonClosed.conjEndField`: the conjugation.
* `FarTopology.InstantonClosed.mulEndField_hessianEnd`: covariance.
* `FarTopology.InstantonClosed.IsGaugeLimit`: converging gauge transformations.
* `FarTopology.InstantonClosed.exists_hessian_l2_le`: Hessians along a fixed field.
* `FarTopology.InstantonClosed.IsGaugeLimit.eventually_integral_sub_limitTransform_le`: transforms.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

/-- The componentwise product `q* p q'`, made imaginary. -/
def conjPairValue : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] imaginaryValues →L[ℝ] imaginaryValues :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun q q' => LinearMap.toContinuousLinearMap
      ((imaginaryValues.orthogonalProjectionOnto : PairValue →L[ℝ] imaginaryValues).toLinearMap ∘ₗ
        { toFun := fun p : imaginaryValues => WithLp.toLp 2 fun k => star q * p.1 k * q'
          map_add' := fun p p' => PiLp.ext fun k => by simp [mul_add, add_mul]
          map_smul' := fun c p => PiLp.ext fun k => by simp }))
      (fun q₁ q₂ q' => ContinuousLinearMap.ext fun p => by
        show imaginaryValues.orthogonalProjectionOnto _ = imaginaryValues.orthogonalProjectionOnto _ +
          imaginaryValues.orthogonalProjectionOnto _
        rw [← map_add]
        refine congrArg _ (PiLp.ext fun k => ?_)
        simp [add_mul])
      (fun c q q' => ContinuousLinearMap.ext fun p => by
        show imaginaryValues.orthogonalProjectionOnto _ =
          c • imaginaryValues.orthogonalProjectionOnto _
        rw [← map_smul]
        refine congrArg _ (PiLp.ext fun k => ?_)
        simp)
      (fun q q₁ q₂ => ContinuousLinearMap.ext fun p => by
        show imaginaryValues.orthogonalProjectionOnto _ = imaginaryValues.orthogonalProjectionOnto _ +
          imaginaryValues.orthogonalProjectionOnto _
        rw [← map_add]
        refine congrArg _ (PiLp.ext fun k => ?_)
        simp [mul_add])
      (fun c q q' => ContinuousLinearMap.ext fun p => by
        show imaginaryValues.orthogonalProjectionOnto _ =
          c • imaginaryValues.orthogonalProjectionOnto _
        rw [← map_smul]
        refine congrArg _ (PiLp.ext fun k => ?_)
        simp)

/-- Conjugation by one quaternion acts componentwise. -/
theorem conjPairValue_apply (q : ℍ[ℝ]) (p : imaginaryValues) (k : Fin 4) :
    (conjPairValue q q p).1 k = star q * p.1 k * q := by
  have hmem : WithLp.toLp 2 (fun k => star q * p.1 k * q) ∈ imaginaryValues := fun k => by
    have := p.2 k
    simp [this]
    ring
  show ((imaginaryValues.orthogonalProjectionOnto (WithLp.toLp 2 fun k => star q * p.1 k * q) :
    imaginaryValues) : PairValue) k = _
  rw [imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩]

/-- Conjugation commutes with the symbol. -/
theorem imaginarySymbol_conjPairValue (i : Fin 3) (q : ℍ[ℝ]) (p : imaginaryValues) :
    imaginarySymbol i (conjPairValue q q p) = conjPairValue q q (imaginarySymbol i p) := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  rw [conjPairValue_apply]
  fin_cases i <;> fin_cases k <;>
    simp [imaginarySymbol, hessianSymbol, conjPairValue_apply]

/-- Conjugation by a unit quaternion is an isometry. -/
theorem norm_conjPairValue {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (p : imaginaryValues) :
    ‖conjPairValue q q p‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Submodule.coe_norm, Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun k _ => by simp [conjPairValue_apply, hq]

/-- Conjugation by a unit quaternion has norm at most one. -/
theorem norm_conjPairValue_le {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ‖conjPairValue q q‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [norm_conjPairValue hq, one_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The field of endomorphisms of the conjugation by a function. -/
def conjEndField (g : M → ℍ[ℝ]) (x : M) : imaginaryValues →L[ℝ] imaginaryValues :=
  conjPairValue (g x) (g x)

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- It is smooth for a smooth function. -/
theorem contMDiff_conjEndField {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ (conjEndField g) :=
  Manifold.contMDiff_bilin conjPairValue hg hg

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a conjugated field. -/
theorem toPair_mulEndField {g : M → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (u : PairFields e) :
    toPair (mulEndField e.isFrame (conjEndField g) (contMDiff_conjEndField hg) u) =
      (fun x => star (g x) * (toPair u).1 x * g x,
        fun a x => star (g x) * (toPair u).2 a x * g x) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact conjPairValue_apply (g x) (u x) 0
  · exact conjPairValue_apply (g x) (u x) a.succ

variable [CompactSpace M] [T2Space M] (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- **Covariance**: conjugation carries the Hessian at `A` to that at `g · A`. -/
theorem mulEndField_hessianEnd {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) (u : PairFields e) :
    mulEndField e.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) (hessianEnd P π hA u) =
      hessianEnd P π (isConnection_gaugeTransform e hg hA)
        (mulEndField e.isFrame (conjEndField g) (contMDiff_conjEndField hg.1) u) := by
  refine toPair_injective ?_
  rw [toPair_mulEndField hg.1, toPair_hessianEnd, toPair_hessianEnd, toPair_mulEndField hg.1,
    hessian_gaugeTransform P π hg hA (isSmoothPair_toPair u)]

variable (e) in
/-- Gauge transformations converging in square mean with their derivatives to continuous
limits. -/
structure IsGaugeLimit (g : ℕ → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]) (η : Fin 3 → M → ℍ[ℝ]) : Prop where
  /-- They are gauge transformations. -/
  mem_gaugeGroup : ∀ k, g k ∈ gaugeGroup M
  /-- The limit is continuous. -/
  continuous : Continuous φ
  /-- It has unit values. -/
  norm_eq_one : ∀ x, ‖φ x‖ = 1
  /-- The limit of the derivatives is continuous. -/
  continuous_deriv : ∀ a, Continuous (η a)
  /-- The functions converge in square mean. -/
  tendsto : Tendsto (fun k => meanNorm e.toFun (g k - φ)) atTop (𝓝 0)
  /-- So do their derivatives. -/
  tendsto_deriv : ∀ a,
    Tendsto (fun k => meanNorm e.toFun (Manifold.frameDeriv e.toFun a (g k) - η a)) atTop (𝓝 0)

/-- The limit of the transforms of a form. -/
def limitTransform (φ : M → ℍ[ℝ]) (η : Fin 3 → M → ℍ[ℝ]) (A : Form M) : Form M :=
  fun a x => star (φ x) * A a x * φ x + star (φ x) * η a x

omit [T2Space M] in
/-- The square of the norm of a form is integrable. -/
theorem integrable_form_sq {b : Form M} (hb : ∀ a, Continuous (b a)) :
    Integrable (fun x => ∑ a, ‖b a x‖ ^ 2) (Manifold.frameVolume e.toFun) :=
  integrable_of_continuous e.isFrame (continuous_finsetSum _ fun a _ => (hb a).norm.pow 2)

omit [T2Space M] in
/-- **Hessians along a fixed field** depend uniformly continuously in square mean on the
connection in square mean, with no bound on the connections. -/
theorem exists_hessian_l2_le (z : PairFields e) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A'),
      ∫ x, ∑ a, ‖(A' - A) a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ δ →
        ‖hessianEnd P π hA' z - hessianEnd P π hA z‖ ≤ ε := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn z.contMDiff.continuous.continuousOn
  obtain ⟨K, hK, hKb⟩ := exists_l2_gradientDeriv_sub_le P
  set ν := Manifold.frameVolume e.toFun
  set b := (toPair z).2
  set R' := |R| + 1
  have hb : IsConnection b := (isSmoothPair_toPair z).2.2
  have hbR : ∀ a x, ‖b a x‖ ≤ R' := fun a x => by
    have h1 : ‖b a x‖ ≤ ‖z x‖ := PiLp.norm_apply_le (z x).1 a.succ
    simp only [R']
    linarith [hR x (mem_univ x), le_abs_self R]
  set n := K * P.norm π
  set c₁ := 3 * (2 * ‖Cylinder.hessianBracket‖ * R') ^ 2
  -- the step for the gradient and the bound on the distance
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set τ := ε / (2 * (n * R' ^ 2 + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨ε ^ 2 / (4 * (c₁ + n ^ 2 * τ⁻¹ ^ 2 + 1)), by positivity, fun {A A'} hA hA' hd => ?_⟩
  set D := ∫ x, ∑ a, ‖(A' - A) a x‖ ^ 2 ∂ν
  have hD : 0 ≤ D := integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hdiff : IsConnection (A' - A) := by
    simpa [sub_eq_add_neg] using hA'.add (hA.smul (-1))
  have hext : ‖extendedHessianEnd (e := e) hA' z - extendedHessianEnd hA z‖ ^ 2 ≤ c₁ * D := by
    have heq : extendedHessianEnd (e := e) hA' z - extendedHessianEnd hA z =
        Cylinder.bracketMap (formField e _ hdiff) z := by
      have h := Cylinder.extendedHessianEnd_add (e := e) hA hdiff z
      simp only [add_sub_cancel] at h
      rw [h, add_sub_cancel_left]
    rw [heq, ← real_inner_self_eq_norm_sq, FrameFields.inner_def, ← integral_const_mul]
    refine integral_mono (FrameFields.integrable_inner _ _)
      ((integrable_form_sq fun a => (hdiff a).1.continuous).const_mul _) fun x => ?_
    simp only [real_inner_self_eq_norm_sq, Cylinder.bracketMap_apply]
    have hf : ‖formField e _ hdiff x‖ ^ 2 = ∑ a, ‖(A' - A) a x‖ ^ 2 := by
      rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three,
        ← pairVec_toPair, show toPair (formField e _ hdiff) = (0, A' - A) from toPair_ofPair _ _]
      simp [pairVec]
    calc ‖Cylinder.hessianBracket (formField e _ hdiff x) (z x)‖ ^ 2 ≤
        (‖Cylinder.hessianBracket‖ * ‖formField e _ hdiff x‖ * ‖z x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Cylinder.hessianBracket.le_opNorm₂ _ _) 2
      _ ≤ (‖Cylinder.hessianBracket‖ * ‖formField e _ hdiff x‖ * R') ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
          simp only [R']
          linarith [hR x (mem_univ x), le_abs_self R]
      _ ≤ c₁ * ∑ a, ‖(A' - A) a x‖ ^ 2 := by
          rw [← hf]
          simp only [c₁]
          nlinarith [sq_nonneg (‖Cylinder.hessianBracket‖ * ‖formField e _ hdiff x‖ * R')]
  have hgrad : ‖gradientDerivEnd P π hA' z - gradientDerivEnd P π hA z‖ ^ 2 ≤
      n ^ 2 * (τ⁻¹ ^ 2 * D + (τ * R' ^ 2) ^ 2) := by
    refine le_trans (le_of_eq ?_) (hKb π A' A b R' τ hA' hA hb (by positivity) hbR hτ0)
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_pairInner, map_sub, gradientDerivEnd_eq,
      gradientDerivEnd_eq]
    erw [toPair_ofPair, toPair_ofPair]
    simp [pairInner, b, ν]
  have h2 := norm_add_le (extendedHessianEnd (e := e) hA' z - extendedHessianEnd hA z)
    (gradientDerivEnd P π hA' z - gradientDerivEnd P π hA z)
  rw [hessianEnd, hessianEnd, LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm]
  refine h2.trans ?_
  have hcD : (c₁ + n ^ 2 * τ⁻¹ ^ 2) * D ≤ ε ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
    nlinarith [sq_nonneg ε]
  have hτb : n * (τ * R' ^ 2) ≤ ε / 2 := by
    have hn' : 0 ≤ n * R' ^ 2 := by positivity
    rw [hτ, show n * (ε / (2 * (n * R' ^ 2 + 1)) * R' ^ 2) =
      ε * (n * R' ^ 2) / (2 * (n * R' ^ 2 + 1)) by ring, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hn']
  refine le_of_pow_le_pow_left₀ two_ne_zero hε.le ?_
  have hτsq : n ^ 2 * (τ * R' ^ 2) ^ 2 ≤ ε ^ 2 / 4 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hτb 2).trans_eq (by ring)
  nlinarith [sq_nonneg (‖extendedHessianEnd (e := e) hA' z - extendedHessianEnd hA z‖ -
    ‖gradientDerivEnd P π hA' z - gradientDerivEnd P π hA z‖), mul_nonneg (sq_nonneg (n * τ⁻¹)) hD]

omit [T2Space M] in
/-- The symmetrized values of a bilinear map depend Lipschitz continuously in mean norm on the
two factors where these are bounded. -/
theorem meanNorm_bilin_symm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : E →L[ℝ] E →L[ℝ] F) {u u' d d' : M → E}
    (hu : Continuous u) (hu' : Continuous u') (hd : Continuous d) (hd' : Continuous d')
    (hu1 : ∀ x, ‖u x‖ ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hd'R : ∀ x, ‖d' x‖ ≤ R) :
    meanNorm e.toFun (fun x => (Q (d x) (u x) + Q (u x) (d x)) -
        (Q (d' x) (u' x) + Q (u' x) (d' x))) ≤
      2 * ‖Q‖ * meanNorm e.toFun (d - d') + 2 * ‖Q‖ * R * meanNorm e.toFun (u - u') := by
  have hcont : ∀ {f h : M → E}, Continuous f → Continuous h →
      Continuous fun x => Q (f x) (h x) + Q (h x) (f x) := fun hf hh =>
    ((Q.continuous.comp hf).clm_apply hh).add ((Q.continuous.comp hh).clm_apply hf)
  have heq : (fun x => (Q (d x) (u x) + Q (u x) (d x)) - (Q (d' x) (u' x) + Q (u' x) (d' x))) =
      (fun x => Q ((d - d') x) (u x) + Q (u x) ((d - d') x)) +
        fun x => Q (d' x) ((u - u') x) + Q ((u - u') x) (d' x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, _root_.sub_apply]
    abel
  rw [heq]
  refine (meanNorm_add_le e.isFrame (hcont (hd.sub hd') hu) (hcont hd' (hu.sub hu'))).trans
    (add_le_add ?_ ?_)
  · refine meanNorm_le_mul e.isFrame (hd.sub hd') (by positivity) fun x => ?_
    refine (norm_add_le _ _).trans ((add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (hu1 x)
      (mul_nonneg (norm_nonneg Q) (norm_nonneg ((d - d') x)))]
  · refine meanNorm_le_mul e.isFrame (hu.sub hu') (by positivity) fun x => ?_
    refine (norm_add_le _ _).trans ((add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left (hd'R x)
      (mul_nonneg (norm_nonneg Q) (norm_nonneg ((u - u') x)))]

namespace IsGaugeLimit

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]} (hg : IsGaugeLimit e g φ η)

include hg

omit [T2Space M] in
/-- **The transforms converge in square mean**, uniformly for bounded forms. -/
theorem eventually_integral_sub_limitTransform_le (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ A : Form M, IsConnection A → (∀ a x, ‖A a x‖ ≤ R) →
      ∫ x, ∑ a, ‖(gaugeTransform e (g k) A - limitTransform φ η A) a x‖ ^ 2
        ∂Manifold.frameVolume e.toFun ≤ ε := by
  choose W hW using fun a : Fin 3 =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hg.continuous_deriv a).continuousOn
  set N := fun a => 2 * |R| + |W a|
  set Φ : ℕ → ℝ := fun k => ∑ a, (2 * N a ^ 2 * meanNorm e.toFun (g k - φ) ^ 2 +
    2 * meanNorm e.toFun (Manifold.frameDeriv e.toFun a (g k) - η a) ^ 2)
  have hΦ : Tendsto Φ atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ =>
      ((hg.tendsto.pow 2).const_mul (2 * N a ^ 2)).add (((hg.tendsto_deriv a).pow 2).const_mul 2)
    simpa using h
  filter_upwards [hΦ.eventually_le_const hε] with k hk A hA hAR
  have hgk := hg.mem_gaugeGroup k
  have hc1 : Continuous (g k - φ) := hgk.1.continuous.sub hg.continuous
  have hc2 : ∀ a, Continuous (Manifold.frameDeriv e.toFun a (g k) - η a) := fun a =>
    (contMDiff_frameDeriv' e.isFrame a hgk.1).continuous.sub (hg.continuous_deriv a)
  refine le_trans ?_ hk
  simp only [Φ, meanNorm_sq e.isFrame hc1, fun a => meanNorm_sq e.isFrame (hc2 a),
    ← integral_const_mul]
  have hlt : ∀ a, Continuous (limitTransform φ η A a) := fun a =>
    ((hg.continuous.star.mul (hA a).1.continuous).mul hg.continuous).add
      (hg.continuous.star.mul (hg.continuous_deriv a))
  have hi : ∀ a, Integrable (fun x => 2 * N a ^ 2 * ‖(g k - φ) x‖ ^ 2 +
      2 * ‖(Manifold.frameDeriv e.toFun a (g k) - η a) x‖ ^ 2) (Manifold.frameVolume e.toFun) :=
    fun a => integrable_of_continuous e.isFrame
      (((hc1.norm.pow 2).const_mul _).add ((((hc2 a).norm.pow 2)).const_mul _))
  calc ∫ x, ∑ a, ‖(gaugeTransform e (g k) A - limitTransform φ η A) a x‖ ^ 2
        ∂Manifold.frameVolume e.toFun
      ≤ ∫ x, ∑ a, (2 * N a ^ 2 * ‖(g k - φ) x‖ ^ 2 +
          2 * ‖(Manifold.frameDeriv e.toFun a (g k) - η a) x‖ ^ 2)
            ∂Manifold.frameVolume e.toFun := by
        refine integral_mono (integrable_form_sq fun a =>
          ((isConnection_gaugeTransform e hgk hA a).1.continuous.sub (hlt a)))
          (integrable_finsetSum _ fun a _ => hi a) fun x => Finset.sum_le_sum fun a _ => ?_
        set q := g k x
        set p := φ x
        set d := Manifold.frameDeriv e.toFun a (g k) x
        have hq : ‖q‖ = 1 := hgk.2 x
        have hp : ‖p‖ = 1 := hg.norm_eq_one x
        have heq : (gaugeTransform e (g k) A - limitTransform φ η A) a x =
            (star (q - p) * A a x * q + star p * A a x * (q - p)) +
              (star q * (d - η a x) + star (q - p) * η a x) := by
          simp only [Pi.sub_apply, gaugeTransform, limitTransform,
            inv_eq_star_of_mem_gaugeGroup hgk, OrientedFrame.deriv, star_sub, q, p, d]
          noncomm_ring
        rw [heq]
        have hbound : ‖(star (q - p) * A a x * q + star p * A a x * (q - p)) +
            (star q * (d - η a x) + star (q - p) * η a x)‖ ≤ N a * ‖q - p‖ + ‖d - η a x‖ := by
          refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
          simp only [norm_mul, norm_star, hq, hp, one_mul, mul_one]
          have h1 := (hAR a x).trans (le_abs_self R)
          have h2 := (hW a x (mem_univ x)).trans (le_abs_self (W a))
          nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (q - p)),
            mul_le_mul_of_nonneg_left h2 (norm_nonneg (q - p))]
        refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
        show _ ≤ 2 * N a ^ 2 * ‖q - p‖ ^ 2 + 2 * ‖d - η a x‖ ^ 2
        nlinarith [sq_nonneg (N a * ‖q - p‖ - ‖d - η a x‖)]
    _ = _ := by
        rw [integral_finsetSum _ fun a _ => hi a]
        refine Finset.sum_congr rfl fun a _ => integral_add ?_ ?_
        · exact integrable_of_continuous e.isFrame ((hc1.norm.pow 2).const_mul _)
        · exact integrable_of_continuous e.isFrame ((((hc2 a).norm.pow 2)).const_mul _)

omit [T2Space M] in
/-- The conjugations are Cauchy in square mean. -/
theorem exists_meanNorm_conjEndField_sub_lt {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ k ≥ N, ∀ l ≥ N,
    meanNorm e.toFun (conjEndField (g k) - conjEndField (g l)) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.tendsto.eventually_lt_const
    (show (0:ℝ) < ε / (4 * (‖conjPairValue‖ + 1)) by positivity))
  refine ⟨N, fun k hk l hl => ?_⟩
  have hck := (hg.mem_gaugeGroup k).1.continuous
  have hcl := (hg.mem_gaugeGroup l).1.continuous
  have hle : ∀ x, ‖(conjEndField (g k) - conjEndField (g l)) x‖ ≤
      2 * ‖conjPairValue‖ * ‖(g k - g l) x‖ := fun x => by
    simp only [Pi.sub_apply, conjEndField]
    rw [show conjPairValue (g k x) (g k x) - conjPairValue (g l x) (g l x) =
      conjPairValue (g k x - g l x) (g k x) + conjPairValue (g l x) (g k x - g l x) by
        rw [map_sub, map_sub, _root_.sub_apply]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (conjPairValue.le_opNorm₂ _ _)
      (conjPairValue.le_opNorm₂ _ _)).trans_eq ?_)
    rw [(hg.mem_gaugeGroup k).2 x, (hg.mem_gaugeGroup l).2 x]
    ring
  have hsub : meanNorm e.toFun (g k - g l) ≤
      meanNorm e.toFun (g k - φ) + meanNorm e.toFun (g l - φ) := by
    rw [show g k - g l = (g k - φ) + -(g l - φ) by abel]
    refine (meanNorm_add_le e.isFrame (hck.sub hg.continuous) (hcl.sub hg.continuous).neg).trans
      (add_le_add le_rfl ?_)
    exact (meanNorm_le_mul e.isFrame (hcl.sub hg.continuous) zero_le_one fun x => by
      simp [norm_sub_rev]).trans_eq (one_mul _)
  refine (meanNorm_le_mul e.isFrame (hck.sub hcl) (by positivity) hle).trans_lt ?_
  have h1 := hN k hk
  have h2 := hN l hl
  rw [lt_div_iff₀ (by positivity)] at h1 h2
  nlinarith [norm_nonneg conjPairValue,
    mul_le_mul_of_nonneg_left hsub (norm_nonneg conjPairValue),
    show 0 ≤ meanNorm e.toFun (g k - φ) from ENNReal.toReal_nonneg,
    show 0 ≤ meanNorm e.toFun (g l - φ) from ENNReal.toReal_nonneg]

omit [T2Space M] in
/-- The derivatives of the conjugations converge in square mean to bounded continuous fields. -/
theorem exists_frameDeriv_conjEndField_limit :
    ∃ (θ : Fin 3 → M → imaginaryValues →L[ℝ] imaginaryValues) (Λ : ℝ), 0 ≤ Λ ∧
      (∀ a, Continuous (θ a)) ∧ (∀ a x, ‖θ a x‖ ≤ Λ) ∧
      ∀ a, Tendsto (fun k => meanNorm e.toFun
        (Manifold.frameDeriv e.toFun a (conjEndField (g k)) - θ a)) atTop (𝓝 0) := by
  choose W hW using fun a : Fin 3 =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hg.continuous_deriv a).continuousOn
  refine ⟨fun a x => conjPairValue (η a x) (φ x) + conjPairValue (φ x) (η a x),
    2 * ‖conjPairValue‖ * ∑ a, |W a|, by positivity, fun a => ?_, fun a x => ?_, fun a => ?_⟩
  · exact ((conjPairValue.continuous.comp (hg.continuous_deriv a)).clm_apply hg.continuous).add
      ((conjPairValue.continuous.comp hg.continuous).clm_apply (hg.continuous_deriv a))
  · refine (norm_add_le _ _).trans ((add_le_add (conjPairValue.le_opNorm₂ _ _)
      (conjPairValue.le_opNorm₂ _ _)).trans ?_)
    rw [hg.norm_eq_one x]
    have h := mul_le_mul_of_nonneg_left ((hW a x (mem_univ x)).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun a => |W a|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))) (norm_nonneg conjPairValue)
    nlinarith [norm_nonneg conjPairValue, h]
  · refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (g := fun k =>
      2 * ‖conjPairValue‖ * meanNorm e.toFun (Manifold.frameDeriv e.toFun a (g k) - η a) +
        2 * ‖conjPairValue‖ * |W a| * meanNorm e.toFun (g k - φ)) (fun k => ?_)
      (by
        simpa using ((hg.tendsto_deriv a).const_mul (2 * ‖conjPairValue‖)).add
          (hg.tendsto.const_mul (2 * ‖conjPairValue‖ * |W a|)))
    have hgk := hg.mem_gaugeGroup k
    have heq : Manifold.frameDeriv e.toFun a (conjEndField (g k)) -
        (fun x => conjPairValue (η a x) (φ x) + conjPairValue (φ x) (η a x)) =
        fun x => (conjPairValue (Manifold.frameDeriv e.toFun a (g k) x) (g k x) +
            conjPairValue (g k x) (Manifold.frameDeriv e.toFun a (g k) x)) -
          (conjPairValue (η a x) (φ x) + conjPairValue (φ x) (η a x)) := by
      funext x
      rw [Pi.sub_apply, show Manifold.frameDeriv e.toFun a (conjEndField (g k)) x =
        conjPairValue (Manifold.frameDeriv e.toFun a (g k) x) (g k x) +
          conjPairValue (g k x) (Manifold.frameDeriv e.toFun a (g k) x) from
            congrFun (frameDeriv_bilin' (e := e.toFun) conjPairValue hgk.1 hgk.1 a) x]
    rw [heq]
    exact meanNorm_bilin_symm_sub_le conjPairValue hgk.1.continuous hg.continuous
      (contMDiff_frameDeriv' e.isFrame a hgk.1).continuous (hg.continuous_deriv a)
      (fun x => (hgk.2 x).le) (abs_nonneg (W a))
      fun x => (hW a x (mem_univ x)).trans (le_abs_self _)

end IsGaugeLimit

end FarTopology.InstantonClosed
