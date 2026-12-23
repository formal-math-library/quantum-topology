/-
Non-degenerate critical points are isolated up to gauge, and a generic perturbation has finitely
many irreducible classes.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.InstantonFloer.Closed.Proofs.Generic.Nondegenerate
import Canon.InstantonFloer.Closed.Proofs.Spectral.SobolevJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.GradientTaylor
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.IntertwineEstimate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.IntertwineGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.Preglue

/-!
# Non-degenerate critical points are isolated

Let critical points converge in every order to a non-degenerate one, `B`.  The lowest eigenfunction
between `B` and each of them gives a gauge after which the difference `c` from `B`, times a
function `f` close to a constant, is coclosed for `B`.  The equation of critical points makes the
Hessian at `B` of `f c` small against `c` in square mean, while it is bounded below off the
kernel, which has no part in the forms; so `c` vanishes.  With compactness of the critical set a
generic perturbation therefore has finitely many irreducible classes.

* `FarTopology.InstantonClosed.eventually_exists_gaugeTransform_eq`: isolation.
* `FarTopology.InstantonClosed.finite_irreducibleCriticalClass`: finitely many classes.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Module MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {B : Form M}

omit [T2Space M] in
/-- The Hessian at a critical point of a multiple of the difference from a second one has no term
of first order in the difference. -/
theorem hessian_smul_sub_snd (hB : B ∈ criticalSet P π) {c : Form M} (hc : IsConnection c)
    (hBc : B + c ∈ criticalSet P π) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (f₀ : ℝ)
    (a : Fin 3) (x : M) :
    (hessian P π B (0, fun b y => f y • c b y)).2 a x =
      -(f x • (⁅c (a + 1) x, c (a + 2) x⁆ +
          (P.gradient π (B + c) - P.gradient π B - P.gradientDeriv π B c) a x)) -
        (f x - f₀) • P.gradientDeriv π B c a x +
        P.gradientDeriv π B (fun b y => (f y - f₀) • c b y) a x +
        (Manifold.frameDeriv e.toFun (a + 1) f x • c (a + 2) x -
          Manifold.frameDeriv e.toFun (a + 2) f x • c (a + 1) x) := by
  have hφc : IsConnection (fun b y => (f y - f₀) • c b y : Form M) := fun b =>
    ⟨(hf.sub contMDiff_const).smul (hc b).1, fun y => by simp [(hc b).2 y]⟩
  have hsplit : (fun b y => f y • c b y : Form M) = f₀ • c + fun b y => (f y - f₀) • c b y := by
    funext b y
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  have h1 := congrFun (congrFun hB.2 a) x
  have h2 := congrFun (congrFun hBc.2 a) x
  simp only [vectorField, Pi.add_apply, Pi.zero_apply] at h1 h2
  have hs := starCurvature_add_sub (e := e) hB.1 hc a x
  have hd : ∀ b b', e.deriv b (fun y => f y • c b' y) x =
      f x • e.deriv b (c b') x + Manifold.frameDeriv e.toFun b f x • c b' x := fun b b' =>
    Manifold.frameDeriv_fun_smul e.toFun b (hf.mdifferentiableAt (by simp))
      ((hc b').1.mdifferentiableAt (by simp))
  have h0 : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
    simp [OrientedFrame.deriv, Pi.zero_def, Manifold.frameDeriv_fun_const]
  have hz : starCurvature e (B + c) a x - starCurvature e B a x =
      P.gradient π B a x - P.gradient π (B + c) a x := by
    linear_combination (norm := abel) h2 - h1
  rw [hz] at hs
  simp only [hessian, extendedHessian, Prod.snd_add, Pi.add_apply, covDeriv, starCovCurl, hd, h0,
    Pi.zero_apply, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
  rw [hsplit, gradientDeriv_add P π hB.1 (hc.smul f₀) hφc, gradientDeriv_smul P π hB.1 hc]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, mul_smul_comm, smul_mul_assoc,
    ← Finset.smul_sum, smul_comm _ (f x), Ring.lie_def] at hs ⊢
  linear_combination (norm := module) -(f x) • hs

omit [T2Space M] in
/-- The square mean of the Hessian of a multiple of the difference of two critical points, from
bounds on the multiplier, the difference and the derivatives of the gradient. -/
theorem l2Inner_hessian_smul_sub_le (hB : B ∈ criticalSet P π) {c : Form M} (hc : IsConnection c)
    (hBc : B + c ∈ criticalSet P π) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {f₀ F ε δ R τ κ : ℝ} (hF : 0 ≤ F) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hfb : ∀ x, |f x| ≤ F ∧ |f x - f₀| ≤ ε) (hdf : ∀ a x, |Manifold.frameDeriv e.toFun a f x| ≤ δ)
    (hcR : ∀ a x, ‖c a x‖ ≤ R)
    (hT : l2Inner e (P.gradient π (B + c) - P.gradient π B - P.gradientDeriv π B c)
      (P.gradient π (B + c) - P.gradient π B - P.gradientDeriv π B c) ≤ τ * l2Inner e c c)
    (hD : ∀ b, IsConnection b →
      l2Inner e (P.gradientDeriv π B b) (P.gradientDeriv π B b) ≤ κ * l2Inner e b b) :
    l2Inner e (hessian P π B (0, fun b y => f y • c b y)).2
        (hessian P π B (0, fun b y => f y • c b y)).2 ≤
      (36 * (2 * F * R + δ) ^ 2 + 4 * F ^ 2 * τ + 8 * ε ^ 2 * κ) * l2Inner e c c := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set ν := Manifold.frameVolume e.toFun
  have hQ : ∀ b : Form M, l2Inner e b b = ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν := fun b => by
    simp only [l2Inner, real_inner_self_eq_norm_sq, ν]
  set q := l2Inner e c c
  have hv : IsConnection (fun a x => f x • c a x : Form M) := fun a =>
    ⟨hf.smul (hc a).1, fun x => by simp [(hc a).2 x]⟩
  set v : Form M := fun a x => f x • c a x
  set φc : Form M := fun a x => (f x - f₀) • c a x
  have hφc : IsConnection φc := fun a =>
    ⟨(hf.sub contMDiff_const).smul (hc a).1, fun x => by simp [φc, (hc a).2 x]⟩
  have hw : IsConnection (hessian P π B (0, v)).2 := by
    have h := (isSmoothPair_toPair (hessianEnd P π hB.1 (formField e v hv))).2.2
    rwa [toPair_hessianEnd, toPair_formField] at h
  set w := (hessian P π B (0, v)).2 with hwdef
  set T := P.gradient π (B + c) - P.gradient π B - P.gradientDeriv π B c
  set Dc := P.gradientDeriv π B c
  set Dφ := P.gradientDeriv π B φc
  set α := 2 * F * R + δ
  have hpt : ∀ a x, ‖w a x‖ ^ 2 ≤ 4 * (α ^ 2 * (3 * ∑ b, ‖c b x‖ ^ 2) + F ^ 2 * ‖T a x‖ ^ 2 +
      ε ^ 2 * ‖Dc a x‖ ^ 2 + ‖Dφ a x‖ ^ 2) := fun a x => by
    have hs : ∀ b, ‖c b x‖ ≤ ∑ b, ‖c b x‖ := fun b =>
      Finset.single_le_sum (fun b _ => norm_nonneg (c b x)) (Finset.mem_univ b)
    have hsum : ‖c (a + 1) x‖ + ‖c (a + 2) x‖ ≤ ∑ b, ‖c b x‖ := by
      rw [← Equiv.sum_comp (Equiv.addLeft a) fun b => ‖c b x‖, Fin.sum_univ_three]
      simp only [Equiv.coe_addLeft, add_zero]
      linarith [norm_nonneg (c a x)]
    have hfF : |f x| ≤ F := (hfb x).1
    have hbr : ‖⁅c (a + 1) x, c (a + 2) x⁆‖ ≤ 2 * R * ‖c (a + 2) x‖ := by
      rw [Ring.lie_def, two_mul, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcR _ x) (norm_nonneg _)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hcR _ x) (norm_nonneg _)
    have key : ‖w a x‖ ≤
        α * (∑ b, ‖c b x‖) + F * ‖T a x‖ + ε * ‖Dc a x‖ + ‖Dφ a x‖ := by
      rw [hwdef, hessian_smul_sub_snd hB hc hBc hf f₀]
      refine (norm_add_le _ _).trans (le_trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_neg _).le le_rfl)) le_rfl))
          (norm_sub_le _ _)) ?_)
      simp only [norm_smul, Real.norm_eq_abs]
      have e1 := mul_le_mul hfF ((norm_add_le _ (T a x)).trans (add_le_add_left hbr _))
        (norm_nonneg _) hF
      have e2 := mul_le_mul_of_nonneg_right (hfb x).2 (norm_nonneg (Dc a x))
      have e3 := mul_le_mul_of_nonneg_right (hdf (a + 1) x) (norm_nonneg (c (a + 2) x))
      have e4 := mul_le_mul_of_nonneg_right (hdf (a + 2) x) (norm_nonneg (c (a + 1) x))
      have e5 := mul_le_mul_of_nonneg_left hsum hδ
      have e6 := mul_le_mul_of_nonneg_left (hs (a + 2)) (show 0 ≤ F * (2 * R) by positivity)
      simp only [α, T, Dc, Dφ, φc, Pi.sub_apply] at e1 e2 e3 e4 e5 e6 ⊢
      linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) key 2).trans ?_
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b => ‖c b x‖)
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h3
    have h3' := mul_le_mul_of_nonneg_left h3 (sq_nonneg α)
    nlinarith [sq_nonneg (α * (∑ b, ‖c b x‖) - F * ‖T a x‖),
      sq_nonneg (α * (∑ b, ‖c b x‖) - ε * ‖Dc a x‖), sq_nonneg (α * (∑ b, ‖c b x‖) - ‖Dφ a x‖),
      sq_nonneg (F * ‖T a x‖ - ε * ‖Dc a x‖), sq_nonneg (F * ‖T a x‖ - ‖Dφ a x‖),
      sq_nonneg (ε * ‖Dc a x‖ - ‖Dφ a x‖)]
  have hDc := hD c hc
  have hDφ := hD φc hφc
  have hφ : l2Inner e φc φc ≤ ε ^ 2 * q := by
    simp only [q, hQ]
    rw [← integral_const_mul]
    refine integral_mono (hint (continuous_finsetSum _ fun a _ =>
      (hφc a).1.continuous.norm.fun_pow 2)) (hint (continuous_const.mul (continuous_finsetSum _
        fun a _ => (hc a).1.continuous.norm.fun_pow 2))) fun x => ?_
    simp only [φc, norm_smul, mul_pow, Finset.mul_sum, Real.norm_eq_abs]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hfb x).2 2) (sq_nonneg _)
  have hcont : ∀ {b : Form M}, IsConnection b → Continuous fun x => ∑ a, ‖b a x‖ ^ 2 := fun hb =>
    continuous_finsetSum _ fun a _ => (hb a).1.continuous.norm.fun_pow 2
  have hTi : IsConnection T := fun a =>
    ⟨(((P.isConnection_gradient π (hB.1.add hc) a).1.sub
      (P.isConnection_gradient π hB.1 a).1).sub (isConnection_gradientDeriv P π hB.1 hc a).1),
      fun x => by
        simp [T, (P.isConnection_gradient π (hB.1.add hc) a).2 x,
          (P.isConnection_gradient π hB.1 a).2 x,
          (isConnection_gradientDeriv P π hB.1 hc a).2 x]⟩
  have i1 := hint (hcont hc)
  have i2 := hint (hcont hTi)
  have i3 := hint (hcont (isConnection_gradientDeriv P π hB.1 hc))
  have i4 := hint (hcont (isConnection_gradientDeriv P π hB.1 hφc))
  rw [hQ]
  refine (integral_mono (g := fun x => 36 * α ^ 2 * (∑ b, ‖c b x‖ ^ 2) +
    4 * F ^ 2 * (∑ b, ‖T b x‖ ^ 2) + 4 * ε ^ 2 * (∑ b, ‖Dc b x‖ ^ 2) +
    4 * (∑ b, ‖Dφ b x‖ ^ 2)) (hint (hcont hw))
    ((((i1.const_mul _).fun_add (i2.const_mul _)).fun_add (i3.const_mul _)).fun_add
      (i4.const_mul _)) fun x => ?_).trans ?_
  · refine (Finset.sum_le_sum fun a _ => hpt a x).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_three]
    ring
  · rw [integral_add (((i1.const_mul _).fun_add (i2.const_mul _)).fun_add (i3.const_mul _))
      (i4.const_mul _), integral_add ((i1.const_mul _).fun_add (i2.const_mul _))
        (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, ← hQ, ← hQ, ← hQ, ← hQ]
    have t1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 4 * F ^ 2 by positivity)
    have t2 := mul_le_mul_of_nonneg_left hDc (show 0 ≤ 4 * ε ^ 2 by positivity)
    have t3 := mul_le_mul_of_nonneg_left (hDφ.trans (mul_le_mul_of_nonneg_left hφ hκ))
      zero_le_four
    linarith

/-- **A non-degenerate critical point is isolated up to gauge.** -/
theorem eventually_exists_gaugeTransform_eq [ConnectedSpace M] (hB : B ∈ criticalSet P π)
    (hnd : IsNondegenerate P π B) {A : ℕ → Form M} (hA : ∀ n, A n ∈ criticalSet P π)
    (hlim : ∀ m a, Tendsto (fun n => jetNorm e.toFun m (A n a - B a)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup M, gaugeTransform e g (A n) = B := by
  have hν := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hopen := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set ν := Manifold.frameVolume e.toFun
  have hV : (0 : ℝ) < ∫ _x : M, (1 : ℝ) ∂ν := by
    rw [integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)
  set f₀ := (∫ _x : M, (1 : ℝ) ∂ν)⁻¹
  have hf₀ : 0 < f₀ := inv_pos.2 hV
  obtain ⟨m, hm, hgap⟩ :=
    (solvableOperator_hessianEnd P π hB.1).toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  obtain ⟨K, hK, hD⟩ := exists_l2_gradientDeriv_le P
  obtain ⟨K', hK', hT⟩ := exists_sqMean_gradient_taylor_le P
  set n₀ := P.norm π
  set F := 2 * f₀
  set Λ : ℝ → ℝ := fun ε => 36 * (2 * F * (ε / Real.sqrt (f₀ / 2)) + 2 * (ε * Real.sqrt F)) ^ 2 +
    4 * F ^ 2 * (K' * n₀ * (ε / Real.sqrt (f₀ / 2))) ^ 2 + 8 * ε ^ 2 * (K * n₀) ^ 2
  obtain ⟨ε, hε, hεf, hεΛ⟩ : ∃ ε > 0, ε ≤ f₀ / 2 ∧ Λ ε < m ^ 2 * (f₀ / 2) ^ 2 := by
    have hΛc : Continuous Λ := by fun_prop
    have h0 : Tendsto Λ (𝓝[>] 0) (𝓝 0) := by
      have h := (hΛc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Λ] using h
    have := (eventually_nhdsWithin_of_forall fun ε (h : ε ∈ Ioi (0 : ℝ)) => h).and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (half_pos hf₀))).and
        (h0.eventually (gt_mem_nhds (show 0 < m ^ 2 * (f₀ / 2) ^ 2 by positivity))))
    obtain ⟨ε, h1, h2, h3⟩ := this.exists
    exact ⟨ε, h1, h2, h3⟩
  filter_upwards [eventually_exists_intertwine hB.1 (fun n => (hA n).1) hlim hε] with n hn
  obtain ⟨l, g, hg, heq, hgε, hgV⟩ := hn
  have hgb : ∀ x, f₀ / 2 ≤ ‖g x‖ ^ 2 ∧ ‖g x‖ ^ 2 ≤ F ∧ |‖g x‖ ^ 2 - f₀| ≤ ε := fun x => by
    have h := abs_le.1 (hgV x)
    exact ⟨by linarith [h.1], by simp only [F]; linarith [h.2], hgV x⟩
  have hne : ∀ x, g x ≠ 0 := fun x h => by
    have := (hgb x).1
    rw [h, norm_zero] at this
    linarith
  obtain ⟨h, hh, hco, hcD⟩ := exists_gauge_of_intertwine hB.1 (hA n).1 hg hne heq
  refine ⟨h, hh, ?_⟩
  have hC := gaugeTransform_mem_criticalSet P π hh (hA n)
  set c : Form M := gaugeTransform e h (A n) - B
  have hc : IsConnection c := fun a => ⟨(hC.1 a).1.sub (hB.1 a).1, fun x => by
    simp [c, (hC.1 a).2 x, (hB.1 a).2 x]⟩
  have hBc : B + c ∈ criticalSet P π := by simpa [c] using hC
  set R := ε / Real.sqrt (f₀ / 2)
  have hR : 0 < R := div_pos hε (Real.sqrt_pos.2 (half_pos hf₀))
  have hcR : ∀ a x, ‖c a x‖ ≤ R := fun a x => by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (half_pos hf₀))]
    refine le_trans ?_ ((hcD a x).trans (hgε a x))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hgb x).1).trans_eq
      (Real.sqrt_sq (norm_nonneg _))) (norm_nonneg _)
  set f : M → ℝ := fun x => ‖g x‖ ^ 2
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun x =>
    ((contDiff_norm_sq ℝ).contDiffAt.contMDiffAt).comp x (hg x)
  have hdf : ∀ a x, |Manifold.frameDeriv e.toFun a f x| ≤ 2 * (ε * Real.sqrt F) := fun a x => by
    have hfe : f = fun y => ⟪g y, g y⟫ := funext fun y => (real_inner_self_eq_norm_sq _).symm
    rw [hfe, frameDeriv_normSq_eq hB.1 (hA n).1 hg, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
    exact mul_le_mul (hgε a x) (Real.le_sqrt_of_sq_le (hgb x).2.1) (norm_nonneg _) hε.le
  have hv : IsConnection (fun a x => f x • c a x : Form M) := fun a =>
    ⟨hf.smul (hc a).1, fun x => by simp [(hc a).2 x]⟩
  set v : Form M := fun a x => f x • c a x
  have hw : IsConnection (hessian P π B (0, v)).2 := by
    have h := (isSmoothPair_toPair (hessianEnd P π hB.1 (formField e v hv))).2.2
    rwa [toPair_hessianEnd, toPair_formField] at h
  set w := (hessian P π B (0, v)).2 with hwdef
  have hHv : hessianEnd P π hB.1 (formField e v hv) = formField e w hw := by
    refine toPair_injective ?_
    rw [toPair_hessianEnd, toPair_formField, toPair_formField]
    refine Prod.ext ?_ rfl
    simp only [hessian, extendedHessian, Prod.fst_add, add_zero]
    exact hco
  have hQ : ∀ b : Form M, l2Inner e b b = ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν := fun b => by
    simp only [l2Inner, real_inner_self_eq_norm_sq, ν]
  set q := l2Inner e c c
  have hlow : m ^ 2 * l2Inner e v v ≤ l2Inner e w w := by
    have h := hgap (formField e v hv) (fun z hz => ?_)
    · rw [zero_smul, sub_zero, hHv] at h
      have h' := pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) h 2
      rwa [mul_pow, norm_formField_sq, norm_formField_sq] at h'
    · have hker : hessian P π B (toPair z) = 0 := by
        rw [← toPair_hessianEnd P π hB.1, show hessianEnd P π hB.1 z = 0 by
          simpa using SpectralFlow.mem_ker_sub_smul_iff.1 hz, map_zero]
      rw [real_inner_comm, inner_formField, (hnd _ (isSmoothPair_toPair z) hker).1]
      simp [l2Inner]
  have hv' : (f₀ / 2) ^ 2 * q ≤ l2Inner e v v := by
    simp only [q, hQ]
    rw [← integral_const_mul]
    refine integral_mono (hint (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      (hc a).1.continuous.norm.fun_pow 2)))
      (hint (continuous_finsetSum _ fun a _ => (hv a).1.continuous.norm.fun_pow 2)) fun x => ?_
    simp only [v, norm_smul, mul_pow, Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos hf₀).le (hgb x).1 2) (sq_nonneg _)
  have hup : l2Inner e w w ≤ Λ ε * q := by
    refine (l2Inner_hessian_smul_sub_le hB hc hBc hf (by positivity) (by positivity) hR.le
      (sq_nonneg (K * n₀)) (fun x => ⟨(abs_of_nonneg (sq_nonneg _)).trans_le (hgb x).2.1,
        (hgb x).2.2⟩) hdf hcR (hT π B c R hB.1 hc hR hcR) fun b hb => ?_).trans_eq rfl
    rw [hQ, hQ]
    exact hD π B b hB.1 hb
  have hq : q = 0 := by
    have hq0 : 0 ≤ q := l2Inner_self_nonneg c
    by_contra hne'
    have := hlow.trans hup
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg m),
      mul_lt_mul_of_pos_right hεΛ (lt_of_le_of_ne hq0 (Ne.symm hne'))]
  exact sub_eq_zero.1 (eq_zero_of_l2Inner_self_eq_zero (fun a => (hc a).1.continuous) hq)

/-- Every critical point of a small perturbation is non-degenerate if the irreducible ones are,
the reducible ones being gauge transforms of the trivial connection. -/
theorem isNondegenerate_of_isSmall (hπ : IsSmall P π)
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) {α : Form M}
    (hα : α ∈ criticalSet P π) : IsNondegenerate P π α := by
  by_cases hirr : IsIrreducible e α
  · exact hnd α hα hirr
  · obtain ⟨r, hr, hsmall⟩ := hπ
    obtain ⟨h0, hnd0, hred⟩ := hsmall π hr
    obtain ⟨h, hh, rfl⟩ := hred α hα hirr
    by_contra hdeg
    have h' := not_isNondegenerate_gaugeTransform P π (star_mem_gaugeGroup hh) hα hdeg
    rw [← gaugeTransform_mul e hh (star_mem_gaugeGroup hh)] at h'
    refine h' ?_
    simp only [mul_star_of_mem_gaugeGroup hh]
    convert hnd0
    funext a x
    simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]

variable (P π) in
/-- **There are finitely many irreducible critical classes**, if all critical points are
non-degenerate and the critical set is compact up to gauge. -/
theorem finite_irreducibleCriticalClass [ConnectedSpace M]
    (hnd' : ∀ A ∈ criticalSet P π, IsNondegenerate P π A)
    (hcpt : ∀ A : ℕ → Form M, (∀ n, A n ∈ criticalSet P π) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ α ∈ criticalSet P π, ∀ m a,
        Tendsto (fun n => jetNorm e.toFun m (gaugeTransform e (g n) (A (φ n)) a - α a))
          atTop (𝓝 0)) :
    Finite (IrreducibleCriticalClass P π) := by
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  let a := Infinite.natEmbedding (IrreducibleCriticalClass P π)
  choose B hB using fun n => (a n).2
  obtain ⟨φ, hφ, g, hg, α, hα, hlim⟩ := hcpt (fun n => (B n).1) fun n => (B n).2.1
  have hnd := hnd' α hα
  obtain ⟨N, hN⟩ := (eventually_exists_gaugeTransform_eq hα hnd
    (fun n => gaugeTransform_mem_criticalSet P π (hg n) (B (φ n)).2.1) hlim).exists_forall_of_atTop
  have hmk : ∀ n, N ≤ n → (a (φ n)).1 = CriticalClass.mk ⟨α, hα⟩ := fun n hn => by
    obtain ⟨h, hh, heq⟩ := hN n hn
    rw [← hB (φ n)]
    exact Quot.sound ⟨_, mul_mem_gaugeGroup (hg n) hh,
      by rw [gaugeTransform_mul e (hg n) hh, heq]⟩
  have h := a.injective (Subtype.ext ((hmk N le_rfl).trans (hmk (N + 1) N.le_succ).symm))
  exact (hφ N.lt_succ_self).ne h

end FarTopology.InstantonClosed

end
