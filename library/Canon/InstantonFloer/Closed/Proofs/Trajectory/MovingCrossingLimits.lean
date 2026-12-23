/-
Limits and approximants at a moving crossing, in the model of one frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingApproximants
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingConjugation
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingJets
import Canon.InstantonFloer.Closed.Proofs.Trajectory.MovingCrossingForce
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetProduct
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingCrossing

/-!
# The limits at a moving crossing

In another frame a uniform limit of gauge transformations is a gauge limit whose derivatives are
moved by the matrix of the frame.  As the matrices of the model tend uniformly to those of the
time, the glued pairings of the velocity give those of the model.  Connections bounded in an order
up to the time give approximants of the gauge limit of one order more, and of the limits of its
derivatives.

* `FarTopology.InstantonClosed.isGaugeLimit_frame`: the gauge limit in another frame.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_pairing_limits`: the glued pairings.
* `FarTopology.InstantonClosed.IsMovingCrossing.exists_crossingApproximants`: the approximants.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} (f : OrientedFrame o)

variable (e) in
/-- The entries of the matrix between two frames are bounded. -/
theorem exists_bound_transition_apply :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ a b x, |e.transition f x a b| ≤ W := by
  choose w hw using fun a b => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (contMDiff_transition e f a b).continuous.continuousOn
  refine ⟨∑ p : Fin 3 × Fin 3, |w p.1 p.2|, by positivity, fun a b x => ?_⟩
  exact (((Real.norm_eq_abs _).symm.trans_le (hw a b x trivial)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun p : Fin 3 × Fin 3 => |w p.1 p.2|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ (a, b)))

variable [MeasurableSpace M] [BorelSpace M]

/-- **The gauge limit in another frame.** -/
theorem isGaugeLimit_frame {φs : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {β' β : Form M}
    (hφs : ∀ k, φs k ∈ gaugeGroup M) (hlimφ : TendstoUniformly φs φ atTop)
    (hdφ : ∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop) :
    IsGaugeLimit f φs φ
      (matForm (e.transition f) fun i x => φ x * β' i x - β i x * φ x) := by
  refine isGaugeLimit_of_tendstoUniformly hφs hlimφ fun a => ?_
  obtain ⟨W, hW0, hW⟩ := exists_bound_transition_apply e f
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [eventually_all.2 fun b =>
    Metric.tendstoUniformly_iff.1 (hdφ b) (ε / (3 * W + 1)) (by positivity)] with k hk x
  have hd : f.deriv a (φs k) x = ∑ b, e.transition f x a b • e.deriv b (φs k) x :=
    Manifold.frameDeriv_eq_sum_frameMatrix_smul e.isFrame f.toFun a (φs k) x
  rw [dist_eq_norm, hd, matForm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (f := fun b => e.transition f x a b •
    (φ x * β' b x - β b x * φ x) - e.transition f x a b • e.deriv b (φs k) x)
    (n := fun _ => W * (ε / (3 * W + 1))) fun b _ => ?_).trans_lt ?_
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul (hW a b x) (hk b x).le dist_nonneg hW0
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith

variable [T2Space M]

omit [T2Space M] in
/-- Pairings with a moving field of matrices have the limits of those at the time. -/
theorem tendsto_l2Inner_matForm {T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ a b, IsSmoothFamily fun t x => T t x a b) {ψ : Form M} (hψ : IsConnection ψ)
    {X : ℝ → Form M} {t₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 t₀) {V : ℝ}
    (hX : ∀ᶠ t in l, ∀ i, Continuous (X t i) ∧ ∀ x, ‖X t i x‖ ≤ V) {ℓ : ℝ}
    (h : Tendsto (fun t => l2Inner e
      (matForm (fun x => Manifold.frameRatio e.isFrame f.toFun x • (T t₀ x)ᵀ) ψ) (X t)) l
      (𝓝 ℓ)) :
    Tendsto (fun t => l2Inner f ψ (matForm (T t) (X t))) l (𝓝 ℓ) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume f.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hfix : ∀ t, l2Inner e
      (matForm (fun x => Manifold.frameRatio e.isFrame f.toFun x • (T t₀ x)ᵀ) ψ) (X t) =
      l2Inner f ψ (matForm (T t₀) (X t)) := fun t => by
    simp only [l2Inner]
    rw [Manifold.integral_frameVolume_eq_integral_frameRatio_smul e.isFrame f.isFrame]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sum_inner_matForm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, ← real_inner_smul_left]
    refine congrArg (fun q : ℍ[ℝ] => ⟪q, X t b x⟫) ?_
    simp only [matForm, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  simp only [hfix] at h
  refine (h.congr_dist ?_)
  set P := ∫ x, ∑ a, ‖ψ a x‖ ∂Manifold.frameVolume f.toFun
  have hP : 0 ≤ P := integral_nonneg fun x => Finset.sum_nonneg fun a _ => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (3 * |V| * P + 1)
  have hδ : 0 < δ := by positivity
  have hu : ∀ᶠ t in 𝓝 t₀, ∀ a b, ∀ x, |T t x a b - T t₀ x a b| < δ :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun t x => |T t x a b - T t₀ x a b| < δ) fun x _ =>
          (isOpen_lt ((hT a b).continuous.sub ((hT a b).continuous.comp
            (continuous_const.prodMk continuous_snd))).abs continuous_const).mem_nhds
              (by simpa using hδ)).mono fun t ht x => ht x trivial
  filter_upwards [hX, hu.filter_mono hl] with t ht htT
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq]
  have hc : ∀ s, Continuous fun x => ∑ a, ⟪ψ a x, matForm (T s) (X t) a x⟫ := fun s =>
    continuous_finsetSum _ fun a _ => (hψ a).1.continuous.inner
      (continuous_finsetSum _ fun b _ => (contMDiff_slice (hT a b) s).continuous.smul (ht b).1)
  simp only [l2Inner]
  rw [← integral_sub (integrable_of_continuous f.isFrame (hc t₀))
    (integrable_of_continuous f.isFrame (hc t)), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun x => 3 * |V| * δ * ∑ a, ‖ψ a x‖)
    ((integrable_of_continuous f.isFrame
      (continuous_finsetSum _ fun a _ => (hψ a).1.continuous.norm)).const_mul _)
    (.of_forall fun x => ?_)).trans_lt ?_
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun a _ => ?_
    rw [← inner_sub_right, Real.norm_eq_abs, mul_comm _ ‖ψ a x‖]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [matForm, matForm, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (f := fun b => T t₀ x a b • X t b x - T t x a b • X t b x)
      (n := fun _ => δ * |V|) fun b _ => ?_).trans_eq (by simp; ring)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul (htT a b x).le (((ht b).2 x).trans (le_abs_self V)) (norm_nonneg _) hδ.le
  · rw [integral_const_mul]
    show 3 * |V| * δ * P < ε
    rw [show 3 * |V| * δ * P = ε * (3 * |V| * P) / (3 * |V| * P + 1) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith

/-- Conjugated differences approximate in the orders of their factors. -/
theorem exists_conjApproximants [ConnectedSpace M] {n : ℕ} (hn : 1 ≤ n) {χ : ℕ → M → ℍ[ℝ]}
    (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {K : ℝ} (hK : ∀ k x, ‖χ k x‖ ≤ K)
    (hKj : ∀ k, jetNorm e.toFun (n + 1) (χ k) ≤ K) {p : M → ℍ[ℝ]} (hp : Continuous p)
    (hp1 : ∀ x, ‖p x‖ = 1) (hlim : Tendsto (fun k => meanNorm e.toFun (χ k - p)) atTop (𝓝 0))
    {X Y : ℕ → Form M} (hX : ∀ k, IsConnection (X k)) (hY : ∀ k, IsConnection (Y k))
    {ξ ζ : Form M} (hξ : ∀ i, TendstoUniformly (fun k => X k i) (ξ i) atTop)
    (hζ : ∀ i, TendstoUniformly (fun k => Y k i) (ζ i) atTop) {J : ℝ}
    (hXJ : ∀ k, formJet e n (X k) ≤ J) (hYJ : ∀ k, formJet e n (Y k) ≤ J) :
    ∃ (C : ℝ) (w : ℕ → Form M), (∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w k i)) ∧
      (∀ k, formJet f n (w k) ≤ C ∧ ∀ i x, ‖w k i x‖ ≤ C) ∧
      ∀ i, Tendsto (fun k => meanNorm f.toFun (w k i -
        matForm (e.transition f) (fun j x => ξ j x - star (p x) * ζ j x * p x) i)) atTop (𝓝 0) := by
  have : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  set μ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  have hSχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (χ k x) := fun k =>
    S.contMDiff.comp (hχ k)
  obtain ⟨W, hW0, hW⟩ := exists_bound_transition_apply e f
  set v : ℕ → Form M := fun k j x => X k j x - star (χ k x) * Y k j x * χ k x
  set z : Form M := fun j x => ξ j x - star (p x) * ζ j x * p x
  have hv : ∀ k j, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v k j) := fun k j =>
    (hX k j).1.sub (contMDiff_mul_quaternion (contMDiff_mul_quaternion (hSχ k) (hY k j).1) (hχ k))
  have hw : ∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (matForm (e.transition f) (v k) i) := fun k i =>
    contMDiff_finsetSum fun j _ => (contMDiff_transition e f i j).smul (hv k j)
  -- bounds in the supremum
  choose BX hBX0 hBX using fun i =>
    exists_norm_le_of_tendstoUniformly (fun k => (hX k i).1.continuous) (hξ i)
  choose BY hBY0 hBY using fun i =>
    exists_norm_le_of_tendstoUniformly (fun k => (hY k i).1.continuous) (hζ i)
  set R := ∑ i, (BX i + BY i)
  have hR : ∀ i, BX i ≤ R ∧ BY i ≤ R := fun i => by
    have h := Finset.single_le_sum (f := fun i => BX i + BY i)
      (fun i _ => add_nonneg (hBX0 i) (hBY0 i)) (Finset.mem_univ i)
    exact ⟨by linarith [hBY0 i], by linarith [hBX0 i]⟩
  have hR0 : 0 ≤ R := (hBX0 0).trans (hR 0).1
  have hζb : ∀ i x, ‖ζ i x‖ ≤ R := fun i x => le_of_tendsto ((hζ i).tendsto_at x).norm
    (Eventually.of_forall fun k => (hBY i k x).trans (hR i).2)
  -- one product
  obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le_succ e.isFrame finrank_euclideanSpace_fin μ hn
  obtain ⟨Q, hQ0, hQ⟩ :=
    exists_jetNorm_bilin_le_succ e.isFrame finrank_euclideanSpace_fin μ.flip hn
  set D := |J| + Q * (P * (|J| * |K|) * (‖S‖ * |K|))
  have hvj : ∀ k j, jetNorm e.toFun n (v k j) ≤ D := fun k j => by
    have hyχ := contMDiff_mul_quaternion (hY k j).1 (hχ k)
    refine (jetNorm_sub_le e.isFrame n (hX k j).1
      (contMDiff_mul_quaternion (contMDiff_mul_quaternion (hSχ k) (hY k j).1) (hχ k))).trans
      (add_le_add (((jetNorm_le_formJet n _ j).trans (hXJ k)).trans (le_abs_self J)) ?_)
    simp only [mul_assoc (star (χ k _))]
    refine (hQ _ hyχ _ (hSχ k)).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      ((hP _ (hY k j).1 _ (hχ k)).trans (mul_le_mul_of_nonneg_left (mul_le_mul
        (((jetNorm_le_formJet n _ j).trans (hYJ k)).trans (le_abs_self J))
        ((hKj k).trans (le_abs_self K)) (jetNorm_nonneg _ _) (abs_nonneg J)) hP0))
      ((jetNorm_clm_le e.isFrame S (n + 1) (hχ k)).trans
        (mul_le_mul_of_nonneg_left ((hKj k).trans (le_abs_self K)) (norm_nonneg S)))
      (jetNorm_nonneg _ _) (by positivity)) hQ0)
  obtain ⟨A, hA, hA'⟩ := exists_formJet_matForm_le e (isCompact_singleton (x := (0 : ℝ)))
    (T := fun _ => e.transition f) (fun a b => (contMDiff_transition e f a b).comp contMDiff_snd) n
  obtain ⟨E, hE, hE'⟩ := exists_jetNorm_frame_le (V := ℍ[ℝ]) e f n
  obtain ⟨E₀, hE₀, hE₀'⟩ :=
    Cylinder.exists_meanNorm_le_of_frames (V := ℍ[ℝ]) e.isFrame f.isFrame
  have hsup : ∀ k i x, ‖matForm (e.transition f) (v k) i x‖ ≤ 3 * (W * (R + |K| * R * |K|)) :=
    fun k i x => by
    refine (norm_sum_le_of_le _ (n := fun _ => W * (R + |K| * R * |K|)) fun j _ => ?_).trans_eq
      (by simp)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hW i j x) ((norm_sub_le _ _).trans (add_le_add
      ((hBX j k x).trans (hR j).1) ?_)) (norm_nonneg _) hW0
    rw [norm_mul, norm_mul, norm_star]
    have hKx := (hK k x).trans (le_abs_self K)
    exact mul_le_mul (mul_le_mul hKx ((hBY j k x).trans (hR j).2) (norm_nonneg _) (abs_nonneg K))
      hKx (norm_nonneg _) (by positivity)
  refine ⟨E * (A * (3 * D)) + 3 * (W * (R + |K| * R * |K|)),
    fun k => matForm (e.transition f) (v k), hw, fun k => ⟨?_, fun i x =>
      (hsup k i x).trans (le_add_of_nonneg_left (by positivity))⟩, fun i => ?_⟩
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hvc : IsConnection (v k) := fun j => ⟨hv k j, fun x => by
      simp [v, (hX k j).2 x, (hY k j).2 x]
      ring⟩
    rw [formJet]
    refine (Finset.sum_le_sum fun j _ => hE' _ (hw k j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hA' 0 rfl _ hvc).trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun j _ => hvj k j).trans_eq (by simp)) hA)) hE
  · have hxc : ∀ j, Continuous (ξ j) := fun j =>
      (hξ j).continuous (Frequently.of_forall fun k => (hX k j).1.continuous)
    have hzc : ∀ j, Continuous (ζ j) := fun j =>
      (hζ j).continuous (Frequently.of_forall fun k => (hY k j).1.continuous)
    have hz : ∀ j, Continuous (z j) := fun j =>
      (hxc j).sub ((hp.star.mul (hzc j)).mul hp)
    have hdj : ∀ j, Tendsto (fun k => meanNorm e.toFun (v k j - z j)) atTop (𝓝 0) := fun j => by
      refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (g := fun k =>
        meanNorm e.toFun (X k j - ξ j) + ((|K| + 1) * R * meanNorm e.toFun (χ k - p) +
          |K| * meanNorm e.toFun (Y k j - ζ j))) (fun k => ?_) ?_
      · have hχc := (hχ k).continuous
        have hYc := (hY k j).1.continuous
        have c0 : Continuous (X k j - ξ j) := (hX k j).1.continuous.sub (hxc j)
        have c1 : Continuous fun x => -(star (χ k x - p x) * Y k j x * χ k x +
            star (p x) * ζ j x * (χ k x - p x)) :=
          ((((hχc.sub hp).star.mul hYc).mul hχc).add
            ((hp.star.mul (hzc j)).mul (hχc.sub hp))).neg
        have c2 : Continuous fun x => -(star (p x) * (Y k j - ζ j) x * χ k x) :=
          ((hp.star.mul (hYc.sub (hzc j))).mul hχc).neg
        rw [show v k j - z j = (X k j - ξ j) + ((fun x => -(star (χ k x - p x) * Y k j x * χ k x +
            star (p x) * ζ j x * (χ k x - p x))) +
              fun x => -(star (p x) * (Y k j - ζ j) x * χ k x)) from funext fun x => by
          simp only [v, z, Pi.sub_apply, Pi.add_apply, star_sub]
          noncomm_ring]
        refine (meanNorm_add_le e.isFrame c0 (c1.add c2)).trans (add_le_add le_rfl
          ((meanNorm_add_le e.isFrame c1 c2).trans (add_le_add ?_ ?_)))
        · refine meanNorm_le_mul e.isFrame (hχc.sub hp) (by positivity) fun x => ?_
          rw [norm_neg]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, hp1 x, Pi.sub_apply]
          nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul ((hBY j k x).trans (hR j).2)
            ((hK k x).trans (le_abs_self K)) (norm_nonneg _) hR0) (norm_nonneg (χ k x - p x)),
            mul_le_mul_of_nonneg_left (hζb j x) (norm_nonneg (χ k x - p x))]
        · refine meanNorm_le_mul e.isFrame (hYc.sub (hzc j)) (abs_nonneg K) fun x => ?_
          rw [norm_neg, norm_mul, norm_mul, norm_star, hp1 x, one_mul, mul_comm |K|]
          exact mul_le_mul_of_nonneg_left ((hK k x).trans (le_abs_self K)) (norm_nonneg _)
      · simpa using (tendsto_meanNorm_sub_of_tendstoUniformly (e := e) (hξ j)).add
          ((hlim.const_mul ((|K| + 1) * R)).add
            ((tendsto_meanNorm_sub_of_tendstoUniformly (e := e) (hζ j)).const_mul |K|))
    refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (g := fun k =>
      E₀ * ((W * meanNorm e.toFun (v k 0 - z 0) + W * meanNorm e.toFun (v k 1 - z 1)) +
        W * meanNorm e.toFun (v k 2 - z 2))) (fun k => ?_) ?_
    · have hc : ∀ j, Continuous fun x => e.transition f x i j • (v k j - z j) x := fun j =>
        (contMDiff_transition e f i j).continuous.smul ((hv k j).continuous.sub (hz j))
      rw [show matForm (e.transition f) (v k) i - matForm (e.transition f) z i =
          ((fun x => e.transition f x i 0 • (v k 0 - z 0) x) +
            fun x => e.transition f x i 1 • (v k 1 - z 1) x) +
              fun x => e.transition f x i 2 • (v k 2 - z 2) x from funext fun x => by
        simp [matForm, Fin.sum_univ_three, smul_sub]
        abel]
      refine (hE₀' _ (((hc 0).add (hc 1)).add (hc 2))).trans (mul_le_mul_of_nonneg_left ?_ hE₀)
      refine (meanNorm_add_le e.isFrame ((hc 0).add (hc 1)) (hc 2)).trans (add_le_add
        ((meanNorm_add_le e.isFrame (hc 0) (hc 1)).trans (add_le_add ?_ ?_)) ?_) <;>
      · refine meanNorm_le_mul e.isFrame ((hv k _).continuous.sub (hz _)) hW0 fun x => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hW i _ x) (norm_nonneg _)
    · simpa using ((((hdj 0).const_mul W).add ((hdj 1).const_mul W)).add
        ((hdj 2).const_mul W)).const_mul E₀

namespace IsMovingCrossing

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {B : ℝ → Form M} {a b t₀ : ℝ}
  (hc : IsMovingCrossing e F G B a b t₀)

include hc

omit [T2Space M] in
/-- **The glued pairings of the model** from those of the velocity. -/
theorem exists_pairing_limits (hF : IsSmoothFramePath e F) {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}
    {η : Fin 3 → M → ℍ[ℝ]} (hg : IsGaugeLimit f g φ η)
    (hpt : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (φ x)))
    {G₀ H : PairFields f →L[ℝ] Completion (PairFields f)} (hG : hg.HasLimitMap G₀)
    (hH : hg.star.HasLimitMap H) {ι : Type*}
    {bas : HilbertBasis ι ℝ (Completion (PairFields f))} {ek : ι → PairFields f}
    (hek : ∀ k, (ek k : Completion (PairFields f)) = bas k)
    (hmode : ∀ ψ, IsConnection ψ →
      (∃ ℓ, Tendsto (fun s => l2Inner e ψ (formVelocity B s)) (𝓝[<] t₀) (𝓝 ℓ) ∧
        Tendsto (fun t => l2Inner e ψ fun i x => star (φ x) * formVelocity B t i x * φ x)
          (𝓝[>] t₀) (𝓝 ℓ)) ∧
      ∃ ℓ, Tendsto (fun t => l2Inner e ψ (formVelocity B t)) (𝓝[>] t₀) (𝓝 ℓ) ∧
        Tendsto (fun s => l2Inner e ψ fun i x => φ x * formVelocity B s i x * star (φ x))
          (𝓝[<] t₀) (𝓝 ℓ)) :
    (∀ k, ∃ l, Tendsto (fun t => ⟪bas k, sideMap Completion.toComplL G₀ t₀ t
        (differenceField f 0 (crossingPath e f F B) t)⟫) (𝓝[≠] t₀) (𝓝 l)) ∧
      ∀ k, ∃ l, Tendsto (fun t => ⟪bas k, sideMap H Completion.toComplL t₀ t
        (differenceField f 0 (crossingPath e f F B) t)⟫) (𝓝[≠] t₀) (𝓝 l) := by
  have hT := fun a b => (isSmoothFamily_crossing f hF a b).1
  set u := differenceField f 0 (crossingPath e f F B)
  set ψ : ι → Form M := fun k => matForm
    (fun x => Manifold.frameRatio e.isFrame f.toFun x • (crossingMatrix e f F t₀ x)ᵀ)
    (toPair (ek k)).2
  have hz : ∀ k, IsConnection (toPair (ek k)).2 := fun k => (isSmoothPair_toPair (ek k)).2.2
  have hψ : ∀ k, IsConnection (ψ k) := fun k => isConnection_matForm_of_smooth (fun a b => by
    exact ((Manifold.contMDiff_frameRatio e.isFrame f.isFrame).mul
      (contMDiff_slice (hT b a) t₀)).congr fun x => by simp) (hz k)
  have hu : ∀ t (ht : t ∈ Ioo a b \ {t₀}),
      u t = formField f _ ((crossingPath_smooth f hF hc).2 t ht) := fun t ht =>
    toPair_injective ((toPair_differenceField f hF hc ht).trans (toPair_ofPair _ _).symm)
  have hcoe : ∀ t ∈ Ioo a b \ {t₀}, ∀ k, ⟪bas k, ((u t :) : Completion (PairFields f))⟫ =
      l2Inner f (toPair (ek k)).2 (matForm (crossingMatrix e f F t) (formVelocity B t)) :=
    fun t ht k => by
      rw [← hek, Completion.inner_coe, inner_eq_integral_pairInner,
        toPair_differenceField f hF hc ht]
      simp [pairInner, l2Inner, crossingPath]
  have hconj : ∀ {p : M → ℍ[ℝ]}, Continuous p → (∀ x, ‖p x‖ = 1) → ∀ t ∈ Ioo a b \ {t₀}, ∀ i,
      Continuous fun x => star (p x) * formVelocity B t i x * p x := fun hp _ t ht i =>
    (hp.star.mul ((contMDiff_parts hF hc ht).1 i).1.continuous).mul hp
  obtain ⟨V, R, -, -, hV⟩ := hc.exists_bounds
  have hcoeG : ∀ t ∈ Ioo a b \ {t₀}, ∀ k, ⟪bas k, G₀ (u t)⟫ = l2Inner f (toPair (ek k)).2
      (matForm (crossingMatrix e f F t) fun i x => star (φ x) * formVelocity B t i x * φ x) :=
    fun t ht k => by
      rw [← hek, hu t ht, hg.inner_sideMap_formField hG hpt, matForm_conj]
      rfl
  have hcoeH : ∀ t ∈ Ioo a b \ {t₀}, ∀ k, ⟪bas k, H (u t)⟫ = l2Inner f (toPair (ek k)).2
      (matForm (crossingMatrix e f F t) fun i x => φ x * formVelocity B t i x * star (φ x)) :=
    fun t ht k => by
      rw [← hek, hu t ht, hg.star.inner_sideMap_formField hH (fun x => (hpt x).star), matForm_conj]
      simp only [star_star]
      rfl
  have hevl : ∀ᶠ t in 𝓝[<] t₀, t < t₀ ∧ t ∈ Ioo a b \ {t₀} := eventually_of_mem
    (Ioo_mem_nhdsLT hc.lt_left) fun t ht => ⟨ht.2, ⟨ht.1, ht.2.trans hc.lt_right⟩, ht.2.ne⟩
  have hevr : ∀ᶠ t in 𝓝[>] t₀, t₀ < t ∧ t ∈ Ioo a b \ {t₀} := eventually_of_mem
    (Ioo_mem_nhdsGT hc.lt_right) fun t ht => ⟨ht.1, ⟨hc.lt_left.trans ht.1, ht.2⟩, ht.1.ne'⟩
  have key : ∀ (k : ι) {X : ℝ → Form M} {l : Filter ℝ}, l ≤ 𝓝 t₀ →
      (∀ᶠ t in l, ∀ i, Continuous (X t i) ∧ ∀ x, ‖X t i x‖ ≤ V) → ∀ {ℓ},
      Tendsto (fun t => l2Inner e (ψ k) (X t)) l (𝓝 ℓ) →
      Tendsto (fun t => l2Inner f (toPair (ek k)).2 (matForm (crossingMatrix e f F t) (X t))) l
        (𝓝 ℓ) := fun k {X} {l} hl hX {ℓ} h => tendsto_l2Inner_matForm f hT (hz k) hl hX h
  have hφ' : ∀ x, ‖star (φ x)‖ = 1 := fun x => by rw [norm_star, hg.norm_eq_one]
  have hX₁ : ∀ t ∈ Ioo a b \ {t₀}, ∀ i, Continuous (formVelocity B t i) ∧
      ∀ x, ‖formVelocity B t i x‖ ≤ V := fun t ht i =>
    ⟨((contMDiff_parts hF hc ht).1 i).1.continuous, fun x => (hV t ht i x).1⟩
  have hX₂ : ∀ t ∈ Ioo a b \ {t₀}, ∀ i,
      Continuous (fun x => star (φ x) * formVelocity B t i x * φ x) ∧
        ∀ x, ‖star (φ x) * formVelocity B t i x * φ x‖ ≤ V := fun t ht i =>
    ⟨hconj hg.continuous hg.norm_eq_one t ht i, fun x => by
      simpa [norm_mul, hg.norm_eq_one] using (hV t ht i x).1⟩
  have hX₃ : ∀ t ∈ Ioo a b \ {t₀}, ∀ i,
      Continuous (fun x => φ x * formVelocity B t i x * star (φ x)) ∧
        ∀ x, ‖φ x * formVelocity B t i x * star (φ x)‖ ≤ V := fun t ht i =>
    ⟨by simpa using hconj hg.continuous.star hφ' t ht i, fun x => by
      simpa [norm_mul, hg.norm_eq_one] using (hV t ht i x).1⟩
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨⟨ℓ, h1, h2⟩, -⟩ := hmode _ (hψ k)
    refine ⟨ℓ, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨(key k nhdsWithin_le_nhds (hevl.mono fun t ht => hX₁ t ht.2) h1).congr'
      (hevl.mono fun t ht => ?_),
      (key k nhdsWithin_le_nhds (hevr.mono fun t ht => hX₂ t ht.2) h2).congr'
      (hevr.mono fun t ht => ?_)⟩
    · simp only [sideMap, if_pos ht.1]
      exact (hcoe t ht.2 k).symm
    · simp only [sideMap, if_neg ht.1.not_gt]
      exact (hcoeG t ht.2 k).symm
  · obtain ⟨-, ℓ, h1, h2⟩ := hmode _ (hψ k)
    refine ⟨ℓ, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨(key k nhdsWithin_le_nhds (hevl.mono fun t ht => hX₃ t ht.2) h2).congr'
      (hevl.mono fun t ht => ?_),
      (key k nhdsWithin_le_nhds (hevr.mono fun t ht => hX₁ t ht.2) h1).congr'
      (hevr.mono fun t ht => ?_)⟩
    · simp only [sideMap, if_pos ht.1]
      exact (hcoeH t ht.2 k).symm
    · simp only [sideMap, if_neg ht.1.not_gt]
      exact (hcoe t ht.2 k).symm

/-- **The approximants at a moving crossing** from bounds of the connection in an order. -/
theorem exists_crossingApproximants [ConnectedSpace M] {φs : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]}
    {β' β : Form M} (hlim' : ∀ i, TendstoUniformly (fun t => B t i) (β' i) (𝓝[<] t₀))
    (hlim : ∀ i, TendstoUniformly (fun t => B t i) (β i) (𝓝[>] t₀))
    (hφs : ∀ k, φs k ∈ gaugeGroup M) (hlimφ : TendstoUniformly φs φ atTop)
    (hdφ : ∀ i, TendstoUniformly (fun k => e.deriv i (φs k))
      (fun x => φ x * β' i x - β i x * φ x) atTop) {n : ℕ} (hn : 1 ≤ n)
    (hB : ∀ a' b', a < a' → a' < t₀ → t₀ < b' → b' < b →
      ∃ C, ∀ t ∈ Ioo a' b' \ {t₀}, formJet e n (B t) ≤ C) :
    ∃ (C : ℝ) (χ : ℕ → M → ℍ[ℝ]) (wl wr : ℕ → Form M),
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) ∧
      (∀ k i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (wl k i) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (wr k i)) ∧
      (∀ k, jetNorm f.toFun (n + 1) (χ k) ≤ C ∧ ∀ x, ‖χ k x‖ ≤ C) ∧
      (∀ k, formJet f n (wl k) ≤ C ∧ formJet f n (wr k) ≤ C ∧
        ∀ i x, ‖wl k i x‖ ≤ C ∧ ‖wr k i x‖ ≤ C) ∧
      Tendsto (fun k => meanNorm f.toFun (χ k - φs k)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => meanNorm f.toFun (wl k i - fun x => star (φ x) *
          matForm (e.transition f) (fun i x => φ x * β' i x - β i x * φ x) i x)) atTop (𝓝 0) ∧
        Tendsto (fun k => meanNorm f.toFun (wr k i - fun x => star (star (φ x)) *
          star (matForm (e.transition f) (fun i x => φ x * β' i x - β i x * φ x) i x))) atTop
          (𝓝 0) := by
  have hgl := isGaugeLimit_frame f hφs hlimφ hdφ
  -- sequences of times on the two sides
  obtain ⟨u, -, hu', hulim⟩ := exists_seq_strictAnti_tendsto'
    (show 0 < (t₀ - a) / 2 by linarith [hc.lt_left])
  obtain ⟨w, -, hw', hwlim⟩ := exists_seq_strictAnti_tendsto'
    (show 0 < (b - t₀) / 2 by linarith [hc.lt_right])
  set sl : ℕ → ℝ := fun k => t₀ - u k
  set sr : ℕ → ℝ := fun k => t₀ + w k
  have hsl : Tendsto sl atTop (𝓝[<] t₀) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [sl] using hulim.const_sub t₀, Eventually.of_forall fun k => sub_lt_self _ (hu' k).1⟩
  have hsr : Tendsto sr atTop (𝓝[>] t₀) := tendsto_nhdsWithin_iff.2
    ⟨by simpa [sr] using hwlim.const_add t₀,
      Eventually.of_forall fun k => lt_add_of_pos_right _ (hw' k).1⟩
  have hin : ∀ k, sl k ∈ Ioo ((a + t₀) / 2) ((t₀ + b) / 2) \ {t₀} ∧
      sr k ∈ Ioo ((a + t₀) / 2) ((t₀ + b) / 2) \ {t₀} := fun k =>
    ⟨⟨⟨by linarith [(hu' k).2], by linarith [(hu' k).1, hc.lt_right]⟩,
        (sub_lt_self _ (hu' k).1).ne⟩,
      ⟨⟨by linarith [(hw' k).1, hc.lt_left], by linarith [(hw' k).2]⟩,
        (lt_add_of_pos_right _ (hw' k).1).ne'⟩⟩
  obtain ⟨J, hJ⟩ := hB ((a + t₀) / 2) ((t₀ + b) / 2) (by linarith [hc.lt_left])
    (by linarith [hc.lt_left]) (by linarith [hc.lt_right]) (by linarith [hc.lt_right])
  have hsub : Ioo ((a + t₀) / 2) ((t₀ + b) / 2) \ {t₀} ⊆ Ioo a b \ {t₀} := fun x hx =>
    ⟨⟨by linarith [hx.1.1, hc.lt_left], by linarith [hx.1.2, hc.lt_right]⟩, hx.2⟩
  have hl : ∀ i, TendstoUniformly (fun k => B (sl k) i) (β' i) atTop := fun i s hs =>
    hsl.eventually (hlim' i s hs)
  have hr : ∀ i, TendstoUniformly (fun k => B (sr k) i) (β i) atTop := fun i s hs =>
    hsr.eventually (hlim i s hs)
  have hBl := fun k => hc.isConnection _ (hsub (hin k).1)
  have hBr := fun k => hc.isConnection _ (hsub (hin k).2)
  obtain ⟨K, χ, hχ, hχK, hχj, hχlim⟩ := FarTopology.InstantonClosed.exists_crossingApproximants
    (e := e) n hφs hlimφ hdφ hBl hBr hl hr (fun k => hJ _ (hin k).1) fun k => hJ _ (hin k).2
  obtain ⟨E, hE, hE'⟩ := exists_jetNorm_frame_le (V := ℍ[ℝ]) e f (n + 1)
  obtain ⟨E₀, hE₀, hE₀'⟩ :=
    Cylinder.exists_meanNorm_le_of_frames (V := ℍ[ℝ]) e.isFrame f.isFrame
  have : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  have hK' : 0 ≤ K := (jetNorm_nonneg _ _).trans (hχj 0)
  have hφc := hgl.continuous
  have hφ1 := hgl.norm_eq_one
  have hu1 : ∀ x, star (φ x) * φ x = 1 ∧ φ x * star (φ x) = 1 := fun x => by
    constructor
    · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hφ1 x]; simp
    · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hφ1 x]; simp
  obtain ⟨Cl, wl, hwl, hwlb, hwll⟩ := exists_conjApproximants f hn hχ hχK hχj hφc hφ1 hχlim hBl
    hBr hl hr (fun k => hJ _ (hin k).1) fun k => hJ _ (hin k).2
  obtain ⟨Cr, wr, hwr, hwrb, hwrl⟩ := exists_conjApproximants f hn
    (χ := fun k x => star (χ k x)) (p := fun x => star (φ x)) (fun k => S.contMDiff.comp (hχ k))
    (K := (1 + ‖S‖) * K)
    (fun k x => by
      rw [norm_star]
      exact (hχK k x).trans (le_mul_of_one_le_left hK' (le_add_of_nonneg_right (norm_nonneg S))))
    (fun k => (jetNorm_clm_le e.isFrame S (n + 1) (hχ k)).trans
      (mul_le_mul (le_add_of_nonneg_left zero_le_one) (hχj k) (jetNorm_nonneg _ _) (by positivity)))
    hφc.star (fun x => by rw [norm_star, hφ1 x])
    (squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => (meanNorm_le_mul e.isFrame
      ((hχ k).continuous.sub hφc) zero_le_one fun x => by simp [← star_sub]).trans_eq
        (one_mul _)) hχlim)
    hBr hBl hr hl (fun k => hJ _ (hin k).2) fun k => hJ _ (hin k).1
  refine ⟨K + E * K + |Cl| + |Cr|, χ, wl, wr, hχ, fun k i => ⟨hwl k i, hwr k i⟩,
    fun k => ⟨?_, fun x => ?_⟩, fun k => ⟨?_, ?_, fun i x => ⟨?_, ?_⟩⟩, ?_, fun i => ⟨?_, ?_⟩⟩
  · linarith [(hE' _ (hχ k)).trans (mul_le_mul_of_nonneg_left (hχj k) hE), abs_nonneg Cl,
      abs_nonneg Cr]
  · linarith [hχK k x, mul_nonneg hE hK', abs_nonneg Cl, abs_nonneg Cr]
  · linarith [(hwlb k).1, le_abs_self Cl, mul_nonneg hE hK', abs_nonneg Cr]
  · linarith [(hwrb k).1, le_abs_self Cr, mul_nonneg hE hK', abs_nonneg Cl]
  · linarith [(hwlb k).2 i x, le_abs_self Cl, mul_nonneg hE hK', abs_nonneg Cr]
  · linarith [(hwrb k).2 i x, le_abs_self Cr, mul_nonneg hE hK', abs_nonneg Cl]
  · have hsum := (hχlim.const_mul E₀).add
      ((tendsto_meanNorm_sub_of_tendstoUniformly (e := e) hlimφ).const_mul E₀)
    refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (g := fun k =>
      E₀ * meanNorm e.toFun (χ k - φ) + E₀ * meanNorm e.toFun (φs k - φ)) (fun k => ?_)
      (by simpa using hsum)
    have h1 := (hχ k).continuous.sub hφc
    have h2 := (hφs k).1.continuous.sub hφc
    rw [show χ k - φs k = (χ k - φ) + -(φs k - φ) by abel, ← mul_add]
    refine (hE₀' _ (h1.add h2.neg)).trans (mul_le_mul_of_nonneg_left
      ((meanNorm_add_le e.isFrame h1 h2.neg).trans (add_le_add le_rfl ?_)) hE₀)
    exact (meanNorm_le_mul e.isFrame h2 zero_le_one fun x => by simp [norm_sub_rev]).trans_eq
      (one_mul _)
  · refine (hwll i).congr fun k => ?_
    congr 2
    funext x
    simp only [matForm, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, ← mul_assoc, (hu1 x).1, one_mul, mul_assoc]
  · refine (hwrl i).congr fun k => ?_
    have hre : ∀ {γ : Form M} {l : Filter ℝ} [l.NeBot], l ≤ 𝓝[≠] t₀ →
        (∀ i, TendstoUniformly (fun t => B t i) (γ i) l) → ∀ j x, (γ j x).re = 0 :=
      fun {γ l} _ hl hγ => (continuous_and_re_eq_zero_of_tendsto
        (eventually_of_mem (hl (inter_mem (mem_nhdsWithin_of_mem_nhds
          (Ioo_mem_nhds hc.lt_left hc.lt_right)) self_mem_nhdsWithin))
            fun t ht => hc.isConnection t ⟨ht.1, ht.2⟩)
        hγ).2
    have hb' := hre (nhdsLT_le_nhdsNE t₀) hlim'
    have hb := hre (nhdsGT_le_nhdsNE t₀) hlim
    congr 2
    funext x
    simp only [matForm, star_star, star_sum, Quaternion.star_smul, Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 (hb' j x),
      Quaternion.star_eq_neg.2 (hb j x), mul_sub, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
      (hu1 x).2, one_mul]
    congr 1
    noncomm_ring

end IsMovingCrossing

end FarTopology.InstantonClosed
