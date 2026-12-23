/-
The derivative of a curve of trajectories moved to have lost a fixed amount at the time zero.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ReadingForm
import Canon.InstantonFloer.Closed.Proofs.Gluing.TrajectoryEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectoryLevel

/-!
# Curves of normalised trajectories

A curve of trajectories is given whose products at each time with the forms orthogonal to the
orbit have derivatives at a parameter, with continuous vector field and a Lipschitz bound on
bounded times.  Then the time of a fixed level of the functional is differentiable there, and the
moved curve has as tangent the old one plus the velocity times the derivative of the time, in the
products and in the phases on windows.

## Main results

* `FarTopology.InstantonClosed.exists_abs_perturbedChernSimons_expansion`: the functional to
  first order.
* `FarTopology.InstantonClosed.hasFDerivAt_of_deriv_continuous_snd`: joint derivatives.
* `FarTopology.InstantonClosed.exists_hasDerivAt_levelTime`: the derivative of the time.
* `FarTopology.InstantonClosed.exists_isPositiveTangent_normal`: normalised positive tangents.
* `FarTopology.InstantonClosed.exists_normalisedCurve`: the curve in the moduli space.
* `FarTopology.InstantonClosed.hasDerivAt_moved_product`,
  `FarTopology.InstantonClosed.hasDerivAt_moved_phase`: the derivatives along the moved curve.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed MeasureTheory FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

/-- A function of two variables is differentiable where it is in the first variable and has a
derivative in the second which is continuous there. -/
theorem hasFDerivAt_of_deriv_continuous_snd {f f' : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a : ℝ}
    (ha : HasDerivAt (fun r => f (r, p.2)) a p.1)
    (hf : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => f (q.1, s)) (f' q) q.2) (hc : ContinuousAt f' p) :
    HasFDerivAt f (a • ContinuousLinearMap.fst ℝ ℝ ℝ + f' p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have h1 : ∀ᶠ q in 𝓝 p, |f (q.1, p.2) - f p - (q.1 - p.1) * a| ≤ ε / 2 * |q.1 - p.1| := by
    have := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 ha) (half_pos hε))
    filter_upwards [(continuous_fst.tendsto p).eventually this] with q hq
    simpa [Real.norm_eq_abs, mul_comm] using hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and (Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)))
  filter_upwards [h1, Metric.ball_mem_nhds p hδ] with q hq hqball
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hqball
  have hseg : ∀ s ∈ uIcc p.2 q.2, ((q.1, s) : ℝ × ℝ) ∈ Metric.ball p δ := fun s hs => by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt hqball.1 (lt_of_le_of_lt ?_ hqball.2)
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc hs
  have h2 : |f q - f (q.1, p.2) - f' p * (q.2 - p.2)| ≤ ε / 2 * |q.2 - p.2| := by
    have := (convex_uIcc p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => f (q.1, s) - f' p * s) (f' := fun s => f' (q.1, s) - f' p * 1) (C := ε / 2)
      (fun s hs => (((hball _ (hseg s hs)).1).sub
        ((hasDerivAt_id s).const_mul (f' p))).hasDerivWithinAt)
      (fun s hs => by simpa [Real.dist_eq] using (hball _ (hseg s hs)).2.le)
      left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    ring
  simp only [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, smul_eq_mul,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  calc |f q - f p - (a * (q.1 - p.1) + f' p * (q.2 - p.2))|
      = |(f q - f (q.1, p.2) - f' p * (q.2 - p.2)) +
          (f (q.1, p.2) - f p - (q.1 - p.1) * a)| := by ring_nf
    _ ≤ ε / 2 * |q.2 - p.2| + ε / 2 * |q.1 - p.1| := (abs_add_le _ _).trans (add_le_add h2 hq)
    _ ≤ ε * max |q.1 - p.1| |q.2 - p.2| := by
        nlinarith [le_max_left |q.1 - p.1| |q.2 - p.2|, le_max_right |q.1 - p.1| |q.2 - p.2|]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **The functional to first order** where the vector field is continuous: the error is a
multiple of the distance times it and the change of the vector field. -/
theorem exists_abs_perturbedChernSimons_expansion : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (A B : Form M) (r ε : ℝ), IsConnection A → IsConnection B → 0 ≤ r → r ≤ 1 → 0 ≤ ε →
      (∀ a x, ‖B a x - A a x‖ ≤ r) →
      (∀ a x, ‖vectorField P π B a x - vectorField P π A a x‖ ≤ ε) →
      |perturbedChernSimons P π B - perturbedChernSimons P π A -
        -(1 / (2 * Real.pi ^ 2)) * l2Inner e (B - A) (vectorField P π A)| ≤ K * (ε + r) * r := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨G, hG0, hG⟩ := exists_norm_gradient_sub_le_sup P
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set c := 1 / (2 * Real.pi ^ 2)
  set m := (Manifold.frameVolume e.toFun).real univ
  have hc : 0 ≤ c := by positivity
  have hm : 0 ≤ m := measureReal_nonneg
  refine ⟨c * (3 * (2 + 2 * (G * P.norm π)) * m), by positivity,
    fun A B r ε hA hB hr hr1 hε hBA hV => ?_⟩
  rcases hr.eq_or_lt with rfl | hr0
  · obtain rfl : B = A := funext fun a => funext fun x =>
      sub_eq_zero.1 (norm_le_zero_iff.1 (hBA a x))
    simp [l2Inner]
  obtain ⟨b, hb, rfl⟩ : ∃ b, IsConnection b ∧ B = A + b :=
    ⟨B + (-1 : ℝ) • A, hB.add (hA.smul _), by funext a x; simp⟩
  simp only [Pi.add_apply, add_sub_cancel_left] at hBA ⊢
  have hp : IsSmoothPath fun s : ℝ => A + s • b := fun a => by
    show ContMDiff _ _ _ fun p : ℝ × M => A a p.2 + p.1 • b a p.2
    exact ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hv : ∀ s, formVelocity (fun s : ℝ => A + s • b) s = b := fun s => by
    funext a x
    exact (((hasDerivAt_id s).smul_const (b a x)).const_add (A a x)).deriv.trans (one_smul ℝ _)
  have hsymm : ∀ u v : Form M, l2Inner e u v = l2Inner e v u := fun u v => by
    simp only [l2Inner, real_inner_comm]
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖-c * l2Inner e (vectorField P π (A + s • b)) (formVelocity (fun s : ℝ => A + s • b) s) -
        -c * l2Inner e b (vectorField P π A) * 1‖ ≤
        c * (3 * (2 + 2 * (G * P.norm π)) * m) * (ε + r) * r := fun s hs => by
    have hAs : IsConnection (A + s • b) := hA.add (hb.smul s)
    have hdiff : ∀ a x, ‖vectorField P π (A + s • b) a x - vectorField P π A a x‖ ≤
        (2 + 2 * (G * P.norm π)) * (ε + r) := fun a x => by
      have g1 := hG π A b r hA hb hr0 hBA a x
      have g2 := hG π A (s • b) r hA (hb.smul s) hr0 (fun j y => by
        rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hBA j y)) a x
      have hbr : ‖(s ^ 2 - s) • ⁅b (a + 1) x, b (a + 2) x⁆‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by nlinarith [hs.1, hs.2])]
        refine (mul_le_mul (show s - s ^ 2 ≤ 1 / 4 by nlinarith [sq_nonneg (2 * s - 1)])
          ((norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul (hBA _ x) (hBA _ x) (norm_nonneg _) hr) zero_le_two))
          (norm_nonneg _) (by norm_num)).trans ?_
        nlinarith
      have hid : vectorField P π (A + s • b) a x - vectorField P π A a x =
          s • (vectorField P π (A + b) a x - vectorField P π A a x) +
            (-s) • (P.gradient π (A + b) a x - P.gradient π A a x) +
            (s ^ 2 - s) • ⁅b (a + 1) x, b (a + 2) x⁆ +
            (P.gradient π (A + s • b) a x - P.gradient π A a x) := by
        simp only [vectorField, Pi.add_apply, starCurvature_segment hA hb]
        module
      rw [hid]
      refine (norm_add_le _ _).trans ((add_le_add (norm_add₃_le.trans
        (add_le_add (add_le_add ?_ ?_) hbr)) g2).trans
        (show ε + G * P.norm π * r + r + G * P.norm π * r ≤ _ by
          nlinarith [mul_nonneg (mul_nonneg hG0 hn) hε, hε, hr]))
      · rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hV a x)
      · rw [norm_smul, norm_neg, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans g1
    rw [hv, mul_one, hsymm b, ← mul_sub, norm_mul, norm_neg, Real.norm_of_nonneg hc,
      Real.norm_eq_abs]
    have hint : ∀ {u : Form M}, IsConnection u →
        Integrable (fun x => ∑ a, ⟪u a x, b a x⟫) (Manifold.frameVolume e.toFun) := fun hu =>
      integrable_inner_forms e (fun a => (hu a).1.continuous) (fun a => (hb a).1.continuous)
    have hsub : l2Inner e (vectorField P π (A + s • b)) b - l2Inner e (vectorField P π A) b =
        l2Inner e (fun a x => vectorField P π (A + s • b) a x - vectorField P π A a x) b := by
      simp only [l2Inner, inner_sub_left, Finset.sum_sub_distrib]
      exact (integral_sub (hint (isConnection_vectorField P π hAs))
        (hint (isConnection_vectorField P π hA))).symm
    rw [hsub, mul_assoc c, mul_assoc c]
    refine mul_le_mul_of_nonneg_left ((abs_l2Inner_le (by positivity) hdiff hBA).trans_eq ?_) hc
    ring
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => ((hasDerivAt_perturbedChernSimons P π hp (fun s => hA.add (hb.smul s)) s).sub
      ((hasDerivAt_id s).const_mul (-c * l2Inner e b (vectorField P π A)))).hasDerivWithinAt)
    hbound (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [Real.norm_eq_abs, one_smul, zero_smul, add_zero, sub_zero, id_eq, mul_one, mul_zero,
    abs_one, Pi.sub_apply] at h
  refine (le_of_eq (congrArg abs ?_)).trans h
  ring

variable {P π} {y : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {r₀ : ℝ} {k : PairPath M}
  (hflow : ∀ᶠ r in 𝓝 r₀, ∃ α β, InstantonFloer.Closed.IsFlowLine P π α β (pathForm (y r)))
  (hvel : ∀ t, ∀ ε > 0, ∀ᶠ q in 𝓝 ((r₀, t) : ℝ × ℝ), ∀ a x,
    ‖vectorField P π (pathForm (y q.1) q.2) a x - vectorField P π (pathForm (y r₀) t) a x‖ ≤ ε)
  (hlip : ∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 r₀, ∀ t ∈ Icc (-K) K, ∀ a x,
    ‖pathForm (y r) t a x - pathForm (y r₀) t a x‖ ≤ L * |r - r₀|)
  (hread : ∀ t h, IsConnection h →
    (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv e (pathForm (y r₀) t) ψ) h = 0) →
    HasDerivAt (fun r => l2Inner e (pathForm (y r) t) h) (l2Inner e (k t).2 h) r₀)

include hflow in
/-- The time derivative of a product along a flow line of the family. -/
theorem eventually_hasDerivAt_product {h : Form M} (hh : IsConnection h) (t : ℝ) :
    ∀ᶠ q in 𝓝 ((r₀, t) : ℝ × ℝ), HasDerivAt (fun s => l2Inner e (pathForm (y q.1) s) h)
      (l2Inner e (vectorField P π (pathForm (y q.1) q.2)) h) q.2 := by
  filter_upwards [(continuous_fst.tendsto ((r₀, t) : ℝ × ℝ)).eventually hflow]
    with q ⟨α, β, hq⟩
  have hw : IsSmoothPath fun _ : ℝ => h := fun i => (hh i).1.comp contMDiff_snd
  have hd := hasDerivAt_l2Inner e hq.2.1 hw q.2
  refine hd.congr_deriv ?_
  rw [show formVelocity (pathForm (y q.1)) q.2 = _ from formVelocity_of_isFlowLine hq q.2]
  simp [formVelocity, l2Inner]

omit [T2Space M] in
include hvel in
/-- Products with the vector field are continuous at the parameter. -/
theorem continuousAt_product_vectorField {h : Form M} (hh : IsConnection h)
    (hY : ∀ t, IsConnection (pathForm (y r₀) t))
    (hY' : ∀ᶠ r in 𝓝 r₀, ∀ t, IsConnection (pathForm (y r) t)) (t : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => l2Inner e (vectorField P π (pathForm (y q.1) q.2)) h)
      (r₀, t) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  choose C hC using fun a : Fin 3 =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hh a).1.continuous.continuousOn
  set H := ∑ a, |C a|
  have hH : ∀ a x, ‖h a x‖ ≤ H := fun a x => ((hC a x (mem_univ x)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun a => |C a|) (fun i _ => abs_nonneg _) (Finset.mem_univ a))
  set m := (Manifold.frameVolume e.toFun).real univ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / (2 * (3 * H * m + 1)) := by
    have : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 ≤ m := measureReal_nonneg
    positivity
  filter_upwards [hvel t _ hε', (continuous_fst.tendsto ((r₀, t) : ℝ × ℝ)).eventually hY']
    with q hq hqY
  have hint : ∀ {u : Form M}, IsConnection u →
      Integrable (fun x => ∑ a, ⟪u a x, h a x⟫) (Manifold.frameVolume e.toFun) := fun hu =>
    integrable_inner_forms e (fun a => (hu a).1.continuous) (fun a => (hh a).1.continuous)
  have hsub : l2Inner e (vectorField P π (pathForm (y q.1) q.2)) h -
      l2Inner e (vectorField P π (pathForm (y r₀) t)) h = l2Inner e (fun a x =>
      vectorField P π (pathForm (y q.1) q.2) a x - vectorField P π (pathForm (y r₀) t) a x) h := by
    simp only [l2Inner, inner_sub_left, Finset.sum_sub_distrib]
    exact (integral_sub (hint (isConnection_vectorField P π (hqY _)))
      (hint (isConnection_vectorField P π (hY t)))).symm
  rw [Real.dist_eq, hsub]
  refine (abs_l2Inner_le hε'.le hq hH).trans_lt ?_
  have h1 : ε / (2 * (3 * H * m + 1)) * (2 * (3 * H * m + 1)) = ε :=
    div_mul_cancel₀ ε (by intro h0; rw [h0, div_zero] at hε'; exact lt_irrefl _ hε')
  nlinarith

include hflow hvel hlip hread in
/-- **The derivative of the functional in the parameter** at a fixed time. -/
theorem hasDerivAt_perturbedChernSimons_parameter (t₀ : ℝ) :
    HasDerivAt (fun r => perturbedChernSimons P π (pathForm (y r) t₀))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (k t₀).2 (vectorField P π (pathForm (y r₀) t₀)))
      r₀ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨α₀, β₀, h0⟩ := hflow.self_of_nhds
  have hY := h0.1
  have hY' : ∀ᶠ r in 𝓝 r₀, ∀ t, IsConnection (pathForm (y r) t) :=
    hflow.mono fun r ⟨_, _, h⟩ => h.1
  set V₀ := vectorField P π (pathForm (y r₀) t₀)
  have hV₀ : IsConnection V₀ := isConnection_vectorField P π (hY _)
  set c := 1 / (2 * Real.pi ^ 2)
  have horth : ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv e (pathForm (y r₀) t₀) ψ) V₀ = 0 := fun ψ hψ =>
    l2Inner_covDeriv_eq_zero e (hY _) hV₀ (covAdjoint_eq_zero_of_forall_l2Inner (hY _) hV₀
      fun _ hξ hre => l2Inner_vectorField_covDeriv P π (hY _) hξ hre) hψ
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_expansion P π
  obtain ⟨L, hL⟩ := hlip |t₀|
  refine hasDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  set ε₁ := ε / (4 * (K * (|L| + 1) ^ 2 + 1))
  have hε₁ : 0 < ε₁ := by positivity
  have h1 := Asymptotics.isLittleO_iff.1
    (hasDerivAt_iff_isLittleO.1 (hread _ V₀ hV₀ horth)) (show 0 < ε / (2 * (|c| + 1)) by positivity)
  have hv := ((Continuous.prodMk_left t₀).tendsto r₀).eventually (hvel t₀ ε₁ hε₁)
  have hsmall : ∀ᶠ r in 𝓝 r₀, (|L| + 1) * |r - r₀| ≤ 1 ∧ |r - r₀| ≤ ε₁ := by
    have hl : Tendsto (fun r => |r - r₀|) (𝓝 r₀) (𝓝 0) :=
      (continuous_id.sub continuous_const).abs.tendsto' r₀ 0 (by simp)
    exact ((hl.const_mul (|L| + 1)).eventually
      (eventually_le_nhds (by simp))).and (hl.eventually (eventually_le_nhds hε₁))
  filter_upwards [h1, hv, hL, hsmall, hY'] with r h1 hv hLr ⟨hr1, hr2⟩ hrY
  have hexp := hK _ _ ((|L| + 1) * |r - r₀|) ε₁ (hY t₀) (hrY t₀) (by positivity) hr1
    hε₁.le (fun a x => (hLr t₀ ⟨neg_abs_le _, le_abs_self _⟩ a x).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (abs_nonneg _))) hv
  have hlin : l2Inner e (pathForm (y r) t₀ - pathForm (y r₀) t₀) V₀ =
      l2Inner e (pathForm (y r) t₀) V₀ - l2Inner e (pathForm (y r₀) t₀) V₀ :=
    (l2Inner_pathForm_sub (e := e) (y r) (y r₀) t₀ fun i => (hV₀ i).1.continuous).symm
  rw [hlin] at hexp
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1 ⊢
  set D := l2Inner e (pathForm (y r) t₀) V₀ - l2Inner e (pathForm (y r₀) t₀) V₀
  have h2 : |-c * (D - (r - r₀) * l2Inner e (k t₀).2 V₀)| ≤ ε / 2 * |r - r₀| := by
    rw [abs_mul, abs_neg]
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg c]
  have h3 : K * (ε₁ + (|L| + 1) * |r - r₀|) * ((|L| + 1) * |r - r₀|) ≤ ε / 2 * |r - r₀| := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h4 : ε₁ * (2 * (K * (|L| + 1) ^ 2 + 1)) = ε / 2 := by
      simp only [ε₁]
      field_simp
      ring
    have h5 : (|L| + 1) * |r - r₀| ≤ (|L| + 1) * ε₁ :=
      mul_le_mul_of_nonneg_left hr2 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg hK0 (by positivity : 0 ≤ |L| + 1)),
      mul_nonneg (mul_nonneg hK0 hε₁.le) (mul_nonneg (abs_nonneg L) (by positivity : 0 ≤ |L| + 1)),
      hε₁]
  calc |perturbedChernSimons P π (pathForm (y r) t₀) -
        perturbedChernSimons P π (pathForm (y r₀) t₀) -
        (r - r₀) * (-c * l2Inner e (k t₀).2 V₀)|
      = |(perturbedChernSimons P π (pathForm (y r) t₀) -
            perturbedChernSimons P π (pathForm (y r₀) t₀) - -c * D) +
          -c * (D - (r - r₀) * l2Inner e (k t₀).2 V₀)| := by ring_nf
    _ ≤ ε / 2 * |r - r₀| + ε / 2 * |r - r₀| :=
        (abs_add_le _ _).trans (add_le_add (hexp.trans h3) h2)
    _ = ε * |r - r₀| := by ring

omit [T2Space M] in
include hflow hvel in
/-- The square of the vector field is continuous at the parameter. -/
theorem continuousAt_square_vectorField (t₀ : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => l2Inner e (vectorField P π (pathForm (y q.1) q.2))
      (vectorField P π (pathForm (y q.1) q.2))) (r₀, t₀) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨α₀, β₀, h0⟩ := hflow.self_of_nhds
  have hY := h0.1
  have hY' : ∀ᶠ r in 𝓝 r₀, ∀ t, IsConnection (pathForm (y r) t) :=
    hflow.mono fun r ⟨_, _, h⟩ => h.1
  set V₀ := vectorField P π (pathForm (y r₀) t₀)
  have hV₀ : IsConnection V₀ := isConnection_vectorField P π (hY _)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, ∀ a x, ‖V₀ a x‖ ≤ W := by
    choose C hC using fun a : Fin 3 =>
      (isCompact_univ (X := M)).exists_bound_of_continuousOn (hV₀ a).1.continuous.continuousOn
    exact ⟨∑ a, |C a|, fun a x => ((hC a x (mem_univ x)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |C a|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ a))⟩
  have hc1 := continuousAt_product_vectorField hvel hV₀ hY hY' t₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set m := (Manifold.frameVolume e.toFun).real univ
  set ε₁ := min 1 (ε / (2 * (3 * (|W| + 1) * m + 1)))
  have hm : 0 ≤ m := measureReal_nonneg
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  filter_upwards [hvel _ ε₁ hε₁, Metric.tendsto_nhds.1 hc1 (ε / 2) (half_pos hε),
    (continuous_fst.tendsto ((r₀, t₀) : ℝ × ℝ)).eventually hY'] with q hq hq' hqY
  set Vq := vectorField P π (pathForm (y q.1) q.2)
  have hVq : IsConnection Vq := isConnection_vectorField P π (hqY _)
  have hint : ∀ {u : Form M}, IsConnection u →
      Integrable (fun x => ∑ a, ⟪Vq a x, u a x⟫) (Manifold.frameVolume e.toFun) := fun hu =>
    integrable_inner_forms e (fun a => (hVq a).1.continuous) (fun a => (hu a).1.continuous)
  have hsub : l2Inner e Vq Vq - l2Inner e Vq V₀ =
      l2Inner e Vq (fun a x => Vq a x - V₀ a x) := by
    simp only [l2Inner, inner_sub_right, Finset.sum_sub_distrib]
    exact (integral_sub (hint hVq) (hint hV₀)).symm
  have hb : |l2Inner e Vq Vq - l2Inner e Vq V₀| ≤ 3 * (|W| + 1) * ε₁ * m := by
    rw [hsub]
    exact abs_l2Inner_le (by positivity) (fun a x => (norm_le_norm_add_norm_sub' _ (V₀ a x)).trans
      (add_le_add ((hW a x).trans (le_abs_self W)) ((hq a x).trans (min_le_left _ _)))) hq
  have h4 : ε₁ * (2 * (3 * (|W| + 1) * m + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [Real.dist_eq] at hq' ⊢
  calc |l2Inner e Vq Vq - l2Inner e V₀ V₀|
      = |(l2Inner e Vq Vq - l2Inner e Vq V₀) + (l2Inner e Vq V₀ - l2Inner e V₀ V₀)| := by
        ring_nf
    _ < ε := by
      have hb' : 3 * (|W| + 1) * ε₁ * m ≤ ε / 2 := by nlinarith [hε₁]
      have hq'' : |l2Inner e Vq V₀ - l2Inner e V₀ V₀| < ε / 2 := hq'
      linarith [abs_add_le (l2Inner e Vq Vq - l2Inner e Vq V₀)
        (l2Inner e Vq V₀ - l2Inner e V₀ V₀)]

include hflow hvel hread in
/-- **The products along a moved curve**, where the moving time is differentiable. -/
theorem hasDerivAt_moved_product {τ : ℝ → ℝ} {τ' : ℝ} (hτd : HasDerivAt τ τ' r₀) (t : ℝ)
    {h : Form M} (hh : IsConnection h) (ho : ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      l2Inner e (covDeriv e (pathForm (y r₀) (t + τ r₀)) ψ) h = 0) :
    HasDerivAt (fun r => l2Inner e (pathForm (timeTranslate (τ r) (y r)) t) h)
      (l2Inner e (k (t + τ r₀)).2 h +
        τ' * l2Inner e (vectorField P π (pathForm (y r₀) (t + τ r₀))) h) r₀ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨α₀, β₀, h0⟩ := hflow.self_of_nhds
  have hY := h0.1
  have hY' : ∀ᶠ r in 𝓝 r₀, ∀ t, IsConnection (pathForm (y r) t) :=
    hflow.mono fun r ⟨_, _, h⟩ => h.1
  have hg := hasFDerivAt_of_deriv_continuous_snd (p := (r₀, t + τ r₀))
    (f := fun q : ℝ × ℝ => l2Inner e (pathForm (y q.1) q.2) h) (hread _ h hh ho)
    (eventually_hasDerivAt_product hflow hh _)
    (continuousAt_product_vectorField hvel hh hY hY' _)
  have hcomp := hg.comp_hasDerivAt r₀ ((hasDerivAt_id r₀).prodMk (hτd.const_add t))
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
  · simp [mul_comm τ']
    rfl
  · rfl

omit [T2Space M] in
include hflow hvel hlip in
/-- **A moved curve is Lipschitz on bounded times**, where the moving time is differentiable. -/
theorem exists_eventually_norm_moved_sub_le {τ : ℝ → ℝ} {τ' : ℝ} (hτd : HasDerivAt τ τ' r₀)
    (K : ℝ) : ∃ L : ℝ, ∀ᶠ r in 𝓝 r₀, ∀ t ∈ Icc (-K) K, ∀ a x,
      ‖pathForm (timeTranslate (τ r) (y r)) t a x -
        pathForm (timeTranslate (τ r₀) (y r₀)) t a x‖ ≤ L * |r - r₀| := by
  obtain ⟨α₀, β₀, h0⟩ := hflow.self_of_nhds
  have hτ := hτd.continuousAt
  set K₁ := |K| + |τ r₀| + 1
  obtain ⟨L, hL⟩ := hlip K₁
  obtain ⟨W, hW⟩ : ∃ W : ℝ, ∀ᶠ r in 𝓝 r₀, ∀ u ∈ Icc (-K₁) K₁, ∀ a x,
      ‖vectorField P π (pathForm (y r) u) a x‖ ≤ W := by
    choose S hS using fun a => ((isCompact_Icc (a := -K₁) (b := K₁)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (continuous_vectorField_path P π h0.2.1 h0.1 a).continuousOn
    refine ⟨∑ a, |S a| + 1,
      (isCompact_Icc (a := -K₁) (b := K₁)).eventually_forall_of_forall_eventually
        (x₀ := r₀) fun u hu => ?_⟩
    filter_upwards [hvel u 1 one_pos] with z hz a x
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add
      (((hS a (u, x) ⟨hu, mem_univ x⟩).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun a => |S a|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)))
      (hz a x))
  have hτlip : ∀ᶠ r in 𝓝 r₀, |τ r - τ r₀| ≤ (|τ'| + 1) * |r - r₀| ∧ |τ r - τ r₀| ≤ 1 := by
    have h1 := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hτd) one_pos
    have h2 := Metric.tendsto_nhds.1 hτ 1 one_pos
    filter_upwards [h1, h2] with r hr hr2
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hr
    refine ⟨?_, by rw [← Real.dist_eq]; exact hr2.le⟩
    calc |τ r - τ r₀| = |(τ r - τ r₀ - (r - r₀) * τ') + (r - r₀) * τ'| := by ring_nf
      _ ≤ |r - r₀| + |r - r₀| * |τ'| :=
          (abs_add_le _ _).trans (add_le_add hr (abs_mul _ _).le)
      _ = (|τ'| + 1) * |r - r₀| := by ring
  refine ⟨|W| * (|τ'| + 1) + |L|, ?_⟩
  filter_upwards [hW, hL, hτlip, hflow] with r hWr hLr ⟨hτr, hτ1⟩ ⟨α', β', hr⟩ t ht a x
  have hin : ∀ u, |u - (t + τ r₀)| ≤ 1 → u ∈ Icc (-K₁) K₁ := fun u hu => by
    have := abs_le.1 hu
    constructor <;> linarith [ht.1, ht.2, le_abs_self K, neg_abs_le (τ r₀), le_abs_self (τ r₀)]
  have hmv := (convex_uIcc (t + τ r₀) (t + τ r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => pathForm (y r) u a x) (C := |W|)
    (fun u _ => ((hasDerivAt_formVelocity hr.2.1 u a x).congr_deriv
      (hr.2.2.1 u a x)).hasDerivWithinAt)
    (fun u hu => ((hWr u (hin u ((abs_sub_left_of_mem_uIcc hu).trans (by
      rw [add_sub_add_left_eq_sub]; exact hτ1)))) a x).trans (le_abs_self W))
    left_mem_uIcc right_mem_uIcc
  rw [add_sub_add_left_eq_sub, Real.norm_eq_abs] at hmv
  simp only [pathForm_timeTranslate]
  calc _ ≤ ‖pathForm (y r) (t + τ r) a x - pathForm (y r) (t + τ r₀) a x‖ +
        ‖pathForm (y r) (t + τ r₀) a x - pathForm (y r₀) (t + τ r₀) a x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |W| * ((|τ'| + 1) * |r - r₀|) + |L| * |r - r₀| :=
      add_le_add (hmv.trans (mul_le_mul_of_nonneg_left hτr (abs_nonneg W)))
        ((hLr _ (hin _ (by simp)) a x).trans
          (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)))
    _ = _ := by ring

include hflow hvel hlip hread in
/-- **The phases along a moved curve**, where the moving time is differentiable. -/
theorem hasDerivAt_moved_phase {τ : ℝ → ℝ} {τ' : ℝ} (hτd : HasDerivAt τ τ' r₀) {ρ : ℝ → ℝ}
    {R t : ℝ} {V : ℝ → Form M} (hρ : Continuous ρ) (hρs : ∀ s, R < |s| → ρ s = 0)
    (hV : ∀ i, Continuous fun p : ℝ × M => V p.1 i p.2)
    (horthV : ∀ s, |s| ≤ R → IsConnection (V (t + s)) ∧ ∀ ψ : M → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv e (pathForm (y r₀) (t + s + τ r₀)) ψ) (V (t + s)) = 0) :
    HasDerivAt (fun r => neckPhase e ρ 1 (fun _ => V) t (timeTranslate (τ r) (y r)))
      (-∫ s, ρ s * (l2Inner e (k (t + s + τ r₀)).2 (V (t + s)) +
        τ' * l2Inner e (vectorField P π (pathForm (y r₀) (t + s + τ r₀))) (V (t + s)))) r₀ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨α₀, β₀, h0⟩ := hflow.self_of_nhds
  have hY := h0.1
  have hY' : ∀ᶠ r in 𝓝 r₀, ∀ t, IsConnection (pathForm (y r) t) :=
    hflow.mono fun r ⟨_, _, h⟩ => h.1
  have hτ := hτd.continuousAt
  have hprod := hasDerivAt_moved_product hflow hvel hread hτd
  -- dominated differentiation on the window
  set g := fun (r s : ℝ) => l2Inner e (pathForm (timeTranslate (τ r) (y r)) (t + s)) (V (t + s))
  set q := fun s => l2Inner e (k (t + s + τ r₀)).2 (V (t + s)) +
    τ' * l2Inner e (vectorField P π (pathForm (y r₀) (t + s + τ r₀))) (V (t + s))
  obtain ⟨L, hL⟩ := exists_eventually_norm_moved_sub_le hflow hvel hlip hτd (|t| + |R|)
  obtain ⟨Hb, hHb⟩ : ∃ Hb : ℝ, ∀ s, |s| ≤ R → ∀ a x, ‖V (t + s) a x‖ ≤ Hb := by
    choose S hS using fun a => ((isCompact_Icc (a := t - |R|) (b := t + |R|)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn (hV a).continuousOn
    refine ⟨∑ a, |S a|, fun s hs a x => ((hS a (t + s, x) ⟨⟨?_, ?_⟩, mem_univ x⟩).trans
      (le_abs_self _)).trans (Finset.single_le_sum (f := fun a => |S a|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ a))⟩ <;> linarith [abs_le.1 (hs.trans (le_abs_self R))]
  set m := (Manifold.frameVolume e.toFun).real univ
  set D := 3 * |L| * |Hb| * m
  have hdom : ∀ᶠ r in 𝓝 r₀, ∀ s, |ρ s * (g r s - g r₀ s)| ≤ |ρ s| * D * |r - r₀| := by
    filter_upwards [hL] with r hLr s
    rcases le_or_gt |s| R with hs | hs
    swap
    · simp [hρs s hs]
    have hs' := abs_le.1 (hs.trans (le_abs_self R))
    have hF : ∀ a x, ‖pathForm (y r) (t + s + τ r) a x - pathForm (y r₀) (t + s + τ r₀) a x‖ ≤
        |L| * |r - r₀| := fun a x =>
      (hLr (t + s) (by constructor <;> linarith [neg_abs_le t, le_abs_self t]) a x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hint : ∀ r', Integrable (fun x => ∑ a, ⟪pathForm (y r') (t + s + τ r') a x, V (t + s) a x⟫)
        (Manifold.frameVolume e.toFun) := fun r' =>
      integrable_inner_forms e
        (fun a => continuous_form_slice (continuous_pathForm_apply (y r')) _ a)
        fun a => ((horthV s hs).1 a).1.continuous
    have hg : g r s - g r₀ s = l2Inner e (fun a x => pathForm (y r) (t + s + τ r) a x -
        pathForm (y r₀) (t + s + τ r₀) a x) (V (t + s)) := by
      simp only [g, pathForm_timeTranslate, l2Inner, inner_sub_left, Finset.sum_sub_distrib]
      exact (integral_sub (hint r) (hint r₀)).symm
    rw [hg]
    refine (abs_l2Inner_le (by positivity) hF (fun a x => (hHb s hs a x).trans
      (le_abs_self Hb))).trans_eq ?_
    ring
  have hgc : ∀ r, Continuous (g r) := fun r =>
    (continuous_l2Inner_family (u := fun s => pathForm (timeTranslate (τ r) (y r)) (t + s))
      (v := fun s => V (t + s))
      (fun a => (continuous_pathForm_apply (timeTranslate (τ r) (y r)) a).comp
        ((continuous_const.add continuous_fst).prodMk continuous_snd))
      (fun a => (hV a).comp ((continuous_const.add continuous_fst).prodMk continuous_snd)))
  have hρc : HasCompactSupport ρ :=
    HasCompactSupport.intro isCompact_Icc (K := Icc (-R) R)
      fun s hs => hρs s (lt_of_not_ge fun h => hs (abs_le.1 h))
  have hint : ∀ r, Integrable fun s => ρ s * g r s := fun r =>
    (hρ.mul (hgc r)).integrable_of_hasCompactSupport hρc.mul_right
  have hlim : Tendsto (slope (fun r => ∫ s, ρ s * g r s) r₀) (𝓝[≠] r₀)
      (𝓝 (∫ s, ρ s * q s)) := by
    have hsl : slope (fun r => ∫ s, ρ s * g r s) r₀ =
        fun r => ∫ s, (r - r₀)⁻¹ * (ρ s * g r s - ρ s * g r₀ s) := funext fun r => by
      rw [integral_const_mul, integral_sub (hint r) (hint r₀), slope_def_field]
      ring
    rw [hsl]
    refine tendsto_integral_filter_of_dominated_convergence (fun s => |ρ s| * D)
      (.of_forall fun r => (((hρ.mul (hgc r)).sub (hρ.mul (hgc r₀))).const_mul
        _).aestronglyMeasurable) ?_ ?_ (ae_of_all _ fun s => ?_)
    · filter_upwards [nhdsWithin_le_nhds hdom, self_mem_nhdsWithin] with r hr hne
      refine ae_of_all _ fun s => ?_
      have hne' : 0 < |r - r₀| := abs_pos.2 (sub_ne_zero.2 hne)
      rw [Real.norm_eq_abs, abs_mul, abs_inv, ← mul_sub, inv_mul_le_iff₀ hne']
      linarith [hr s]
    · exact ((hρ.abs).integrable_of_hasCompactSupport hρc.abs).mul_const D
    · rcases le_or_gt |s| R with hs | hs
      swap
      · simp [hρs s hs]
      have hd := hprod (t + s) (horthV s hs).1 (horthV s hs).2
      refine ((hasDerivAt_iff_tendsto_slope.1 hd).const_mul (ρ s)).congr fun r => ?_
      rw [slope_def_field]
      ring
  simp only [neckPhase, one_mul, neg_one_mul]
  exact (hasDerivAt_iff_tendsto_slope.2 hlim).neg

include hflow hvel hlip hread in
/-- **The time of the level is differentiable**, with the derivative which keeps the functional. -/
theorem exists_hasDerivAt_levelTime {α : Form M} {η : ℝ} {τ : ℝ → ℝ} (hτ : ContinuousAt τ r₀)
    (hlevel : ∀ᶠ r in 𝓝 r₀,
      perturbedChernSimons P π α - perturbedChernSimons P π (pathForm (y r) (τ r)) = η)
    (hmove : vectorField P π (pathForm (y r₀) (τ r₀)) ≠ 0) :
    ∃ τ' : ℝ, HasDerivAt τ τ' r₀ ∧
      (l2Inner e (k (τ r₀)).2 (vectorField P π (pathForm (y r₀) (τ r₀))) = 0 → τ' = 0) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨α₀, β₀, h0⟩ := hflow.self_of_nhds
  have hY := h0.1
  have hY' : ∀ᶠ r in 𝓝 r₀, ∀ t, IsConnection (pathForm (y r) t) :=
    hflow.mono fun r ⟨_, _, h⟩ => h.1
  set V₀ := vectorField P π (pathForm (y r₀) (τ r₀))
  have hV₀ : IsConnection V₀ := isConnection_vectorField P π (hY _)
  set c := 1 / (2 * Real.pi ^ 2)
  have hft : ∀ᶠ q in 𝓝 ((r₀, τ r₀) : ℝ × ℝ),
      HasDerivAt (fun s => perturbedChernSimons P π (pathForm (y q.1) s))
        (-c * l2Inner e (vectorField P π (pathForm (y q.1) q.2))
          (vectorField P π (pathForm (y q.1) q.2))) q.2 := by
    filter_upwards [(continuous_fst.tendsto ((r₀, τ r₀) : ℝ × ℝ)).eventually hflow]
      with q ⟨α', β', hq⟩
    rw [← formVelocity_of_isFlowLine hq q.2]
    exact hasDerivAt_perturbedChernSimons_of_flow hq q.2
  have hsq : ContinuousAt (fun q : ℝ × ℝ => -c * l2Inner e
      (vectorField P π (pathForm (y q.1) q.2)) (vectorField P π (pathForm (y q.1) q.2)))
      (r₀, τ r₀) :=
    (continuousAt_square_vectorField hflow hvel (τ r₀)).const_mul _
  have hpar := hasDerivAt_perturbedChernSimons_parameter hflow hvel hlip hread (τ r₀)
  have hF := hasFDerivAt_of_deriv_continuous_snd (p := (r₀, τ r₀))
    (f := fun q : ℝ × ℝ => perturbedChernSimons P π (pathForm (y q.1) q.2))
    (a := -c * l2Inner e (k (τ r₀)).2 V₀) hpar hft hsq
  have hV0ne : l2Inner e V₀ V₀ ≠ 0 := fun h =>
    hmove (eq_zero_of_l2Inner_self_eq_zero (e := e) (fun a => (hV₀ a).1.continuous) h)
  have hc0 : c ≠ 0 := by positivity
  have hlev : ∀ᶠ r in 𝓝 r₀, perturbedChernSimons P π (pathForm (y r) (τ r)) =
      perturbedChernSimons P π (pathForm (y r₀) (τ r₀)) :=
    hlevel.mono fun r hr => by linarith [hlevel.self_of_nhds]
  exact ⟨_, hasDerivAt_levelTime hF (mul_ne_zero (neg_ne_zero.2 hc0) hV0ne) hτ hlev,
    fun h0 => by rw [h0]; simp⟩

variable {d : OrientationData P π} {η : ℝ} {a c : IrreducibleCriticalClass P π}

/-- **The ends of a trajectory which has lost a positive amount differ.** -/
theorem rep_ne_gaugeTransform_of_lost (hη : 0 < η) {B : ℝ → Form M} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M)
    (hB : InstantonFloer.Closed.IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep c)) B)
    (hlost : perturbedChernSimons P π (d.rep a) - perturbedChernSimons P π (B 0) = η) :
    d.rep a ≠ gaugeTransform e g (d.rep c) := fun heq => by
  have hle : perturbedChernSimons P π (gaugeTransform e g (d.rep c)) ≤
      perturbedChernSimons P π (B 0) :=
    le_of_tendsto (tendsto_perturbedChernSimons_atTop hB
        (isConnection_gaugeTransform e hg (isConnection_rep d c)))
      (eventually_atTop.2 ⟨0, fun r hr => antitone_perturbedChernSimons hB hr⟩)
  rw [← heq] at hle
  linarith

/-- **A normalised trajectory moves at every time**: its ends differ. -/
theorem vectorField_ne_zero_of_mem_trajectoryModuli (hη : 0 < η) (x : trajectoryModuli d η a c)
    (t : ℝ) : vectorField P π (pathForm x.1 t) ≠ 0 := by
  obtain ⟨B, g, hg, hB, hlost, hFB⟩ := x.2
  rw [show pathForm x.1 = B from funext fun t => funext fun i => funext fun z => hFB t z i]
  rw [← formVelocity_of_isFlowLine hB.1 t]
  exact formVelocity_ne_zero_of_isFlowLine hB.1
    (rep_ne_gaugeTransform_of_lost hη hg hB.1 hlost) t

/-- **A positive tangent with the functional fixed at the time zero**: positive tangents stay
positive when multiples of the velocity are taken from them. -/
theorem exists_isPositiveTangent_normal (hη : 0 < η) (x : trajectoryModuli d η a c)
    {k : PairPath M} (hk : IsPositiveTangent d a c x.1 k) :
    ∃ k', IsPositiveTangent d a c x.1 k' ∧
      l2Inner e (k' 0).2 (vectorField P π (pathForm x.1 0)) = 0 := by
  have hne := vectorField_ne_zero_of_mem_trajectoryModuli hη x 0
  obtain ⟨B, g, hg, hB, hFB, hks, hkL, b, hbn, hbm, hbf, hbs, hbd⟩ := hk
  have hxB : pathForm x.1 = B := funext fun t => funext fun i => funext fun z => hFB t z i
  rw [hxB] at hne ⊢
  set V := vectorField P π (B 0)
  have hV : IsConnection V := isConnection_vectorField P π (hB.1 0)
  have hVV : l2Inner e V V ≠ 0 := fun h =>
    hne (eq_zero_of_l2Inner_self_eq_zero (e := e) (fun i => (hV i).1.continuous) h)
  set μ := l2Inner e (k 0).2 V / l2Inner e V V
  have hvs := velocity_mem_sections hB
  rw [← coe_sectionsSubmodule] at hks hvs
  have hmem : (-μ) • velocity B + k ∈ sectionsSubmodule e :=
    add_mem (Submodule.smul_mem _ _ hvs) hks
  refine ⟨(-μ) • velocity B + k, ⟨B, g, hg, hB, hFB, coe_sectionsSubmodule.subset hmem, ?_,
    b, hbn, hbm, hbf, hbs, ?_⟩, ?_⟩
  · have hlin := isLinearMap_pathOperator (P := P) (π := π) hB.1 (fun _ => 0)
      (sectionsSubmodule_le_smoothPaths (e := e))
    have h := hlin.map_add ((-μ) • ⟨_, hvs⟩) ⟨k, hks⟩
    rw [hlin.map_smul] at h
    simpa [pathOperator_hessian_zero, linearizedOperator_velocity hB, hkL] using h
  · have ho := fun {u : PairPath M} (hu : u ∈ sectionsSubmodule e) =>
      sectionsSubmodule_le_orientationSubmodule hu
    rw [hbf.2.2.2.1 _ (ho (Submodule.smul_mem _ _ hvs)) _ (ho hks),
      hbf.2.2.2.2.1 _ _ (ho hvs)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · have hkc : ∀ i, Continuous ((k 0).2 i) := fun i =>
      (contMDiff_slice (F := fun r z => (k r).2 i z) ((coe_sectionsSubmodule.subset hks).2.1 i)
        0).continuous
    rw [show (((-μ) • velocity B + k) 0).2 = (-μ) • (velocity B 0).2 + (1 : ℝ) • (k 0).2 by simp,
      show (velocity B 0).2 = V from formVelocity_of_isFlowLine hB 0,
      l2Inner_add_smul_left e (fun i => (hV i).1.continuous) hkc fun i => (hV i).1.continuous]
    simp only [μ]
    field_simp
    ring

/-- **The normalised curve.**  A raw curve of trajectories through a point of the moduli space,
with a tangent along which the functional at the time zero does not move, moves to a curve in the
moduli space with the same tangent at the point, in the products and in the phases, and Lipschitz
there on bounded times. -/
theorem exists_normalisedCurve (hη : 0 < η) (x : trajectoryModuli d η a c) {k : PairPath M}
    (hk0 : l2Inner e (k 0).2 (vectorField P π (pathForm x.1 0)) = 0)
    {Z : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} (hZ0 : Z 0 = x.1) {s : ℝ} (hs : 0 < s)
    (hZ : ContinuousOn Z (Icc (-s) s))
    (hindex : ∀ r ∈ Icc (-s) s, ∃ g ∈ gaugeGroup M,
      IsIndexTwoTrajectory P π (d.rep a) (gaugeTransform e g (d.rep c)) (pathForm (Z r)) ∧
        η < perturbedChernSimons P π (d.rep a) -
          perturbedChernSimons P π (gaugeTransform e g (d.rep c)))
    (hvel : ∀ ε > 0, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t i z,
      ‖vectorField P π (pathForm (Z r) t) i z - vectorField P π (pathForm x.1 t) i z‖ ≤ ε)
    (hlip : ∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-K) K, ∀ i z,
      ‖pathForm (Z r) t i z - pathForm x.1 t i z‖ ≤ L * |r|)
    (hread : ∀ t h, IsConnection h →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv e (pathForm x.1 t) ψ) h = 0) →
      HasDerivAt (fun r => l2Inner e (pathForm (Z r) t) h) (l2Inner e (k t).2 h) 0) :
    ∃ (G : ℝ → trajectoryModuli d η a c) (r₁ : ℝ), 0 < r₁ ∧
      ContinuousOn G (Icc (-r₁) r₁) ∧ G 0 = x ∧
      (∀ t h, IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv e (pathForm x.1 t) ψ) h = 0) →
        HasDerivAt (fun r => l2Inner e (pathForm (G r).1 t) h) (l2Inner e (k t).2 h) 0) ∧
      (∀ (ρ : ℝ → ℝ) (R t : ℝ) (V : ℝ → Form M), Continuous ρ → (∀ u, R < |u| → ρ u = 0) →
        (∀ i, Continuous fun p : ℝ × M => V p.1 i p.2) →
        (∀ u, |u| ≤ R → IsConnection (V (t + u)) ∧
          ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
            l2Inner e (covDeriv e (pathForm x.1 (t + u)) ψ) (V (t + u)) = 0) →
        HasDerivAt (fun r => neckPhase e ρ 1 (fun _ => V) t (G r).1)
          (-∫ u, ρ u * l2Inner e (k (t + u)).2 (V (t + u))) 0) ∧
      ∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-K) K, ∀ i z,
        ‖pathForm (G r).1 t i z - pathForm x.1 t i z‖ ≤ L * |r| := by
  obtain ⟨B, g₀, hg₀, hB, hlost, hFB⟩ := x.2
  have hxB : pathForm x.1 = B := funext fun t => funext fun i => funext fun z => hFB t z i
  -- a smaller interval on which the vector fields are near that of the point
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.1 (hvel 1 one_pos)
  set r₁ := min s (δ / 2)
  have hr₁ : 0 < r₁ := lt_min hs (half_pos hδ)
  have hsub : Icc (-r₁) r₁ ⊆ Icc (-s) s :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hI : Icc (-r₁) r₁ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.2 hr₁) hr₁
  choose! g hg hZi hdrop using hindex
  obtain ⟨τ, hτc, hmoved, hiff⟩ := exists_continuousOn_time_lostDrop
    (β := fun r => gaugeTransform e (g r) (d.rep c)) hη (hZ.mono hsub) (isConnection_rep d a)
    (fun r hr => isConnection_gaugeTransform e (hg r (hsub hr)) (isConnection_rep d c))
    (fun r hr => (hZi r (hsub hr)).1) (fun r hr => hdrop r (hsub hr)) fun r₀ _ t => by
      choose S hS using fun i => isCompact_univ.exists_bound_of_continuousOn
        ((isConnection_vectorField P π
          (isConnection_pathForm_of_mem_trajectoryModuli d _ x.2 t)) i).1.continuous.continuousOn
      refine ⟨∑ i, |S i| + 1, eventually_of_mem self_mem_nhdsWithin fun r hr i z => ?_⟩
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add
        (((hS i z (mem_univ z)).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun i => |S i|) (fun j _ => abs_nonneg _)
            (Finset.mem_univ i)))
        (hnear r (Metric.mem_ball.2 (by
          rw [Real.dist_eq, sub_zero]
          exact (abs_le.2 hr).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)))) t i z))
  have hmem : ∀ r ∈ Icc (-r₁) r₁, timeTranslate (τ r) (Z r) ∈ trajectoryModuli d η a c :=
    fun r hr => ⟨fun t => pathForm (Z r) (t + τ r), g r, hg r (hsub hr),
      isIndexTwoTrajectory_translate (hZi r (hsub hr)) (isConnection_rep d a)
        (isConnection_gaugeTransform e (hg r (hsub hr)) (isConnection_rep d c)) _,
      by simpa using (hiff r hr (τ r)).2 rfl, fun _ _ _ => rfl⟩
  set G : ℝ → trajectoryModuli d η a c := fun r =>
    if hr : r ∈ Icc (-r₁) r₁ then ⟨_, hmem r hr⟩ else x
  have hGeq : ∀ r ∈ Icc (-r₁) r₁, (G r).1 = timeTranslate (τ r) (Z r) := fun r hr => by
    simp only [G, dif_pos hr]
  have h00 : (0 : ℝ) ∈ Icc (-r₁) r₁ := mem_of_mem_nhds hI
  have hτ0 : τ 0 = 0 := ((hiff 0 h00 0).1 (by rw [hZ0, hxB]; exact hlost)).symm
  have hmove := vectorField_ne_zero_of_mem_trajectoryModuli hη x 0
  have hflow : ∀ᶠ r in 𝓝 (0 : ℝ), ∃ α β,
      InstantonFloer.Closed.IsFlowLine P π α β (pathForm (Z r)) :=
    eventually_of_mem hI fun r hr => ⟨_, _, (hZi r (hsub hr)).1⟩
  have hvel' : ∀ t, ∀ ε > 0, ∀ᶠ q in 𝓝 ((0, t) : ℝ × ℝ), ∀ i z,
      ‖vectorField P π (pathForm (Z q.1) q.2) i z -
        vectorField P π (pathForm (Z 0) t) i z‖ ≤ ε := fun t ε hε => by
    have hc : ∀ᶠ u in 𝓝 t, ∀ z ∈ (univ : Set M), ∀ i,
        ‖vectorField P π (B u) i z - vectorField P π (B t) i z‖ ≤ ε / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
        Filter.eventually_all.2 fun i => ?_
      have hv := continuous_vectorField_path P π hB.1.2.1 hB.1.1 i
      have hd : Continuous fun p : ℝ × M =>
          ‖vectorField P π (B p.1) i p.2 - vectorField P π (B t) i p.2‖ :=
        (hv.sub (hv.comp (continuous_const.prodMk continuous_snd))).norm
      exact (hd.tendsto (t, z)).eventually (eventually_le_nhds (by simpa using half_pos hε))
    filter_upwards [(continuous_fst.tendsto ((0, t) : ℝ × ℝ)).eventually (hvel _ (half_pos hε)),
      (continuous_snd.tendsto ((0, t) : ℝ × ℝ)).eventually hc] with q h1 h2 i z
    rw [hZ0]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (vectorField P π (pathForm x.1 q.2) i z) _).trans ?_
    have h2' := h2 z (mem_univ z) i
    rw [← hxB] at h2'
    linarith [h1 q.2 i z]
  have hlip' : ∀ K, ∃ L : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-K) K, ∀ i z,
      ‖pathForm (Z r) t i z - pathForm (Z 0) t i z‖ ≤ L * |r - 0| := by
    simpa [hZ0] using hlip
  rw [← hZ0] at hread hk0 hmove
  obtain ⟨τ', hτd, hτ'⟩ := exists_hasDerivAt_levelTime (α := d.rep a) (η := η) hflow hvel' hlip'
    hread (hτc.continuousAt hI) (eventually_of_mem hI fun r hr => (hiff r hr (τ r)).2 rfl)
    (by rwa [hτ0])
  obtain rfl := hτ' (by rwa [hτ0])
  have hG : ∀ᶠ r in 𝓝 (0 : ℝ), (G r).1 = timeTranslate (τ r) (Z r) := eventually_of_mem hI hGeq
  have hG0 : G 0 = x := Subtype.ext <| (hGeq 0 h00).trans <| by
    ext p : 1
    simp [timeTranslate, hτ0, hZ0]
  refine ⟨G, r₁, hr₁, ?_, hG0, fun t h hh ho => ?_, fun ρ R t V hρ hρs hV hVo => ?_, fun K => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2
      (((continuousOn_iff_continuous_domRestrict.1 hmoved).subtype_mk
        fun r => hmem r.1 r.2).congr fun r => ?_)
    simp only [G, Set.domRestrict_apply]
    rw [dif_pos r.2]
  · have h1 := hasDerivAt_moved_product hflow hvel' hread hτd t hh
      (fun ψ hψ => by simpa [hτ0, hZ0] using ho ψ hψ)
    simp only [hτ0, add_zero, zero_mul] at h1
    exact h1.congr_of_eventuallyEq (hG.mono fun r hr => by simp only [hr])
  · have h1 := hasDerivAt_moved_phase hflow hvel' hlip' hread hτd hρ hρs hV
      (fun u hu => ⟨(hVo u hu).1, fun ψ hψ => by simpa [hτ0, hZ0] using (hVo u hu).2 ψ hψ⟩)
    simp only [hτ0, add_zero, zero_mul] at h1
    exact h1.congr_of_eventuallyEq (hG.mono fun r hr => by simp only [hr])
  · obtain ⟨L, hL⟩ := exists_eventually_norm_moved_sub_le hflow hvel' hlip' hτd K
    refine ⟨L, ?_⟩
    filter_upwards [hL, hG] with r hr hGr t ht i z
    simpa [hGr, hτ0, hZ0] using hr t ht i z

end FarTopology.InstantonClosed

end
