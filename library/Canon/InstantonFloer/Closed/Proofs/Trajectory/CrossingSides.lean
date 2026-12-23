/-
The maps that glue the velocities of the two sides of a time.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingGauge
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingGlue
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingLimit

/-!
# The gluing maps

Conjugations by gauge transformations that converge in square mean have an isometric limit on the
completion of the fields with a bounded defect of commutation with an extended Hessian.  Along a
solution the limit carries the second velocity, tested on a smooth field, near the limit of the
Hessians at the transforms paired with the image of the velocity.

## Main results

* `FarTopology.InstantonClosed.IsGaugeLimit.exists_sideMap`: the map and its defect.
* `FarTopology.InstantonClosed.IsGaugeLimit.inner_sideMap_formField`: its coefficients.
* `FarTopology.InstantonClosed.exists_hessian_limit`: the limit of Hessians along a fixed field.
* `FarTopology.InstantonClosed.IsGaugeLimit.eventually_abs_inner_velocity_deriv_sub_le`: the
  second velocity near the time.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

namespace IsGaugeLimit

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]}

/-- The conjugation by one of the approximating gauge transformations. -/
def conjMap (hg : IsGaugeLimit e g φ η) (k : ℕ) : End ℝ (PairFields e) :=
  mulEndField e.isFrame (conjEndField (g k)) (contMDiff_conjEndField (hg.mem_gaugeGroup k).1)

/-- A map is the limit of the conjugations. -/
def HasLimitMap (hg : IsGaugeLimit e g φ η)
    (G : PairFields e →L[ℝ] Completion (PairFields e)) : Prop :=
  ∀ z, Tendsto (fun k => (hg.conjMap k z : Completion (PairFields e))) atTop (𝓝 (G z))

variable {B : Form M} {hB : IsConnection B} {ι : Type*}
  {b : HilbertBasis ι ℝ (Completion (PairFields e))} {ek : ι → PairFields e} {lam : ι → ℝ}
  (hek : ∀ k, (ek k : Completion (PairFields e)) = b k)
  (heig : ∀ k, extendedHessianEnd hB (ek k) = lam k • ek k) (hg : IsGaugeLimit e g φ η)

include hek heig in
/-- **The gluing map**: an isometry with a bounded defect of commutation. -/
theorem exists_sideMap : ∃ G : PairFields e →L[ℝ] Completion (PairFields e),
    hg.HasLimitMap G ∧ (∀ z, ‖G z‖ = ‖z‖) ∧ ∃ K : PairFields e →L[ℝ] Completion (PairFields e),
      ∀ k z, ⟪b k, K z⟫ = crossingDefect b lam (extendedHessianEnd hB) G k z := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hB
  have hgm := hg.mem_gaugeGroup
  have h1 : ∀ k x, ‖conjEndField (g k) x‖ ≤ 1 := fun k x => norm_conjPairValue_le ((hgm k).2 x)
  obtain ⟨G, hG, -, hGiso⟩ := exists_limit_multiplication e.isFrame
    (fun k => contMDiff_conjEndField (hgm k).1) h1
    fun ε hε => hg.exists_meanNorm_conjEndField_sub_lt hε
  refine ⟨G, hG, hGiso fun k x p => norm_conjPairValue ((hgm k).2 x) p, ?_⟩
  obtain ⟨θ, Λ, hΛ, hθc, hθb, hθ⟩ := hg.exists_frameDeriv_conjEndField_limit
  obtain ⟨C, hC, hCb⟩ := exists_meanNorm_commutator_le e.isFrame (σ := imaginarySymbol) hY
  set T := extendedHessianEnd (e := e) hB
  let L : ι → PairFields e →ₗ[ℝ] ℝ := fun k =>
    lam k • ((innerSL ℝ (b k)).toLinearMap ∘ₗ G.toLinearMap) -
      (innerSL ℝ (b k)).toLinearMap ∘ₗ G.toLinearMap ∘ₗ T
  refine exists_clm_of_sum_sq_le b L (C := C * (1 + Λ)) fun F z => ?_
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn z.contMDiff.continuous.continuousOn
  have hlim : Tendsto (fun m => ∑ k ∈ F,
      ⟪b k, ((T (hg.conjMap m z) - hg.conjMap m (T z) :) : Completion (PairFields e))⟫ ^ 2) atTop
      (𝓝 (∑ k ∈ F, L k z ^ 2)) := by
    refine tendsto_finsetSum F fun k _ => Tendsto.pow ?_ 2
    have h := ((tendsto_const_nhds (x := b k)).inner (hG z)).const_mul (lam k) |>.sub
      ((tendsto_const_nhds (x := b k)).inner (hG (T z)))
    refine h.congr fun m => ?_
    rw [Completion.coe_sub, inner_sub_right, ← hek, Completion.inner_coe, Completion.inner_coe,
      Completion.inner_coe, Completion.inner_coe, ← isSymmetric_extendedHessianEnd hB (ek k), heig,
      real_inner_smul_left]
    rfl
  refine le_of_tendsto_of_tendsto hlim
    (g := fun m => (C * ((1 + Λ) * meanNorm e.toFun ⇑z + |R| * ∑ i, meanNorm e.toFun
      (Manifold.frameDeriv e.toFun i (conjEndField (g m)) - θ i))) ^ 2) ?_
    (Eventually.of_forall fun m => ?_)
  · have h := (((tendsto_finsetSum Finset.univ fun i _ => hθ i).const_mul |R|).const_add
      ((1 + Λ) * meanNorm e.toFun ⇑z)).const_mul C |>.pow 2
    rw [FrameFields.norm_eq]
    simpa [mul_assoc] using h
  · refine (sum_sq_coeff_le (b := b) F _).trans ?_
    rw [Completion.norm_coe, FrameFields.norm_eq]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
    refine le_of_eq_of_le ?_ (hCb _ (contMDiff_conjEndField (hgm m).1)
      (fun i x p => imaginarySymbol_conjPairValue i _ p) (h1 m) θ Λ hΛ hθc hθb _ z.contMDiff |R|
      (abs_nonneg R) fun x => (hR x (mem_univ x)).trans (le_abs_self R))
    refine congrArg (meanNorm e.toFun) (funext fun x => ?_)
    rw [FrameFields.coe_sub, Pi.sub_apply, conjMap, mulEndField_apply, hD, hD]
    rfl

omit [T2Space M] in
/-- **The coefficients of the image of a form.** -/
theorem inner_sideMap_formField {G : PairFields e →L[ℝ] Completion (PairFields e)}
    (hG : hg.HasLimitMap G) (hpt : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (φ x))) {b' : Form M}
    (hb : IsConnection b') (z : PairFields e) :
    ⟪(z : Completion (PairFields e)), G (formField e b' hb)⟫ =
      l2Inner e (toPair z).2 fun a x => star (φ x) * b' a x * φ x := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := (z : Completion (PairFields e)))).inner
    (hG _)) ?_
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hz := (isSmoothPair_toPair z).2.2
  have heq : ∀ k, ⟪(z : Completion (PairFields e)),
      (hg.conjMap k (formField e b' hb) : Completion (PairFields e))⟫ =
      ∫ x, ∑ a, ⟪(toPair z).2 a x, star (g k x) * b' a x * g k x⟫
        ∂Manifold.frameVolume e.toFun := fun k => by
    rw [Completion.inner_coe, inner_eq_integral_pairInner, conjMap,
      toPair_mulEndField (hg.mem_gaugeGroup k).1,
      show toPair (formField e b' hb) = (0, b') from toPair_ofPair _ _]
    simp [pairInner]
  simp only [heq, l2Inner]
  refine tendsto_integral_of_dominated_convergence
    (fun x => ∑ a, ‖(toPair z).2 a x‖ * ‖b' a x‖) (fun k => ?_) ?_ (fun k => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · refine Continuous.aestronglyMeasurable (continuous_finsetSum _ fun a _ => ?_)
    exact (hz a).1.continuous.inner
      (((hg.mem_gaugeGroup k).1.continuous.star.mul (hb a).1.continuous).mul
        (hg.mem_gaugeGroup k).1.continuous)
  · exact integrable_of_continuous e.isFrame
      (continuous_finsetSum _ fun a _ => (hz a).1.continuous.norm.mul (hb a).1.continuous.norm)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_inner_le_norm _ _).trans_eq ?_
    simp [norm_mul, (hg.mem_gaugeGroup k).2 x]
  · exact tendsto_finsetSum _ fun a _ =>
      tendsto_const_nhds.inner (((hpt x).star.mul_const _).mul (hpt x))

end IsGaugeLimit

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- **The limit of the Hessians along a fixed field** at connections that tend in square mean to a
continuous form. -/
theorem exists_hessian_limit (z : PairFields e) {β : Form M} (hβ : ∀ a, Continuous (β a))
    (happrox : ∀ δ > 0, ∃ A' : Form M, IsConnection A' ∧
      ∫ x, ∑ a, ‖(A' - β) a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ δ) :
    ∃ h₀ : Completion (PairFields e), ∀ ε > 0, ∃ δ > 0,
      ∀ {A' : Form M} (hA' : IsConnection A'),
        ∫ x, ∑ a, ‖(A' - β) a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ δ →
          ‖(hessianEnd P π hA' z : Completion (PairFields e)) - h₀‖ ≤ ε := by
  set ν := Manifold.frameVolume e.toFun
  have htri : ∀ {A' A'' : Form M}, IsConnection A' → IsConnection A'' →
      ∫ x, ∑ a, ‖(A'' - A') a x‖ ^ 2 ∂ν ≤ 2 * (∫ x, ∑ a, ‖(A'' - β) a x‖ ^ 2 ∂ν) +
        2 * ∫ x, ∑ a, ‖(A' - β) a x‖ ^ 2 ∂ν := fun {A' A''} h' h'' => by
    have hi : ∀ {C : Form M}, IsConnection C →
        Integrable (fun x => ∑ a, ‖(C - β) a x‖ ^ 2) ν := fun hC =>
      integrable_form_sq fun a => (hC a).1.continuous.sub (hβ a)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi h'').const_mul 2) ((hi h').const_mul 2)]
    refine integral_mono (integrable_form_sq fun a => (h'' a).1.continuous.sub (h' a).1.continuous)
      (((hi h'').const_mul 2).add ((hi h').const_mul 2)) fun x => ?_
    simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← sub_sub_sub_cancel_right (A'' a x) (A' a x) (β a x)]
    nlinarith [norm_sub_le (A'' a x - β a x) (A' a x - β a x),
      norm_nonneg ((A'' a x - β a x) - (A' a x - β a x)),
      sq_nonneg (‖A'' a x - β a x‖ - ‖A' a x - β a x‖)]
  choose Bn hBn hBd using fun n : ℕ => happrox (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hclose : ∀ ε > 0, ∃ δ > 0, ∀ {A' A'' : Form M} (h' : IsConnection A')
      (h'' : IsConnection A''), ∫ x, ∑ a, ‖(A' - β) a x‖ ^ 2 ∂ν ≤ δ →
      ∫ x, ∑ a, ‖(A'' - β) a x‖ ^ 2 ∂ν ≤ δ →
        ‖hessianEnd P π h'' z - hessianEnd P π h' z‖ ≤ ε := fun ε hε => by
    obtain ⟨δ, hδ, hδ'⟩ := exists_hessian_l2_le P π z hε
    exact ⟨δ / 4, by positivity, fun {A' A''} h' h'' d' d'' =>
      hδ' h' h'' (by linarith [htri h' h''])⟩
  have hsmall : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∫ x, ∑ a, ‖(Bn n - β) a x‖ ^ 2 ∂ν ≤ δ := fun δ hδ =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hδ).mono
      fun n hn => (hBd n).trans hn
  obtain ⟨h₀, hh₀⟩ := cauchySeq_tendsto_of_complete (u := fun n =>
    (hessianEnd P π (hBn n) z : Completion (PairFields e))) (Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨δ, hδ, hδ'⟩ := hclose (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hsmall δ hδ)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe]
      exact (hδ' (hBn n) (hBn m) (hN n hn) (hN m hm)).trans_lt (half_lt_self hε))
  refine ⟨h₀, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := hclose ε hε
  refine ⟨δ, hδ, fun {A'} hA' hd => le_of_tendsto ((tendsto_const_nhds.sub hh₀).norm)
    ((hsmall δ hδ).mono fun n hn => ?_)⟩
  rw [← Completion.coe_sub, Completion.norm_coe]
  exact hδ' (hBn n) hA' hn hd

/-- The Hessian of the perturbed functional is symmetric. -/
theorem isSymmetric_hessianEnd {A : Form M} (hA : IsConnection A) :
    (hessianEnd P π hA).IsSymmetric :=
  (isSymmetric_extendedHessianEnd hA).add (isSymmetric_gradientDerivEnd P π hA)

variable {P π}

section Solution

variable {S : Set ℝ} (hS : IsOpen S) {A : ℝ → Form M}
  (hA : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => A p.1 i p.2)
    (S ×ˢ univ))
  (hA' : ∀ s ∈ S, IsConnection (A s))
  (hflow : ∀ s ∈ S, formVelocity A s = vectorField P π (A s))

include hS hA hA' hflow

/-- **The second velocity** is the Hessian at the connection along the velocity. -/
theorem velocityField_deriv_eq {t : ℝ} (ht : t ∈ S) :
    velocityField e (formVelocity A) t = hessianEnd P π (hA' t ht) (velocityField e A t) := by
  have h := velocityForce_eq hS hA hA' hflow (hA' t ht) ht
  have hzero : differenceField e (A t) A t = 0 := by
    have h0 : A t - A t = (0 : Form M) := sub_self _
    have hc : IsConnection (A t - A t) := by
      rw [h0]; exact fun a => ⟨contMDiff_const, fun _ => rfl⟩
    rw [differenceField, dif_pos hc]
    refine toPair_injective ?_
    rw [show toPair (formField e _ hc) = (0, A t - A t) from toPair_ofPair _ _, h0, map_zero]
    rfl
  rw [hzero, map_zero, LinearMap.zero_apply, zero_add, sub_eq_iff_eq_add'] at h
  rw [h, hessianEnd, LinearMap.add_apply]

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]}

/-- **The second velocity near the time**: its image, tested on a field `z`, is near the pairing of
the image of the velocity with the limit of the Hessians along `z`. -/
theorem IsGaugeLimit.eventually_abs_inner_velocity_deriv_sub_le (hg : IsGaugeLimit e g φ η)
    {G : PairFields e →L[ℝ] Completion (PairFields e)} (hG : hg.HasLimitMap G)
    {z : PairFields e} {β' β : Form M} (hβ' : ∀ a, Continuous (β' a))
    (hrel : limitTransform φ η β' = β) {h₀ : Completion (PairFields e)}
    (hh₀ : ∀ ε > 0, ∃ δ > 0, ∀ {A' : Form M} (hA' : IsConnection A'),
      ∫ x, ∑ a, ‖(A' - β) a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤ δ →
        ‖(hessianEnd P π hA' z : Completion (PairFields e)) - h₀‖ ≤ ε)
    {l : Filter ℝ} (hl : ∀ᶠ t in l, t ∈ S) {R : ℝ}
    (hR : ∀ᶠ t in l, ‖velocityField e A t‖ ≤ R)
    (hunif : ∀ a, TendstoUniformly (fun t => A t a) (β' a) l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, |⟪(z : Completion (PairFields e)), G (velocityField e (formVelocity A) t)⟫ -
      ⟪h₀, G (velocityField e A t)⟫| ≤ ε := by
  set ν := Manifold.frameVolume e.toFun
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨δ, hδ, hδ'⟩ := hh₀ (ε / (|R| + 1)) (by positivity)
  set d := Real.sqrt (δ / (4 * (3 * ν.real univ + 1)))
  have hd : 0 < d := by positivity
  choose W hW using fun a : Fin 3 =>
    (isCompact_univ (X := M)).exists_bound_of_continuousOn (hβ' a).continuousOn
  have hlc : ∀ {C : Form M}, (∀ a, Continuous (C a)) → ∀ a, Continuous (limitTransform φ η C a) :=
    fun hC a => ((hg.continuous.star.mul (hC a)).mul hg.continuous).add
      (hg.continuous.star.mul (hg.continuous_deriv a))
  filter_upwards [hl, hR, eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (hunif a) d hd]
    with t ht hRt hdt
  have hAc : ∀ a, Continuous (A t a) := fun a => (hA' t ht a).1.continuous
  have hlim2 : ∫ x, ∑ a, ‖(limitTransform φ η (A t) - β) a x‖ ^ 2 ∂ν ≤ δ / 4 := by
    refine le_trans (integral_mono (g := fun _ => 3 * d ^ 2) (integrable_form_sq fun a => ?_)
      (integrable_const _) fun x => ?_) ?_
    · rw [← hrel]; exact (hlc hAc a).sub (hlc hβ' a)
    · refine (Finset.sum_le_sum (g := fun _ => d ^ 2) fun a _ => ?_).trans_eq (by simp)
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [← hrel, show (limitTransform φ η (A t) - limitTransform φ η β') a x =
        star (φ x) * (A t a x - β' a x) * φ x by simp [limitTransform]; noncomm_ring]
      simp only [norm_mul, norm_star, hg.norm_eq_one x, one_mul, mul_one]
      rw [← dist_eq_norm, dist_comm]
      exact (hdt a x).le
    · rw [integral_const, smul_eq_mul, Real.sq_sqrt (by positivity)]
      rw [show ν.real univ * (3 * (δ / (4 * (3 * ν.real univ + 1)))) =
        δ * (3 * ν.real univ) / (4 * (3 * ν.real univ + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [measureReal_nonneg (μ := ν) (s := univ)]
  obtain ⟨R', hR'⟩ : ∃ R', ∀ a x, ‖A t a x‖ ≤ R' := by
    refine ⟨∑ a, (|W a| + d), fun a x => le_trans ?_
      (Finset.single_le_sum (f := fun a => |W a| + d) (fun a _ => by positivity)
        (Finset.mem_univ a))⟩
    have h1 : ‖A t a x - β' a x‖ ≤ d := by
      rw [← dist_eq_norm, dist_comm]
      exact (hdt a x).le
    show ‖A t a x‖ ≤ |W a| + d
    linarith [norm_le_norm_add_norm_sub' (A t a x) (β' a x), hW a x (mem_univ x), le_abs_self (W a)]
  have hev := hg.eventually_integral_sub_limitTransform_le R' (show 0 < δ / 4 by positivity)
  have hcoe : ∀ k, ⟪(z : Completion (PairFields e)),
      (hg.conjMap k (velocityField e (formVelocity A) t) : Completion (PairFields e))⟫ =
      ⟪(hessianEnd P π (isConnection_gaugeTransform e (hg.mem_gaugeGroup k) (hA' t ht)) z :
          Completion (PairFields e)),
        (hg.conjMap k (velocityField e A t) : Completion (PairFields e))⟫ := fun k => by
    rw [Completion.inner_coe, Completion.inner_coe, velocityField_deriv_eq hS hA hA' hflow ht,
      conjMap, mulEndField_hessianEnd P π (hg.mem_gaugeGroup k) (hA' t ht),
      ← isSymmetric_hessianEnd]
  refine le_of_tendsto ((tendsto_const_nhds.inner (hG _)).sub
    (tendsto_const_nhds.inner (hG _))).abs (hev.mono fun k hk => ?_)
  have hgk := hg.mem_gaugeGroup k
  have hgA := isConnection_gaugeTransform e hgk (hA' t ht)
  have hnear := hδ' hgA <| by
    refine le_trans (integral_mono (g := fun x =>
      2 * (∑ a, ‖(gaugeTransform e (g k) (A t) - limitTransform φ η (A t)) a x‖ ^ 2) +
        2 * ∑ a, ‖(limitTransform φ η (A t) - β) a x‖ ^ 2)
      (integrable_form_sq fun a => ?_) ?_ fun x => ?_) ?_
    · rw [← hrel]; exact (hgA a).1.continuous.sub (hlc hβ' a)
    · refine ((integrable_form_sq fun a => (hgA a).1.continuous.sub (hlc hAc a)).const_mul 2).add
        ((integrable_form_sq fun a => ?_).const_mul 2)
      rw [← hrel]; exact (hlc hAc a).sub (hlc hβ' a)
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      set u := (gaugeTransform e (g k) (A t) - limitTransform φ η (A t)) a x
      set w := (limitTransform φ η (A t) - β) a x
      rw [show (gaugeTransform e (g k) (A t) - β) a x = u + w by simp [u, w]]
      nlinarith [norm_add_le u w, norm_nonneg (u + w), sq_nonneg (‖u‖ - ‖w‖)]
    · have hi1 : Integrable (fun x => 2 * ∑ a,
          ‖(gaugeTransform e (g k) (A t) - limitTransform φ η (A t)) a x‖ ^ 2) ν :=
        (integrable_form_sq fun a => (hgA a).1.continuous.sub (hlc hAc a)).const_mul 2
      have hi2 : Integrable (fun x => 2 * ∑ a,
          ‖(limitTransform φ η (A t) - β) a x‖ ^ 2) ν :=
        (integrable_form_sq fun a => by rw [← hrel]; exact (hlc hAc a).sub (hlc hβ' a)).const_mul 2
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      linarith [hk (A t) (hA' t ht) hR']
  rw [hcoe k, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul hnear ?_ (norm_nonneg _)
    (by positivity)).trans (le_of_eq_of_le (div_mul_eq_mul_div ε (|R| + 1) |R|) ?_))
  · rw [Completion.norm_coe, FrameFields.norm_eq]
    refine le_trans ?_ (hRt.trans (le_abs_self R))
    rw [FrameFields.norm_eq]
    exact (meanNorm_le_mul e.isFrame (velocityField e A t).contMDiff.continuous zero_le_one
      fun x => by simp [conjMap, conjEndField, norm_conjPairValue (hgk.2 x)]).trans_eq (one_mul _)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg R]

end Solution

end FarTopology.InstantonClosed
