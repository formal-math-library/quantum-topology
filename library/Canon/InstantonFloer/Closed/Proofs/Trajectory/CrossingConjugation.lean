/-
Operators of order zero carried through the gluing map of a gauge limit.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingJets

/-!
# Conjugated operators

The gluing map of a gauge limit is bounded in the first order.  An operator bounded in square mean
is carried through it to an operator on the completion, and if the operator maps a field of the
second order to one of the first order, so does the conjugate wherever approximants of the limit
are bounded in the second order.

## Main results

* `FarTopology.InstantonClosed.IsGaugeLimit.exists_sum_sq_one_le`: the first order.
* `FarTopology.InstantonClosed.IsGaugeLimit.exists_conjugatedMap`: the conjugate of an operator.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The first order of a product with a factor bounded in the supremum and in the second order. -/
theorem exists_jetNorm_one_bilin_le_two {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] (β : E₁ →L[ℝ] E₂ →L[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → E₁), ContMDiff (𝓡 3) 𝓘(ℝ, E₁) ∞ f → ∀ (g : M → E₂),
      ContMDiff (𝓡 3) 𝓘(ℝ, E₂) ∞ g → ∀ R : ℝ, 0 ≤ R → (∀ x, ‖f x‖ ≤ R) →
        jetNorm e.toFun 1 (fun x => β (f x) (g x)) ≤
          C * (R + jetNorm e.toFun 2 f) * jetNorm e.toFun 1 g := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_l4Norm_le (V := E₁) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨C₂, hC₂, h₂⟩ := exists_l4Norm_le (V := E₂) e.isFrame finrank_euclideanSpace_fin
  refine ⟨‖β‖ * (1 + 3 * (C₁ * C₂)), by positivity, fun f hf g hg R hR hfR => ?_⟩
  set a := jetNorm e.toFun 2 f
  set c := jetNorm e.toFun 1 g
  have ha : 0 ≤ a := jetNorm_nonneg _ _
  have hc : 0 ≤ c := jetNorm_nonneg _ _
  have hi : ∀ i, meanNorm e.toFun (Manifold.frameDeriv e.toFun i fun x => β (f x) (g x)) ≤
      ‖β‖ * (C₁ * C₂) * (a * c) + ‖β‖ * R * meanNorm e.toFun (Manifold.frameDeriv e.toFun i g) :=
    fun i => by
    have hdf := contMDiff_frameDeriv' e.isFrame i hf
    have hdg := (contMDiff_frameDeriv' e.isFrame i hg).continuous
    rw [frameDeriv_bilin' β hf hg]
    refine (meanNorm_add_le e.isFrame ((β.continuous.comp hdf.continuous).clm_apply hg.continuous)
      ((β.continuous.comp hf.continuous).clm_apply hdg)).trans
        (add_le_add ?_ (meanNorm_bilin_le_sup e.isFrame β hdg hfR hR))
    refine (meanNorm_bilin_le_four e.isFrame β hdf.continuous hg.continuous).trans ?_
    rw [mul_assoc ‖β‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg β)
    calc l4Norm e.toFun (Manifold.frameDeriv e.toFun i f) * l4Norm e.toFun g
        ≤ C₁ * a * (C₂ * c) := mul_le_mul ((h₁ _ hdf).1.trans (mul_le_mul_of_nonneg_left
          (jetNorm_frameDeriv_le 1 f i) hC₁)) (h₂ g hg).1 (l4Norm_nonneg _) (by positivity)
      _ = _ := by ring
  show meanNorm e.toFun _ + ∑ i, meanNorm e.toFun _ ≤ _
  refine (add_le_add (meanNorm_bilin_le_sup e.isFrame β hg.continuous hfR hR)
    (Finset.sum_le_sum fun i _ => hi i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hs : c = meanNorm e.toFun g + ∑ i, meanNorm e.toFun (Manifold.frameDeriv e.toFun i g) := rfl
  push_cast
  have h3 : (0 : ℝ) ≤ 3 * (C₁ * C₂) := by positivity
  rw [show ‖β‖ * R * meanNorm e.toFun g + (3 * (‖β‖ * (C₁ * C₂) * (a * c)) +
      ‖β‖ * R * ∑ i, meanNorm e.toFun (Manifold.frameDeriv e.toFun i g)) =
      ‖β‖ * R * c + 3 * (‖β‖ * (C₁ * C₂) * (a * c)) by rw [hs]; ring]
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg β) hR) (mul_nonneg h3 hc),
    mul_nonneg (mul_nonneg (norm_nonneg β) ha) hc]

/-- The extension to the completion agrees with the map. -/
theorem extend_toComplL_coe {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F) (z : E) :
    f.extend (Completion.toComplL : E →L[ℝ] Completion E) (z : Completion E) = f z :=
  ContinuousLinearMap.extend_eq f (e := Completion.toComplL) Completion.denseRange_coe
    (Completion.isUniformInducing_coe E) z

/-- The extension to the completion keeps a bound. -/
theorem norm_extend_toComplL_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F) {B : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ B * ‖z‖) (x : Completion E) :
    ‖f.extend (Completion.toComplL : E →L[ℝ] Completion E) x‖ ≤ B * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_le
      (f.extend (Completion.toComplL : E →L[ℝ] Completion E)).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih z => rw [extend_toComplL_coe, Completion.norm_coe]; exact hf z

/-- An operator of norm `A` conjugated by maps of norm at most one. -/
theorem exists_extend_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G H : E →L[ℝ] Completion E) (L : End ℝ E) {A : ℝ} (hA : 0 ≤ A)
    (hG : ∀ z, ‖G z‖ ≤ ‖z‖) (hH : ∀ z, ‖H z‖ ≤ ‖z‖) (hL : ∀ z, ‖L z‖ ≤ A * ‖z‖)
    (hinv : ∀ u, H.extend (Completion.toComplL : E →L[ℝ] Completion E) (G u) = u) :
    ∃ Q : Completion E →L[ℝ] Completion E, (∀ x, ‖Q x‖ ≤ A * ‖x‖) ∧
      (∀ u, Q (G u) = G (L u)) ∧ ∀ (z : E) (w : ℕ → E),
        Tendsto (fun m => (w m : Completion E)) atTop (𝓝 (H z)) →
          Tendsto (fun m => G (L (w m))) atTop (𝓝 (Q z)) := by
  set ι : E →L[ℝ] Completion E := Completion.toComplL
  set Lc : E →L[ℝ] Completion E := ι.comp (L.mkContinuous A hL)
  have hLc : ∀ z, Lc z = (L z : Completion E) := fun z => rfl
  refine ⟨(G.extend ι).comp ((Lc.extend ι).comp (H.extend ι)), fun x => ?_, fun u => ?_,
    fun z w hw => ?_⟩
  · refine (norm_extend_toComplL_le G (B := 1) (fun z => by rw [one_mul]; exact hG z) _).trans ?_
    rw [one_mul]
    refine (norm_extend_toComplL_le Lc (fun z => by
      rw [hLc, Completion.norm_coe]; exact hL z) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hA
    simpa using norm_extend_toComplL_le H (B := 1) (fun z => by rw [one_mul]; exact hH z) x
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hinv,
      extend_toComplL_coe, hLc, extend_toComplL_coe]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, extend_toComplL_coe]
    refine (((G.extend ι).comp (Lc.extend ι)).continuous.tendsto _ |>.comp hw).congr fun m => ?_
    rw [Function.comp_apply, ContinuousLinearMap.comp_apply, extend_toComplL_coe, hLc,
      extend_toComplL_coe]

/-- A product of a quadratic expression in a map bounded in the supremum and in the second order,
in the first two orders. -/
theorem exists_jetNorm_quadratic_bilin_le [ConnectedSpace M] {E₁ E₂ F F' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (β : E₁ →L[ℝ] E₁ →L[ℝ] E₂) (γ : E₂ →L[ℝ] F →L[ℝ] F') {S : ℝ} (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : M → E₁), ContMDiff (𝓡 3) 𝓘(ℝ, E₁) ∞ χ → (∀ x, ‖χ x‖ ≤ S) →
      jetNorm e.toFun 2 χ ≤ S → ∀ (v : M → F), ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ v →
        jetNorm e.toFun 1 (fun x => γ (β (χ x) (χ x)) (v x)) ≤ C * jetNorm e.toFun 1 v ∧
          jetNorm e.toFun 2 (fun x => γ (β (χ x) (χ x)) (v x)) ≤ C * jetNorm e.toFun 2 v := by
  obtain ⟨q, hq, hQ2⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin β 2 le_rfl
  obtain ⟨w₂, hw₂, hW2⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin γ 2 le_rfl
  obtain ⟨w₁, hw₁, hW1⟩ := exists_jetNorm_one_bilin_le_two (e := e) γ
  refine ⟨w₁ * (‖β‖ * S * S + q * (S * S)) + w₂ * (q * (S * S)), by positivity,
    fun χ hχ hχS hχ2 v hv => ?_⟩
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, E₂) ∞ fun x => β (χ x) (χ x) :=
    (β.contMDiff.comp hχ).clm_apply hχ
  have hj : jetNorm e.toFun 2 (fun x => β (χ x) (χ x)) ≤ q * (S * S) :=
    (hQ2 _ hχ _ hχ).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hχ2 hχ2 (jetNorm_nonneg _ _) hS) hq)
  have hsup : ∀ x, ‖β (χ x) (χ x)‖ ≤ ‖β‖ * S * S := fun x => (β.le_opNorm₂ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hχS x) (norm_nonneg β)) (hχS x) (norm_nonneg _)
      (by positivity))
  have h0 : 0 ≤ jetNorm e.toFun 1 v := jetNorm_nonneg _ _
  have h0' : 0 ≤ jetNorm e.toFun 2 v := jetNorm_nonneg _ _
  refine ⟨((hW1 _ hsm _ hv _ (by positivity) hsup).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj) hw₁) h0)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h0), ?_⟩
  refine (hW2 _ hsm _ hv).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hj hw₂).trans
    (le_add_of_nonneg_left (by positivity))) h0'

/-- Conjugation by a map bounded in the supremum and in the second order, in the first two
orders. -/
theorem exists_powerSum_mul_conjEndField_le [ConnectedSpace M] {S : ℝ} (hS : 0 ≤ S) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ (χ : M → ℍ[ℝ]) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ),
      (∀ x, ‖χ x‖ ≤ S) → jetNorm e.toFun 2 χ ≤ S → ∀ z : PairFields e,
        powerSum (zeroHessian e) 1
            (mulEndField e.isFrame (conjEndField χ) (contMDiff_conjEndField hχ) z) *
          powerSum (zeroHessian e) 2
            (mulEndField e.isFrame (conjEndField χ) (contMDiff_conjEndField hχ) z) ≤
          a * (powerSum (zeroHessian e) 1 z * powerSum (zeroHessian e) 2 z) := by
  obtain ⟨c, hc, hcb⟩ := exists_jetNorm_quadratic_bilin_le (e := e) conjPairValue
    (ContinuousLinearMap.id ℝ _) hS
  obtain ⟨p₁, hp₁, hpow₁⟩ := exists_powerSum_le_jetNorm (e := e) isConnection_trivial 1
  obtain ⟨p₂, hp₂, hpow₂⟩ := exists_powerSum_le_jetNorm (e := e) isConnection_trivial 2
  obtain ⟨j₁, hj₁, hjet₁⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial 1
  obtain ⟨j₂, hj₂, hjet₂⟩ := exists_jetNorm_le_powerSum (e := e) isConnection_trivial 2
  refine ⟨p₁ * (c * j₁) * (p₂ * (c * j₂)),
    mul_nonneg (mul_nonneg hp₁ (mul_nonneg hc hj₁)) (mul_nonneg hp₂ (mul_nonneg hc hj₂)),
    fun χ hχ hχS hχ2 z => ?_⟩
  obtain ⟨h1, h2⟩ := hcb χ hχ hχS hχ2 _ z.contMDiff
  have e1 := (hpow₁ (mulEndField e.isFrame (conjEndField χ) (contMDiff_conjEndField hχ) z)).trans
    (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hjet₁ z) hc)) hp₁)
  have e2 := (hpow₂ (mulEndField e.isFrame (conjEndField χ) (contMDiff_conjEndField hχ) z)).trans
    (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hjet₂ z) hc)) hp₂)
  refine (mul_le_mul e1 e2 (powerSum_nonneg _ _ _) (mul_nonneg hp₁
    (mul_nonneg hc (mul_nonneg hj₁ (powerSum_nonneg _ _ _))))).trans_eq ?_
  ring

namespace IsGaugeLimit

variable {g : ℕ → M → ℍ[ℝ]} {φ : M → ℍ[ℝ]} {η : Fin 3 → M → ℍ[ℝ]}

omit [T2Space M] in
/-- The conjugate gauge transformations are a gauge limit. -/
theorem star (hg : IsGaugeLimit e g φ η) :
    IsGaugeLimit e (fun k x => Star.star (g k x)) (fun x => Star.star (φ x))
      (fun a x => Star.star (η a x)) := by
  have : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  refine ⟨fun k => star_mem_gaugeGroup (hg.mem_gaugeGroup k), hg.continuous.star,
    fun x => by rw [norm_star, hg.norm_eq_one], fun a => (hg.continuous_deriv a).star, ?_,
    fun a => ?_⟩
  · refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => ?_) hg.tendsto
    exact (meanNorm_le_mul e.isFrame ((hg.mem_gaugeGroup k).1.continuous.sub hg.continuous)
      zero_le_one fun x => by simp [← star_sub]).trans_eq (one_mul _)
  · refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => ?_) (hg.tendsto_deriv a)
    refine (meanNorm_le_mul e.isFrame ((contMDiff_frameDeriv' e.isFrame a
      (hg.mem_gaugeGroup k).1).continuous.sub (hg.continuous_deriv a)) zero_le_one
        fun x => ?_).trans_eq (one_mul _)
    rw [Pi.sub_apply, show Manifold.frameDeriv e.toFun a (fun y => Star.star (g k y)) x =
      Star.star (Manifold.frameDeriv e.toFun a (g k) x) from
        Manifold.frameDeriv_clm_apply e.toFun a S
          ((hg.mem_gaugeGroup k).1.mdifferentiableAt (by simp))]
    simp [← star_sub]

variable {ι : Type*} {b : HilbertBasis ι ℝ (Completion (PairFields e))} {ek : ι → PairFields e}
  {lam : ι → ℝ} (hek : ∀ k, (ek k : Completion (PairFields e)) = b k)
  (heig : ∀ k, zeroHessian e (ek k) = lam k • ek k) (hg : IsGaugeLimit e g φ η)
  {G : PairFields e →L[ℝ] Completion (PairFields e)} (hG : hg.HasLimitMap G)

include hG in
omit [T2Space M] in
/-- A limit map has norm at most one. -/
theorem norm_limitMap_le (z : PairFields e) : ‖G z‖ ≤ ‖z‖ := by
  refine le_of_tendsto (hG z).norm (Eventually.of_forall fun k => ?_)
  rw [Completion.norm_coe, FrameFields.norm_eq, FrameFields.norm_eq]
  exact (meanNorm_le_mul e.isFrame z.contMDiff.continuous zero_le_one fun x => by
    simp [conjMap, conjEndField, norm_conjPairValue ((hg.mem_gaugeGroup k).2 x)]).trans_eq
      (one_mul _)

include hek heig hG in
/-- **The gluing map in the first order.** -/
theorem exists_sum_sq_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ι) z,
    ∑ k ∈ F, (lam k * ⟪b k, G z⟫) ^ 2 ≤ C * powerSum (zeroHessian e) 1 z ^ 2 := by
  obtain ⟨G', hG', -, K, hK⟩ := hg.exists_sideMap hek heig
  obtain rfl : G = G' := ContinuousLinearMap.ext fun z => tendsto_nhds_unique (hG z) (hG' z)
  refine ⟨2 * (1 + ‖K‖ ^ 2), by positivity, fun F z => ?_⟩
  have hT : ‖zeroHessian e z‖ ≤ powerSum (zeroHessian e) 1 z := by
    simpa using norm_pow_le_powerSum (zeroHessian e) (le_refl 1) z
  have h0 : ‖z‖ ≤ powerSum (zeroHessian e) 1 z := by
    simpa using norm_pow_le_powerSum (zeroHessian e) zero_le_one z
  have h1 : ∑ k ∈ F, ⟪b k, G (zeroHessian e z)⟫ ^ 2 ≤ powerSum (zeroHessian e) 1 z ^ 2 :=
    (sum_sq_coeff_le (b := b) F _).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((hg.norm_limitMap_le hG _).trans hT) 2)
  have h2 : ∑ k ∈ F, ⟪b k, K z⟫ ^ 2 ≤ ‖K‖ ^ 2 * powerSum (zeroHessian e) 1 z ^ 2 := by
    refine (sum_sq_coeff_le (b := b) F _).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((K.le_opNorm z).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg K))) 2
  calc ∑ k ∈ F, (lam k * ⟪b k, G z⟫) ^ 2
      ≤ ∑ k ∈ F, (2 * ⟪b k, G (zeroHessian e z)⟫ ^ 2 + 2 * ⟪b k, K z⟫ ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [show lam k * ⟪b k, G z⟫ = ⟪b k, G (zeroHessian e z)⟫ + ⟪b k, K z⟫ by
          rw [hK, crossingDefect]; ring]
        nlinarith [sq_nonneg (⟪b k, G (zeroHessian e z)⟫ - ⟪b k, K z⟫)]
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith

include hG in
omit [T2Space M] in
/-- The gluing map of the conjugate transformations inverts the gluing map. -/
theorem extend_limitMap_star {H : PairFields e →L[ℝ] Completion (PairFields e)}
    (hH : hg.star.HasLimitMap H) (u : PairFields e) :
    H.extend (Completion.toComplL : PairFields e →L[ℝ] Completion (PairFields e)) (G u) = u := by
  refine tendsto_nhds_unique (((ContinuousLinearMap.continuous _).tendsto _).comp (hG u)) ?_
  simp only [Function.comp_def, extend_toComplL_coe]
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
    u.contMDiff.continuous.continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (g := fun m =>
    ‖conjPairValue‖ * (1 + 1) * |D| * meanNorm e.toFun (g m - φ)) (fun m => ?_)
    (by simpa using hg.tendsto.const_mul (‖conjPairValue‖ * (1 + 1) * |D|))
  have hback : hg.star.conjMap m (hg.conjMap m u) = u := toPair_injective (by
    rw [conjMap, conjMap, toPair_mulEndField (hg.star.mem_gaugeGroup m).1,
      toPair_mulEndField (hg.mem_gaugeGroup m).1]
    have h1 : ∀ x, g m x * Star.star (g m x) = 1 :=
      fun x => mul_star_of_mem_gaugeGroup (hg.mem_gaugeGroup m) x
    refine Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_) <;>
      simp only [star_star] <;>
      rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one])
  refine le_of_tendsto_of_tendsto (((hH (hg.conjMap m u)).sub_const _).norm)
    (g := fun l => ‖conjPairValue‖ * (1 + 1) * |D| *
      (meanNorm e.toFun (g l - φ) + meanNorm e.toFun (g m - φ))) ?_
    (Eventually.of_forall fun l => ?_)
  · simpa using ((hg.tendsto.add_const (meanNorm e.toFun (g m - φ))).const_mul
      (‖conjPairValue‖ * (1 + 1) * |D|))
  show ‖((hg.star.conjMap l (hg.conjMap m u) : PairFields e) : Completion (PairFields e)) -
    (u : Completion (PairFields e))‖ ≤ _
  nth_rw 2 [← hback]
  rw [← Completion.coe_sub, Completion.norm_coe, FrameFields.norm_eq]
  have hcl := (hg.mem_gaugeGroup l).1.continuous.sub hg.continuous
  have hcm := (hg.mem_gaugeGroup m).1.continuous.sub hg.continuous
  refine (meanNorm_le_mul e.isFrame (g := g l - g m) (C := ‖conjPairValue‖ * (1 + 1) * |D|)
    ((hg.mem_gaugeGroup l).1.continuous.sub (hg.mem_gaugeGroup m).1.continuous)
    (by positivity) fun x => ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [show ‖(g l - g m) x‖ = ‖Star.star (g l x) - Star.star (g m x)‖ by simp [← star_sub]]
    refine norm_bilin_diag_apply_sub_le conjPairValue (hg.star.mem_gaugeGroup l |>.2 x).le
      (hg.star.mem_gaugeGroup m |>.2 x).le ?_
    show ‖conjPairValue (g m x) (g m x) (u x)‖ ≤ |D|
    rw [norm_conjPairValue ((hg.mem_gaugeGroup m).2 x)]
    exact (hD x (mem_univ x)).trans (le_abs_self D)
  · rw [show g l - g m = (g l - φ) + -(g m - φ) by abel]
    refine (meanNorm_add_le e.isFrame hcl hcm.neg).trans (add_le_add le_rfl ?_)
    exact (meanNorm_le_mul e.isFrame hcm zero_le_one fun x => by
      simp [norm_sub_rev]).trans_eq (one_mul _)

include hek heig hG in
/-- **The conjugate of an operator**: an operator bounded in square mean that maps the second order
to the first gives one on the completion with the same bounds, where approximants of the gauge
limit are bounded in the second order. -/
theorem exists_conjugatedMap [ConnectedSpace M] {χ : ℕ → M → ℍ[ℝ]}
    (hχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) {S : ℝ} (hχS : ∀ k x, ‖χ k x‖ ≤ S)
    (hχ2 : ∀ k, jetNorm e.toFun 2 (χ k) ≤ S)
    (hlim : Tendsto (fun k => meanNorm e.toFun (χ k - g k)) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : End ℝ (PairFields e)) (A W : ℝ), 0 ≤ A →
      (∀ z, ‖L z‖ ≤ A * ‖z‖) →
      (∀ z, powerSum (zeroHessian e) 1 (L z) ≤
        W * √(powerSum (zeroHessian e) 1 z * powerSum (zeroHessian e) 2 z)) →
      ∃ Q : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ x, ‖Q x‖ ≤ C * A * ‖x‖) ∧ (∀ u, Q (G u) = G (L u)) ∧
        ∀ (F : Finset ι) (z : PairFields e),
          ∑ k ∈ F, (lam k * ⟪b k, Q z⟫) ^ 2 ≤ C * W ^ 2 *
            (powerSum (zeroHessian e) 1 z * powerSum (zeroHessian e) 2 z) := by
  have : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  set St : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  obtain ⟨H, hH, -, -⟩ := hg.star.exists_sideMap hek heig
  obtain ⟨C₁, hC₁, hG1⟩ := hg.exists_sum_sq_one_le hek heig hG
  have hB : 0 ≤ ‖St‖ * |S| := mul_nonneg (norm_nonneg _) (abs_nonneg S)
  obtain ⟨a, ha, hE⟩ := exists_powerSum_mul_conjEndField_le (e := e) hB
  have hsχ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => St (χ k x) := fun k =>
    St.contMDiff.comp (hχ k)
  have hsb : ∀ k x, ‖St (χ k x)‖ ≤ ‖St‖ * |S| := fun k x => (St.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hχS k x).trans (le_abs_self S)) (norm_nonneg _))
  have hsj : ∀ k, jetNorm e.toFun 2 (fun x => St (χ k x)) ≤ ‖St‖ * |S| := fun k =>
    (jetNorm_clm_le e.isFrame St 2 (hχ k)).trans
      (mul_le_mul_of_nonneg_left ((hχ2 k).trans (le_abs_self S)) (norm_nonneg _))
  refine ⟨1 + C₁ * a, by positivity, fun L A W hA hL hL1 => ?_⟩
  obtain ⟨Q, hQA, hQG, hQlim⟩ := exists_extend_conj G H L hA (hg.norm_limitMap_le hG)
    (hg.star.norm_limitMap_le hH) hL (hg.extend_limitMap_star hG hH)
  refine ⟨Q, fun x => (hQA x).trans ?_, hQG, fun F z => ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg hC₁ ha) (mul_nonneg hA (norm_nonneg x))]
  · have hlim' : Tendsto (fun k => meanNorm e.toFun
        ((fun x => St (χ k x)) - fun x => Star.star (g k x))) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => ENNReal.toReal_nonneg) (fun k => ?_) hlim
      exact (meanNorm_le_mul e.isFrame ((hχ k).continuous.sub
        (hg.mem_gaugeGroup k).1.continuous) zero_le_one fun x => by
          simp [St, ← star_sub]).trans_eq (one_mul _)
    have hQ := hQlim z _ (hg.star.tendsto_mulEndField_of_approximants hH hsχ hsb hlim' z)
    refine le_of_tendsto (tendsto_finsetSum F fun k _ =>
      ((tendsto_const_nhds.inner hQ).const_mul (lam k)).pow 2) (Eventually.of_forall fun m => ?_)
    refine (hG1 F _).trans ?_
    have h1 := powerSum_nonneg (zeroHessian e) 1 z
    have h2 := powerSum_nonneg (zeroHessian e) 2 z
    refine (mul_le_mul_of_nonneg_left (((pow_le_pow_left₀ (powerSum_nonneg _ _ _) (hL1 _)
      2).trans_eq (by rw [mul_pow, Real.sq_sqrt (mul_nonneg (powerSum_nonneg _ _ _)
        (powerSum_nonneg _ _ _))])).trans (mul_le_mul_of_nonneg_left
          (hE _ (hsχ m) (hsb m) (hsj m) z) (sq_nonneg W))) hC₁).trans ?_
    nlinarith [mul_nonneg (sq_nonneg W) (mul_nonneg h1 h2)]

end IsGaugeLimit

end FarTopology.InstantonClosed
