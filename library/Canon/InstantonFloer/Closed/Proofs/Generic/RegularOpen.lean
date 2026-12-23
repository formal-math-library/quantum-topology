/-
Transversality of a trajectory is gauge invariant and its velocity equation stays onto nearby.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalOrbit
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularOnto
import Canon.InstantonFloer.Closed.Proofs.Spectral.HessianContinuity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FlowLinePaths
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OntoOpen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BrokenPairs
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation

/-!
# Transversality near a trajectory

A time independent gauge transformation conjugates the linearised operator, so it keeps
transversality.  The velocity operators of a trajectory and of one uniformly near it, for a
perturbation near the given one, differ by a uniformly small bounded term, so the second is onto
where the first is, and the shifted Hessians at its ends stay injective.

## Main results

* `FarTopology.InstantonClosed.isRegular_gaugeTransform`: invariance.
* `FarTopology.InstantonClosed.isNondegenerate_of_injective_shifted`: injective shifted ends are
  non-degenerate.
* `FarTopology.InstantonClosed.exists_forall_near_injective_shifted`: they stay injective.
* `FarTopology.InstantonClosed.exists_forall_near_rightHandSides_eq_top`: onto is open.
* `FarTopology.InstantonClosed.exists_forall_near_isRegular`: so is transversality.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [T2Space M] in
/-- **Transversality is gauge invariant.** -/
theorem isRegular_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (h : IsRegular P π A) :
    IsRegular P π fun t => gaugeTransform e g (A t) := by
  have hsg := star_mem_gaugeGroup hg
  have h2 := star_mul_of_mem_gaugeGroup hg
  intro w hw
  obtain ⟨u, hu, heq⟩ := h _ (gaugeConj_mem_sections hsg hw)
  refine ⟨gaugeConj g u, gaugeConj_mem_sections hg hu, fun t => funext fun a => funext fun x => ?_⟩
  have hconj : gaugeConj g u t =
      (fun x => star (g x) * (u t).1 x * g x, fun a x => star (g x) * (u t).2 a x * g x) := by
    simp [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg]
  have hd : deriv (fun s => (gaugeConj g u s).2 a x) t =
      star (g x) * deriv (fun s => (u s).2 a x) t * g x := by
    simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hg]
    exact deriv_mul_mul_of_inverse (mul_star_of_mem_gaugeGroup hg x)
      (mul_star_of_mem_gaugeGroup hg x) _ _
  have he := congrFun (congrFun (heq t) a) x
  simp only [linearizedOperator, timeDeriv, Prod.snd_sub, Pi.sub_apply, hd, hconj,
    hessian_gaugeTransform P π hg (hA t) (isSmoothPair_of_mem_sections hu t)] at he ⊢
  rw [show deriv (fun s => (u s).2 a x) t =
    (gaugeConj (fun x => star (g x)) w t).2 a x + (hessian P π (A t) (u t)).2 a x from
      eq_add_of_sub_eq he]
  simp only [gaugeConj, inv_eq_star_of_mem_gaugeGroup hsg, star_star, mul_add, add_mul,
    ← mul_assoc, h2, one_mul, add_sub_cancel_right]
  rw [mul_assoc, h2, mul_one]

/-- The shifted Hessian at a connection is solvable. -/
theorem solvableOperator_shiftedHessianEnd {c : Form M} (hc : IsConnection c) (p q : ℝ) :
    SpectralFlow.SolvableOperator (shiftedHessianEnd P π hc p q) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hc
  have hJ : IsJetBounded (p • (functionEnd : End ℝ (PairFields e)) +
      q • (formPart : End ℝ (PairFields e))) :=
    (isJetBounded_functionEnd.smul p).add (isJetBounded_formPart.smul q)
  have hJs : (p • (functionEnd : End ℝ (PairFields e)) +
      q • (formPart : End ℝ (PairFields e))).IsSymmetric :=
    (isSymmetric_functionEnd.smul (RCLike.conj_to_real)).add
      (isSymmetric_formPart.smul (RCLike.conj_to_real))
  rw [shiftedHessianEnd, hessianEnd, add_assoc]
  exact solvableOperator_add_of_jetBounded inner_imaginarySymbol imaginarySymbol_clifford hY hD
    (isSymmetric_extendedHessianEnd hc) ((isSymmetric_gradientDerivEnd P π hc).add hJs)
    ((isJetBounded_gradientDerivEnd P π hc).add hJ).exists_norm_le (k := 2)
    ((isJetBounded_gradientDerivEnd P π hc).add hJ).exists_jetNorm_le

/-- **Injective shifted ends are non-degenerate.**  At a critical point where the Hessian shifted
in the functions has no kernel, the Hessian has none beside parallel functions. -/
theorem isNondegenerate_of_injective_shifted {α : Form M} (hα : α ∈ criticalSet P π) {p : ℝ}
    (h : Function.Injective (shiftedHessianEnd P π hα.1 p 0)) : IsNondegenerate P π α := by
  intro u hu h0
  set T := hessianEnd P π hα.1
  have hc : IsSmoothPair (u.1, (0 : Form M)) :=
    ⟨hu.1, hu.2.1, fun a => ⟨contMDiff_const, fun _ => by simp⟩⟩
  set v := ofPair e _ hc
  have hv : toPair (T v) = (0, covDeriv e α u.1) := by
    rw [toPair_hessianEnd, toPair_ofPair, hessian_function_pair hα.1]
  have hTT : T (T v) = 0 := toPair_injective (by
    rw [toPair_hessianEnd, hv, map_zero]
    refine Prod.ext ?_ (hessian_covDeriv_of_critical hα hu.1 hu.2.1)
    have h1 := covAdjoint_hessian_snd hα hu
    rw [h0] at h1
    rw [hessian_fst]
    refine h1.symm.trans ?_
    have h2 := congrArg Prod.fst (hessian_function_pair (P := P) (π := π) hα.1 0)
    rw [hessian_fst] at h2
    exact h2)
  have hTv : T v = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ),
      (solvableOperator_hessianEnd P π hα.1).isSymmetric, hTT, inner_zero_right]
  have hd : covDeriv e α u.1 = 0 := by
    rw [hTv, map_zero] at hv
    exact (congrArg Prod.snd hv).symm
  refine ⟨?_, hd⟩
  have hw : ofPair e u hu - v = 0 := h (by
    rw [map_zero]
    refine toPair_injective ?_
    rw [shiftedHessianEnd, LinearMap.add_apply, map_sub T, hTv, sub_zero,
      zero_smul, add_zero, LinearMap.smul_apply, map_add, map_smul, toPair_functionEnd,
      toPair_hessianEnd, toPair_ofPair, h0, map_sub, toPair_ofPair, toPair_ofPair, map_zero]
    simp)
  simpa [v] using congrArg (fun z => (toPair z).2) (sub_eq_zero.1 hw)

/-- An injective shifted Hessian is bounded below. -/
theorem exists_pos_le_norm_shifted {c : Form M} (hc : IsConnection c) {p q : ℝ}
    (h : Function.Injective (shiftedHessianEnd P π hc p q)) :
    ∃ μ > 0, ∀ u : PairFields e, μ * ‖u‖ ≤ ‖shiftedHessianEnd P π hc p q u‖ := by
  obtain ⟨μ, hμ, hle⟩ :=
    (solvableOperator_shiftedHessianEnd hc p q).toRegularOperator.exists_pos_le_norm_sub_orthogonal
      0
  refine ⟨μ, hμ, fun u => ?_⟩
  have hbot : LinearMap.ker (shiftedHessianEnd P π hc p q - (0 : ℝ) • LinearMap.id) = ⊥ := by
    simpa using LinearMap.ker_eq_bot.2 h
  simpa using hle u (by rw [hbot, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)

/-- The Hessians of near perturbations at near connections are near in square mean. -/
theorem exists_norm_hessianEnd_sub_le_add (π : P.Element) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : P.Element) {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A') (ρ : ℝ),
      0 < ρ → (∀ a x, ‖A' a x - A a x‖ ≤ ρ) → ∀ u : PairFields e,
        ‖hessianEnd P q hA' u - hessianEnd P π hA u‖ ≤ C * (ρ + ‖q - π‖) * ‖u‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDerivEnd_le_norm P
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  refine ⟨C + K, by positivity, fun q {A A'} hA hA' ρ hρ hd u => ?_⟩
  have h1 := hK (q - π) hA' u
  rw [← hessianEnd_sub_element] at h1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (hessianEnd P π hA' u) _).trans
    ((add_le_add h1 (hC hA hA' ρ hρ hd u)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
  nlinarith [norm_nonneg (q - π), mul_nonneg hK0 hρ.le, mul_nonneg hC0 (norm_nonneg (q - π))]

/-- **Injective shifted Hessians stay injective** at near connections for near perturbations. -/
theorem exists_forall_near_injective_shifted {c : Form M} (hc : IsConnection c) {p₀ q₀ : ℝ}
    (h : Function.Injective (shiftedHessianEnd P π hc p₀ q₀)) :
    ∃ ρ > 0, ∀ (q : P.Element) {c' : Form M} (hc' : IsConnection c'), ‖q - π‖ ≤ ρ →
      (∀ a x, ‖c' a x - c a x‖ ≤ ρ) →
        Function.Injective (shiftedHessianEnd P q hc' p₀ q₀) := by
  obtain ⟨μ, hμ, hle⟩ := exists_pos_le_norm_shifted hc h
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le_add π
  refine ⟨μ / (4 * (C + 1)), by positivity, fun q c' hc' hq hd =>
    (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  have h1 := hC q hc hc' _ (by positivity : 0 < μ / (4 * (C + 1))) hd u
  have h2 : hessianEnd P q hc' u - hessianEnd P π hc u = -shiftedHessianEnd P π hc p₀ q₀ u := by
    rw [shiftedHessianEnd, LinearMap.add_apply] at hu
    rw [shiftedHessianEnd, LinearMap.add_apply, eq_neg_of_add_eq_zero_left hu]
    abel
  rw [h2, norm_neg] at h1
  have h3 : C * (μ / (4 * (C + 1)) + ‖q - π‖) ≤ μ / 2 := by
    have h4 : C * (μ / (4 * (C + 1))) ≤ μ / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hq hC0]
  have h5 : μ / 2 * ‖u‖ ≤ 0 := by
    nlinarith [hle u, mul_le_mul_of_nonneg_right h3 (norm_nonneg u)]
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h5 (by positivity))

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- Being onto does not depend on the connection of the extended Hessian. -/
theorem rightHandSides_velocityTerm_eq {A₀ A₁ : Form M} (hA₀ : IsConnection A₀)
    (hA₁ : IsConnection A₁) {A : ℝ → Form M} {hA : ∀ t, IsConnection (A t)} {p q : ℝ → ℝ}
    {B₀ B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (h₀ : IsZeroOrderPath hA₀ (velocityTerm P π hA₀ hA p q) B₀)
    (h₁ : IsZeroOrderPath hA₁ (velocityTerm P π hA₁ hA p q) B₁) :
    rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B₀ =
      rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₁)) B₁ := by
  have hco : ∀ t (u : PairFields e), (B₀ t - B₁ t) (u : Completion (PairFields e)) =
      ((extendedHessianEnd hA₀ u - extendedHessianEnd hA₁ u : PairFields e) :
        Completion (PairFields e)) := fun t u => by
    rw [sub_apply, h₀.apply_coe, h₁.apply_coe, ← Completion.coe_sub]
    congr 1
    simp only [velocityTerm, LinearMap.sub_apply]
    abel
  refine rightHandSides_eq_of_shift (C := B₀ 0 - B₁ 0)
    (inner_extension (P := extendedHessianEnd hA₀ - extendedHessianEnd hA₁) (hco 0)
      ((isSymmetric_extendedHessianEnd hA₀).sub (isSymmetric_extendedHessianEnd hA₁)))
    (fun φ => ?_) fun t => ?_
  · simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, hco,
      Completion.coe_sub]
    abel
  · rw [← ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (B₀ t - B₁ t).continuous
      (B₀ 0 - B₁ 0).continuous fun u => (hco t u).trans (hco 0 u).symm), add_sub_cancel]

/-- **Onto is open along trajectories.**  If the velocity operator of a trajectory is onto, so is
that of every trajectory uniformly near it for a perturbation near the given one. -/
theorem exists_forall_near_rightHandSides_eq_top {α β A₀ : Form M} {A : ℝ → Form M}
    (hA₀ : IsConnection A₀) (h : IsFlowLine P π α β A) {p q : ℝ → ℝ}
    (hp : ∀ j, IsBddSmooth j p) (hq : ∀ j, IsBddSmooth j q)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath hA₀ (velocityTerm P π hA₀ h.1 p q) B)
    (htop : rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B = ⊤) :
    ∃ ε > 0, ∀ (π' : P.Element) {α' β' A₁ : Form M} {v : ℝ → Form M} (hA₁ : IsConnection A₁)
      (hv : IsFlowLine P π' α' β' v), IsConnection α' → IsConnection β' → ‖π' - π‖ < ε →
        (∀ t a x, ‖v t a x - A t a x‖ < ε) →
          ∀ B', IsZeroOrderPath hA₁ (velocityTerm P π' hA₁ hv.1 p q) B' →
            rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₁)) B' = ⊤ := by
  obtain ⟨δ, hδ, hopen⟩ := exists_rightHandSides_eq_top_of_near htop
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le_add π
  refine ⟨δ / (4 * (C + 1)), by positivity,
    fun π' α' β' A₁ v hA₁ hv hα' hβ' hq' hd B' hB' => ?_⟩
  obtain ⟨B₀, hB₀⟩ := exists_isZeroOrderPath_velocityTerm P π' hA₀ hv.1
    (Cylinder.isBddPairPath_sub_of_isFlowLine hv hα' hβ' hA₀) hp hq
  rw [← rightHandSides_velocityTerm_eq hA₀ hA₁ hB₀ hB']
  refine hopen B₀ (lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t =>
    norm_le_of_forall_coe (by positivity) fun u => ?_) (half_lt_self hδ))
  rw [BoundedContinuousFunction.sub_apply, sub_apply, hB₀.apply_coe, hB.apply_coe,
    ← Completion.coe_sub, Completion.norm_coe]
  have hK : velocityTerm P π' hA₀ hv.1 p q t u - velocityTerm P π hA₀ h.1 p q t u =
      -(hessianEnd P π' (hv.1 t) u - hessianEnd P π (h.1 t) u) := by
    simp only [velocityTerm, LinearMap.sub_apply]
    abel
  rw [hK, norm_neg]
  refine (hC π' (h.1 t) (hv.1 t) _ (by positivity : 0 < δ / (4 * (C + 1)))
    (fun a x => (hd t a x).le) u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  have h4 : C * (δ / (4 * (C + 1))) ≤ δ / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq'.le hC0]

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The ends of uniformly near trajectories are near. -/
theorem norm_sub_ends_le {π' : P.Element} {α β α' β' : Form M} {A v : ℝ → Form M}
    (h : IsFlowLine P π α β A) (hv : IsFlowLine P π' α' β' v) {ε : ℝ}
    (hd : ∀ t a x, ‖v t a x - A t a x‖ ≤ ε) (a : Fin 3) (x : M) :
    ‖α' a x - α a x‖ ≤ ε ∧ ‖β' a x - β a x‖ ≤ ε :=
  ⟨le_of_tendsto ((tendsto_ends_of_isFlowLine hv a x).1.sub
      (tendsto_ends_of_isFlowLine h a x).1).norm (.of_forall fun t => hd t a x),
    le_of_tendsto ((tendsto_ends_of_isFlowLine hv a x).2.sub
      (tendsto_ends_of_isFlowLine h a x).2).norm (.of_forall fun t => hd t a x)⟩

/-- **Transversality is open along trajectories** between critical points with injective shifted
Hessians. -/
theorem exists_forall_near_isRegular {α β : Form M} {A : ℝ → Form M} {r : ℝ} (hr : 0 < r)
    (h : IsFlowLine P π α β A) (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)
    (hm : Function.Injective (shiftedHessianEnd P π hα.1 (2 * r) 0))
    (hp : Function.Injective (shiftedHessianEnd P π hβ.1 (-2 * r) 0))
    (hreg : IsRegular P π A) :
    ∃ ε > 0, ∀ (q : P.Element) {α' β' : Form M} {v : ℝ → Form M}, IsFlowLine P q α' β' v →
      α' ∈ criticalSet P q → β' ∈ criticalSet P q → ‖q - π‖ < ε →
        (∀ t a x, ‖v t a x - A t a x‖ < ε) → IsRegular P q v := by
  have hd : ∀ j, IsBddSmooth j fun t => -2 * r * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * r) • ContinuousLinearMap.id ℝ ℝ)
  have h0 : ∀ j, IsBddSmooth j fun _ : ℝ => (0 : ℝ) := fun j => isBddSmooth_const _ j
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα.1 h.1
    (Cylinder.isBddPairPath_sub_of_isFlowLine h hα.1 hβ.1 hα.1) hd h0
  obtain ⟨ε, hε, hnear⟩ := exists_forall_near_rightHandSides_eq_top hα.1 h hd h0 hB
    (Submodule.eq_top_iff'.2 ((isRegular_iff_forall_exists_isWeak h hα.1 hβ.1 hB
      (exists_rate_tanh r) (isNondegenerate_of_injective_shifted hα hm)
      (isNondegenerate_of_injective_shifted hβ hp) (exists_damping_tanh hr.le) hm hp).1 hreg))
  obtain ⟨ρm, hρm, hinjm⟩ := exists_forall_near_injective_shifted hα.1 hm
  obtain ⟨ρp, hρp, hinjp⟩ := exists_forall_near_injective_shifted hβ.1 hp
  refine ⟨min ε (min ρm ρp), lt_min hε (lt_min hρm hρp),
    fun q α' β' v hv hα' hβ' hq hclose => ?_⟩
  simp only [lt_min_iff] at hq hclose
  obtain ⟨B', hB'⟩ := exists_isZeroOrderPath_velocityTerm P q hα'.1 hv.1
    (Cylinder.isBddPairPath_sub_of_isFlowLine hv hα'.1 hβ'.1 hα'.1) hd h0
  have hm' := hinjm q hα'.1 hq.2.1.le fun a x =>
    (norm_sub_ends_le h hv (fun t a x => (hclose t a x).2.1.le) a x).1
  have hp' := hinjp q hβ'.1 hq.2.2.le fun a x =>
    (norm_sub_ends_le h hv (fun t a x => (hclose t a x).2.2.le) a x).2
  exact (isRegular_iff_forall_exists_isWeak hv hα'.1 hβ'.1 hB' (exists_rate_tanh r)
    (isNondegenerate_of_injective_shifted hα' hm') (isNondegenerate_of_injective_shifted hβ' hp')
    (exists_damping_tanh hr.le) hm' hp').2 (Submodule.eq_top_iff'.1
      (hnear q hα'.1 hv hα'.1 hβ'.1 hq.1 (fun t a x => (hclose t a x).1) B' hB'))

end FarTopology.InstantonClosed

end
