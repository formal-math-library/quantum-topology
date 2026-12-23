/-
A regular trajectory into a reducible critical point lowers the potential by at least four.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPositivity
import Canon.InstantonFloer.Closed.Proofs.Grading.TrivialKernel
import Canon.Lemmas.SpectralFlow.RegularCrossing

/-!
# Trajectories into reducible critical points

Along a trajectory from an irreducible critical point the linearised operator less `δ > 0` times
the function is onto as well and has the velocity in its kernel.  The Hessians shifted by `δ` in
the functions at the end of the trajectory and by `-δ` in both parts differ there by the crossing
of the kernel of the Hessian, three dimensional at a reducible point.  So the flow of the shifted
Hessians plus this dimension is at most minus one.

## Main results

* `FarTopology.InstantonClosed.exists_isSpectralFlow_crossing`: the crossing.
* `FarTopology.InstantonClosed.eigenCount_hessianEnd_of_reducible`: the kernel at the end.
* `FarTopology.InstantonClosed.flow_le_neg_four_of_reducible`: the flow is at most minus four.
* `FarTopology.InstantonClosed.four_le_potential_drop_of_reducible`: the potential falls by four.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **The crossing at a non-degenerate point.**  The Hessians shifted in the functions by the
numbers from `-δ` to `δ` gain as many eigenvalues as the Hessian has in its kernel. -/
theorem exists_isSpectralFlow_crossing {c : Form M} (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) : ∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, SpectralFlow.IsSpectralFlow
      (fun t => (shiftedHessianEnd P π hc t 0).toPMap ⊤) (-δ) δ
        (SpectralFlow.eigenCount ((hessianEnd P π hc).toPMap ⊤) {0}) := by
  set T := hessianEnd P π hc
  have hT := (solvableOperator_hessianEnd P π hc).toRegularOperator
  have hker : SpectralFlow.spectralSubspace (T.toPMap ⊤) (Icc (0 : ℝ) 0) = LinearMap.ker T := by
    rw [SpectralFlow.spectralSubspace_Icc_self]
    ext v
    rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul, LinearMap.mem_ker]
  have hfin : FiniteDimensional ℝ (LinearMap.ker T) :=
    hker ▸ hT.finiteDimensional_spectralSubspace 0 0
  have hfam : ∀ t : ℝ, shiftedHessianEnd P π hc t 0 =
      T + t • (functionEnd : End ℝ (PairFields e)) := fun t => by
    simp [shiftedHessianEnd, T]
  obtain ⟨C, hC⟩ := (isJetBounded_functionEnd (e := e)).exists_norm_le
  obtain ⟨δ₁, hδ₁, hcross⟩ := SpectralFlow.exists_isGapLevel_crossing
    (T := T) (B := functionEnd) (fun t => hfam t ▸
      (solvableOperator_shiftedHessianEnd hc t 0).toRegularOperator) hC
    (P := LinearMap.ker T) (Q := ⊥) one_pos
    (fun v hv => ⟨hv, by
      refine toPair_injective ?_
      have h0 : hessian P π c (toPair v) = 0 := by
        rw [← toPair_hessianEnd P π hc, LinearMap.mem_ker.1 hv, map_zero]
      rw [one_smul, toPair_functionEnd]
      exact Prod.ext rfl (hnd _ (isSmoothPair_toPair v) h0).1.symm⟩)
    (fun v hv => by simp [(Submodule.mem_bot ℝ).1 hv])
    (fun v hv => Submodule.mem_sup_left hv)
  refine ⟨δ₁, hδ₁, fun δ hδ => ?_⟩
  obtain ⟨a, hgap, hlow, hhigh⟩ := hcross δ hδ
  have h := hgap.isSpectralFlow (by linarith [hδ.1])
  rw [hlow, hhigh, finrank_bot, Nat.cast_zero, sub_zero] at h
  rw [SpectralFlow.eigenCount, ← Icc_self, hker]
  exact h.congr_family fun t _ => by rw [hfam]

variable {α β : Form M}

/-- The path of shifted Hessians from a flow to the crossing at its end adds the crossing. -/
theorem exists_path_flow_add_crossing (hα : IsConnection α) (hβ : IsConnection β) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (hinj : ∀ q, |q| ≤ δ → Function.Injective (shiftedHessianEnd P π hβ (-δ) q))
    {d : ℤ} (hd : SpectralFlow.IsSpectralFlow
      (fun t => (shiftedHessianEnd P π hβ t 0).toPMap ⊤) (-δ) δ d)
    {γ : ℝ → Form M} (hγ : IsPath α β γ) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n) :
    ∃ (G : ℝ → Form M) (hG : ∀ t, IsConnection (G t)) (a b : ℝ → ℝ), Continuous a ∧ Continuous b ∧
      (∀ i, Continuous fun p : ℝ × M => G p.1 i p.2) ∧ G 0 = α ∧ G 1 = β ∧
      a 0 = -δ ∧ b 0 = -δ ∧ a 1 = δ ∧ b 1 = 0 ∧
      SpectralFlow.IsSpectralFlow
        (fun t => (shiftedHessianEnd P π (hG t) (a t) (b t)).toPMap ⊤) 0 1 (n + d) := by
  obtain ⟨hδ0, hδ8⟩ := hδ
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  set G : ℝ → Form M := fun t => (1 - σ t) • α + σ t • β
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hG : ∀ t, IsConnection (G t) := fun t => (hα.smul _).add (hβ.smul _)
  have hlate : ∀ t, 1 / 2 ≤ t → G t = β := fun t ht => by
    simp [G, σ, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * t)]
  have hGp : IsPath α β G := by
    refine ⟨by simp [G, σ, Real.smoothTransition.zero], hlate 1 (by norm_num), hG, fun i => ?_⟩
    simp only [G, Pi.add_apply, Pi.smul_apply]
    have h1 := hσ.contMDiff.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := M))
    exact ((contMDiff_const.sub h1).smul ((hα i).1.comp contMDiff_snd)).add
      (h1.smul ((hβ i).1.comp contMDiff_snd))
  set a : ℝ → ℝ := fun t => max (-δ) (t - (1 - δ))
  set b : ℝ → ℝ := fun t => -(δ * max 0 (min 1 (3 - 4 * t)))
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have haearly : ∀ t, t ≤ 1 - 2 * δ → a t = -δ := fun t ht => max_eq_left (by linarith)
  have hbearly : ∀ t, t ≤ 1 / 2 → b t = -δ := fun t ht => by
    simp only [b]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  have hblate : ∀ t, 3 / 4 ≤ t → b t = 0 := fun t ht => by
    simp only [b]
    rw [max_eq_left (min_le_of_right_le (by linarith)), mul_zero, neg_zero]
  set F : ℝ → End ℝ (PairFields e) := fun t => shiftedHessianEnd P π (hG t) (a t) (b t)
  have hlateF : ∀ t, 1 / 2 ≤ t → F t = shiftedHessianEnd P π hβ (a t) (b t) := fun t ht => by
    simp only [F, shiftedHessianEnd, hlate t ht]
  -- up to the time one half it is the path of the shifted Hessians
  have hn' := isSpectralFlow_shiftedHessian_congr P π δ hγ hGp hn
  obtain ⟨n₁, n₂, hn₁, hn₂, rfl⟩ := hn'.split (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain rfl : n₂ = 0 := (hn₂.congr_family
    (D' := fun _ => shiftedHessian P π δ β) fun t ht => by rw [hlate t ht.1]).eq_zero_of_constant
  obtain ⟨m, hm⟩ := (exists_shiftedPathTerms P π hα 0 hG (continuous_of_isPath hGp) ha hb).2
  obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := hm.split (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨m₃, m₄, hm₃, hm₄, rfl⟩ := hm₂.split (c := 1 - 2 * δ) (by linarith) (by linarith)
  have e1 : m₁ = n₁ := by
    refine (SpectralFlow.IsSpectralFlow.map_of_eigenspace_eq (S := PairFields e) (V := Pair M)
      (toPair (e := e)) (toPair_injective (e := e))
      (T := fun t => (shiftedHessianEnd P π (hG t) (-δ) (-δ)).toPMap ⊤) (fun t μ => ?_)
      (hm₁.congr_family fun t ht => by
        rw [haearly t (by linarith [ht.2]), hbearly t ht.2])).unique hn₁
    rw [← shiftedEnd_eq_shiftedHessianEnd]
    exact eigenspace_shiftedHessian P π δ (hG t) μ
  have e3 : m₃ = 0 := by
    have hcont : ∀ t ∈ Icc (1 / 2 : ℝ) (1 - 2 * δ), ∀ ε > (0 : ℝ),
        ∀ᶠ r in 𝓝[Icc (1 / 2 : ℝ) (1 - 2 * δ)] t, ∀ v,
          ‖F r v - F t v‖ ≤ ε * (‖v‖ + ‖F t v‖) := fun t _ ε hε =>
      ((eventually_norm_shiftedHessianEnd_sub_le P π ha hb hG (continuous_of_isPath hGp) t
        hε).filter_mono nhdsWithin_le_nhds).mono fun r hr v => (hr v).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)
    obtain ⟨l, hl, hzero⟩ := SpectralFlow.exists_isGapLevel_of_injective (T := F)
      (fun t _ => (solvableOperator_shiftedHessianEnd (hG t) (a t) (b t)).toRegularOperator) hcont
      fun t ht => (Submodule.eq_bot_iff _).2 fun v hv => by
        rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul, hlateF t ht.1,
          haearly t ht.2] at hv
        refine hinj (b t) ?_ (hv.trans (map_zero _).symm)
        rw [abs_neg, abs_mul, abs_of_pos hδ0, abs_of_nonneg (le_max_left _ _)]
        exact mul_le_of_le_one_right hδ0.le (max_le zero_le_one (min_le_left _ _))
    have h := (hl.isSpectralFlow (by linarith)).unique hm₃
    rw [hzero _ (right_mem_Icc.2 (by linarith)), hzero _ (left_mem_Icc.2 (by linarith))] at h
    omega
  have e4 : m₄ = d := by
    have h := SpectralFlow.IsSpectralFlow.shift (D := fun t => (F t).toPMap ⊤) (1 - δ)
      (hd.congr_family fun t ht => by
        simp only [hlateF (t + (1 - δ)) (by linarith [ht.1]), a, add_sub_cancel_right,
          max_eq_right ht.1, hblate (t + (1 - δ)) (by linarith [ht.1])])
    rw [show -δ + (1 - δ) = 1 - 2 * δ by ring, show δ + (1 - δ) = (1 : ℝ) by ring] at h
    exact hm₄.unique h
  refine ⟨G, hG, a, b, ha, hb, continuous_of_isPath hGp, hGp.1, hGp.2.1,
    haearly 0 (by linarith), hbearly 0 (by norm_num), ?_, hblate 1 (by norm_num), ?_⟩
  · simp only [a]
    rw [max_eq_right (by linarith)]
    ring
  · rw [show n₁ + 0 + d = n₁ + (0 + d) by ring, ← e1, ← e3, ← e4]
    exact hm₁.append (hm₃.append hm₄)

variable [ConnectedSpace M] {A : ℝ → Form M}

omit [T2Space M] in
/-- **The kernel at a reducible critical point** has dimension three. -/
theorem eigenCount_hessianEnd_of_reducible (hred : HasOnlyTrivialReducible P π)
    (hβ : β ∈ criticalSet P π) (hβi : ¬ IsIrreducible e β) :
    SpectralFlow.eigenCount ((hessianEnd P π hβ.1).toPMap ⊤) {0} = 3 := by
  obtain ⟨g, hg, hgβ⟩ := hred.2.2 β hβ hβi
  have key : ∀ {c : Form M} (hc : IsConnection c),
      finrank ℝ (SpectralFlow.eigenspace (shiftedHessian P π 0 c) 0) =
        SpectralFlow.eigenCount ((hessianEnd P π hc).toPMap ⊤) {0} := fun hc => by
    rw [eigenspace_shiftedHessian P π 0 hc, show shiftedEnd P π 0 hc = hessianEnd P π hc by
      simp [shiftedEnd], SpectralFlow.eigenCount, SpectralFlow.spectralSubspace,
      iSup_singleton]
    exact (Submodule.equivMapOfInjective _ toPair_injective _).finrank_eq.symm
  rw [← key, hgβ, eigenspace_shiftedHessian_gaugeTransform P π 0 hg isConnection_trivial,
    LinearEquiv.finrank_map_eq, key isConnection_trivial,
    eigenCount_hessianEnd_trivial hred.2.1]

/-- **The flow of a trajectory into a critical point** and the dimension of the kernel there add
up to at most minus one, for small shifts. -/
theorem exists_flow_add_crossing_le_neg_one (h : IsFlowLine P π α β A) (hα : α ∈ criticalSet P π)
    (hinjα : Function.Injective (hessianEnd P π hα.1)) (hβ : IsConnection β)
    (hβn : IsNondegenerate P π β) (hreg : IsRegular P π A) (hv : velocity A ≠ 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ γ (n : ℤ), IsPath α β γ →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n →
        n + SpectralFlow.eigenCount ((hessianEnd P π hβ).toPMap ⊤) {0} ≤ -1 := by
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted_of_injective P π hα.1 hinjα
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P π hβ hβn
  obtain ⟨δc, hδc, hcross⟩ := exists_isSpectralFlow_crossing P π hβ hβn
  refine ⟨min (min δa δb) (min δc (1 / 8)), by positivity, fun δ hδ γ n hγ hn => ?_⟩
  obtain ⟨⟨hδA, hδB⟩, hδC, hδ8⟩ :
      (δ ≤ δa ∧ δ ≤ δb) ∧ δ ≤ δc ∧ δ ≤ 1 / 8 := by simpa [le_min_iff] using hδ.2
  have habs : |δ| = δ := abs_of_pos hδ.1
  have hm : Function.Injective (shiftedHessianEnd P π hα.1 δ 0) :=
    hinja δ 0 (by rwa [habs]) (by simpa using hδa.le)
  have hp : Function.Injective (shiftedHessianEnd P π hβ δ 0) :=
    hinjb δ 0 hδ.1.ne' (by rwa [habs]) (by simpa using hδb.le)
  obtain ⟨G, hG, a, b, ha, hb, hGc, hG0, hG1, ha0, hb0, ha1, hb1, hflow⟩ :=
    exists_path_flow_add_crossing P π hα.1 hβ ⟨hδ.1, hδ8⟩
      (fun q hq => hinjb (-δ) q (neg_ne_zero.2 hδ.1.ne') (by rwa [abs_neg, habs])
        (hq.trans hδB)) (hcross δ ⟨hδ.1, hδC⟩) hγ hn
  have hαn : IsNondegenerate P π α := isNondegenerate_of_injective_shifted hα hm
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα.1 hβ hα.1) (p := fun _ => δ) (q := 0)
    (fun j => isBddSmooth_const _ j) (fun j => isBddSmooth_const _ j)
  have hpos := one_le_index_of_isRegular P π h hα.1 hβ hαn hβn hB hm hp hreg hv
  have := hflow.unique (isSpectralFlow_neg_index_path P π h hα.1 hβ hαn hβn hB hm hp hG hGc
    hG0 hG1 ha hb
    (fun u hu => by
      rw [ha0, hb0]
      refine hinja _ _ (abs_le.2 ?_) (abs_le.2 ?_) <;>
        constructor <;> nlinarith [hu.1, hu.2, hδ.1])
    (fun u _ => by
      rw [ha1, hb1, mul_zero, show (1 - u) * δ + u * δ = δ by ring]
      exact hp))
  omega

variable {δ : ℝ} (hred : HasOnlyTrivialReducible P π) (hδ : IsShift P π δ)
  (hα : α ∈ criticalSet P π) (hαi : IsIrreducible e α) (hβ : β ∈ criticalSet P π)
  (hβi : ¬ IsIrreducible e β) (hβn : IsNondegenerate P π β) (h : IsFlowLine P π α β A)
  (hreg : IsRegular P π A)

include hred hδ hα hαi hβ hβi hβn h hreg

/-- **The flow into a reducible critical point** along a regular trajectory from an irreducible
one is at most minus four. -/
theorem flow_le_neg_four_of_reducible {γ : ℝ → Form M} (hγ : IsPath α β γ) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n) : n ≤ -4 := by
  have hv : velocity A ≠ 0 := fun h0 => by
    refine hβi ((?_ : α = β) ▸ hαi)
    funext i x
    have hd : ∀ t, deriv (fun s => A s i x) t = 0 := fun t =>
      congrFun (congrFun (congrArg Prod.snd (congrFun h0 t)) i) x
    obtain ⟨h1, h2⟩ := tendsto_ends_of_isFlowLine h i x
    have hc : (fun s => A s i x) = fun _ => A 0 i x := funext fun s => is_const_of_deriv_eq_zero
      ((contDiff_time (F := fun t => A t i) (h.2.1 i) x).differentiable (by simp)) hd s 0
    rw [hc] at h1 h2
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds h2)
  have hinj : Function.Injective (hessianEnd P π hα.1) := by
    simpa using injective_hessianEnd_sub P π hα.1 hδ ⟨hα, hαi⟩ (c := 0) (left_mem_Icc.2 hδ.1.le)
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_flow_add_crossing_le_neg_one P π h hα hinj hβ.1 hβn hreg hv
  have hdim := eigenCount_hessianEnd_of_reducible P π hred hβ hβi
  have := hle (min δ δ₀) ⟨lt_min hδ.1 hδ₀, min_le_right _ _⟩ γ n hγ
    (isSpectralFlow_shiftedHessian_shift_of_eigenCount P π hγ
      (fun _ hc => eigenCount_shiftedHessian_singleton_of_critical P π hred hc hα)
      (fun _ hc => eigenCount_shiftedHessian_singleton_of_critical P π hred hc hβ) hδ
      (isShift_of_le P π hδ (lt_min hδ.1 hδ₀) (min_le_left _ _)) hn)
  omega

/-- **The potential falls by at least four** along a regular trajectory from an irreducible into
a reducible critical point. -/
theorem four_le_potential_drop_of_reducible {ψ : Form M → ℝ}
    (hψ : ∀ A A' B (n : ℤ), IsPath A A' B →
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n →
        (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = ψ A' - ψ A) :
    4 ≤ ψ α - ψ β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P π β) := by
  have hγ := isPath_segment hα.1 hβ.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hγ
  have h1 : (n : ℝ) ≤ -4 := by
    exact_mod_cast flow_le_neg_four_of_reducible P π hred hδ hα hαi hβ hβi hβn h hreg hγ hn
  linarith [hψ α β _ n hγ hn]

end FarTopology.InstantonClosed

end
