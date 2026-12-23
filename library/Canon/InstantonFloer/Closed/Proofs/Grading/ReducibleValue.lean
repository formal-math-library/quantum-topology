/-
Values of solutions of regular interpolating data at reducible critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.RateDamping
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOnto
import Canon.InstantonFloer.Closed.Proofs.Grading.DampedIndex
import Canon.InstantonFloer.Closed.Proofs.Grading.FlowPotentials

/-!
# Solutions with reducible ends

For regular interpolating data the equation with a damping of constant sign is onto, so its index
is not negative.  With a negative damping the index is the difference of the flows to the ends,
whatever their kind, so the value of every solution is at least zero.  With a positive damping the
kernel at a reducible end of arrival is crossed, so the value of a solution from an irreducible
into a reducible critical point is at least three.  So the pair of potentials exists.

## Main results

* `FarTopology.InstantonClosed.value_nonneg_of_critical`: the value is not negative.
* `FarTopology.InstantonClosed.three_le_value_of_reducible`: three at a reducible arrival.
* `FarTopology.InstantonClosed.exists_isFlowPotentialPair_of_isAdmissible`: the potentials.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A convex combination of two numbers of size at most `b` has size at most `b`. -/
theorem abs_combo_le {p q b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hp : |p| ≤ b) (hq : |q| ≤ b) :
    |(1 - u) * p + u * q| ≤ b :=
  abs_le.2 ⟨(le_min (abs_le.1 hp).1 (abs_le.1 hq).1).trans
      (Convex.min_le_combo p q (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)),
    (Convex.combo_le_max p q (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)).trans
      (max_le (abs_le.1 hp).2 (abs_le.1 hq).2)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hreg : H.IsRegular)
  {α β : Form M} (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π')
  (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P' π' β) {A : ℝ → Form M}
  (hflow : H.IsFlowLine α β A)

include hM hreg hαn hβn hflow in
/-- **The indices at the two ends of an onto damped equation** add up to at least zero, the second
read in the fields of the second frame. -/
theorem exists_index_add_nonneg {d : ℝ → ℝ} {dm dp : ℝ} (hd : ∀ j, IsBddSmooth j d)
    (hdm : ∀ t, t ≤ -2 → d t = dm) (hdp : ∀ t, 2 ≤ t → d t = dp)
    (hrate : ∀ t x, deriv d t ≤ d t * (pathVelocity e H.frame t x).trace)
    (hαi : Function.Injective (shiftedHessianEnd P π hα.1 dm 0))
    (hβi : Function.Injective (shiftedHessianEnd P' π' hβ.1 dp 0)) :
    ∃ c₀ > 0, ∀ c ∈ Ioc (0 : ℝ) c₀,
      ∃ (B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
        (B₂ : ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e'))),
        Tendsto B₁ atBot (𝓝 (shiftedEndTerm P π hα.1 dm)) ∧
        Tendsto B₁ atTop (𝓝 (c • ContinuousLinearMap.id ℝ _)) ∧
        Tendsto B₂ atBot (𝓝 (c • ContinuousLinearMap.id ℝ _)) ∧
        Tendsto B₂ atTop (𝓝 (shiftedEndTerm P' π' hβ.1 dp)) ∧
        0 ≤ Cylinder.index toCompletion
            (-(toCompletion ∘ₗ extendedHessianEnd (e := e) isConnection_trivial)) B₁ +
          Cylinder.index toCompletion
            (-(toCompletion ∘ₗ extendedHessianEnd (e := e') isConnection_trivial)) B₂ := by
  obtain ⟨B, C, κ, hκ, hB, hm, hp, htm, htp⟩ :=
    exists_dampedPath H hflow hα.1 hβ.1 hd hdm hdp
  have htop := (isRegularSolution_iff H hflow hB hκ hm hp hαn hβn hαi hβi hd hrate hM).1
    fun w hw => hreg α hα β hβ A hflow w hw
  obtain ⟨c₀, hc₀, hadd⟩ := exists_pathIndex_damped_eq_add H hM hαn hβn hαi hβi htm htp
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨B₂, h2m, h2p, hcong⟩ := exists_index_movingHessian_eq e (H.frame_right 1 le_rfl)
    (tendsto_stepPath (c • ContinuousLinearMap.id ℝ _)
      (movedTerm e e' isConnection_trivial (shiftedEndTerm P' π' hβ.1 dp))).1
    (tendsto_stepPath _ _).2 (Lm' := c • ContinuousLinearMap.id ℝ _)
    (Lp' := shiftedEndTerm P' π' hβ.1 dp) (fun v => by simp)
    fun v => movedTerm_trivial_coe e e' _ v
  refine ⟨_, B₂, (tendsto_stepPath _ _).1, (tendsto_stepPath _ _).2, h2m, h2p, ?_⟩
  rw [← hcong, ← hadd c hc, pathIndex, htop,
    Module.finrank_zero_of_subsingleton (M := _ ⧸ _), Nat.cast_zero, sub_zero]
  exact Nat.cast_nonneg _

variable (hred : HasOnlyTrivialReducible P π) (hred' : HasOnlyTrivialReducible P' π')
  (hπ : IsSmall P π) (hπ' : IsSmall P' π') {δ δ' : ℝ} (hδ : IsShift P π δ)
  (hδ' : IsShift P' π' δ') {f f' : Form M → ℝ}
  (hadd : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') = f A' - f A)
  (hadd' : ∀ A A' C (n : ℤ), IsPath A A' C →
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
      (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') = f' A' - f' A)
  (hnorm : f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0)

include hred in
omit [ConnectedSpace M] in
/-- The flow from the trivial connection to a critical point does not depend on the shift. -/
theorem isSpectralFlow_shiftedHessian_shift_to_critical (hα : α ∈ criticalSet P π) {γ : ℝ → Form M}
    (hγ : IsPath 0 α γ) {c : ℝ} (hδ : IsShift P π δ) (hc : IsShift P π c) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (γ t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π c (γ t)) 0 1 n :=
  isSpectralFlow_shiftedHessian_shift_of_eigenCount P π hγ
    (fun _ h => eigenCount_shiftedHessian_singleton P π h isConnection_trivial (.inl rfl))
    (fun _ h => eigenCount_shiftedHessian_singleton_of_critical P π hred h hα) hδ hc hn

include hM hreg hαn hβn hflow hred hred' hπ hπ' hδ hδ' hadd hadd' hnorm hα hβ

/-- **The value is not negative** for a solution of regular data between any critical points. -/
theorem value_nonneg_of_critical :
    0 ≤ f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) := by
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted P π hα.1 hαn
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P' π' hβ.1 hβn
  obtain ⟨d, dm, dp, hd, hdm, hdp, hrate, hsm, ham, hsp, hap⟩ :=
    exists_rateDamping H (σ := -1) (.inr rfl) (lt_min hδa hδb)
  replace hsm : dm < 0 := by linarith
  replace hsp : dp < 0 := by linarith
  rw [le_min_iff] at ham hap
  obtain ⟨c₀, hc₀, hsum⟩ := exists_index_add_nonneg H hM hreg hα hβ hαn hβn hflow hd hdm hdp hrate
    (hinja dm 0 hsm.ne ham.1 (by simpa using hδa.le))
    (hinjb dp 0 hsp.ne hap.2 (by simpa using hδb.le))
  obtain ⟨c₁, hc₁, hl⟩ := exists_shift_gap P π hπ hδ
  obtain ⟨c₂, hc₂, hr⟩ := exists_shift_gap P' π' hπ' hδ'
  set c := min (min c₀ (min c₁ c₂)) (min δa δb)
  have hc : 0 < c := lt_min (lt_min hc₀ (lt_min hc₁ hc₂)) (lt_min hδa hδb)
  obtain ⟨⟨hcc₀, hcc₁, hcc₂⟩, hca, hcb⟩ :
      (c ≤ c₀ ∧ c ≤ c₁ ∧ c ≤ c₂) ∧ c ≤ δa ∧ c ≤ δb := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨hcs, hgap⟩ := hl c ⟨hc, hcc₁⟩
  obtain ⟨hcs', hgap'⟩ := hr c ⟨hc, hcc₂⟩
  have hC := isPath_segment (M := M) isConnection_trivial hα.1
  have hC' := isPath_segment (M := M) isConnection_trivial hβ.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P' π' δ' hC'
  obtain ⟨B₁, B₂, h1m, h1p, h2m, h2p, h0⟩ := hsum c ⟨hc, hcc₀⟩
  have hneg : ∀ {p b : ℝ}, p < 0 → |p| ≤ b → c ≤ b → ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) * p + u * -c ≠ 0 ∧ |(1 - u) * p + u * -c| ≤ b ∧ |u * -c| ≤ b := by
    intro p b hp hpb hcb u hu
    have hcn : |-c| ≤ b := by rwa [abs_neg, abs_of_pos hc]
    refine ⟨ne_of_lt ((Convex.combo_le_max p (-c) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)).trans_lt (max_lt hp (neg_lt_zero.2 hc))), abs_combo_le hu hpb hcn, ?_⟩
    simpa using abs_combo_le hu (p := 0) (by simpa using hc.le.trans hcb) hcn
  rw [index_damped_leave P π hα.1 hgap
    (fun u hu => by
      obtain ⟨h, h', h''⟩ := hneg hsm ham.1 hca u hu
      exact hinja _ _ h h' h'') h1m h1p hC
      (isSpectralFlow_shiftedHessian_shift_to_critical hred hα hC hδ hcs hn),
    index_damped_arrive P' π' hgap' hβ.1 rfl h2m h2p hC'.2.2.1 (continuous_of_isPath hC') hC'.1
      hC'.2.1 continuous_const continuous_const rfl rfl
      (fun u hu => by
        obtain ⟨h, h', h''⟩ := hneg hsp hap.2 hcb u hu
        exact hinjb _ _ h h' h'')
      (isSpectralFlow_shiftedHessianEnd_of_shiftedHessian P' π' hC'
        (isSpectralFlow_shiftedHessian_shift_to_critical hred' hβ hC' hδ' hcs' hn'))] at h0
  rw [← flow_sub_eq_potential hadd hadd' hnorm hC hC' hn hn']
  exact_mod_cast (show (0 : ℤ) ≤ n - n' by omega)

/-- **The value is at least three** for a solution of regular data from an irreducible into a
reducible critical point. -/
theorem three_le_value_of_reducible (hαi : IsIrreducible e α) (hβi : ¬ IsIrreducible e' β) :
    3 ≤ f α - f' β + 8 * (perturbedChernSimons P π α - perturbedChernSimons P' π' β) := by
  obtain ⟨δa, hδa, hinja⟩ := exists_injective_shifted_of_injective P π hα.1 (by
    simpa using injective_hessianEnd_sub P π hα.1 hδ ⟨hα, hαi⟩ (c := 0) (left_mem_Icc.2 hδ.1.le))
  obtain ⟨δb, hδb, hinjb⟩ := exists_injective_shifted P' π' hβ.1 hβn
  obtain ⟨δc, hδc, hcross⟩ := exists_isSpectralFlow_crossing P' π' hβ.1 hβn
  obtain ⟨d, dm, dp, hd, hdm, hdp, hrate, hsm, ham, hsp, hap⟩ :=
    exists_rateDamping H (σ := 1) (.inl rfl) (lt_min hδa hδb)
  rw [one_mul] at hsm hsp
  rw [le_min_iff] at ham hap
  obtain ⟨c₀, hc₀, hsum⟩ := exists_index_add_nonneg H hM hreg hα hβ hαn hβn hflow hd hdm hdp hrate
    (hinja dm 0 ham.1 (by simpa using hδa.le))
    (hinjb dp 0 hsp.ne' hap.2 (by simpa using hδb.le))
  obtain ⟨c₁, hc₁, hl⟩ := exists_shift_gap P π hπ hδ
  obtain ⟨c₂, hc₂, hr⟩ := exists_shift_gap P' π' hπ' hδ'
  set c := min (min c₀ (min c₁ c₂)) (min (min δa δb) (min δc (1 / 8)))
  have hc : 0 < c := by positivity
  obtain ⟨⟨hcc₀, hcc₁, hcc₂⟩, ⟨hca, hcb⟩, hcc, hc8⟩ :
      (c ≤ c₀ ∧ c ≤ c₁ ∧ c ≤ c₂) ∧ (c ≤ δa ∧ c ≤ δb) ∧ c ≤ δc ∧ c ≤ 1 / 8 := by
    rw [← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff, ← le_min_iff]
  obtain ⟨hcs, hgap⟩ := hl c ⟨hc, hcc₁⟩
  obtain ⟨hcs', hgap'⟩ := hr c ⟨hc, hcc₂⟩
  have hC := isPath_segment (M := M) isConnection_trivial hα.1
  have hC' := isPath_segment (M := M) isConnection_trivial hβ.1
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hC
  obtain ⟨n', hn'⟩ := exists_isSpectralFlow_shiftedHessian P' π' δ' hC'
  obtain ⟨B₁, B₂, h1m, h1p, h2m, h2p, h0⟩ := hsum c ⟨hc, hcc₀⟩
  obtain ⟨G, hG, a, b, ha, hb, hGc, hG0, hG1, ha0, hb0, ha1, hb1, hflow'⟩ :=
    exists_path_flow_add_crossing P' π' isConnection_trivial hβ.1 ⟨hc, hc8⟩
      (fun q hq => hinjb (-c) q (neg_ne_zero.2 hc.ne') (by rwa [abs_neg, abs_of_pos hc])
        (hq.trans hcb)) (hcross c ⟨hc, hcc⟩) hC'
      (isSpectralFlow_shiftedHessian_shift_to_critical hred' hβ hC' hδ' hcs' hn')
  rw [index_damped_leave P π hα.1 hgap
    (fun u hu => by
      have hcn : |-c| ≤ δa := by rwa [abs_neg, abs_of_pos hc]
      exact hinja _ _ (abs_combo_le hu ham.1 hcn)
        (by simpa using abs_combo_le hu (p := 0) (by simpa using hδa.le) hcn))
      h1m h1p hC (isSpectralFlow_shiftedHessian_shift_to_critical hred hα hC hδ hcs hn),
    index_damped_arrive P' π' hgap' hβ.1 rfl h2m h2p hG hGc hG0 hG1 ha hb ha0 hb0
      (fun u hu => by
        rw [ha1, hb1, mul_zero]
        exact hinjb _ _ (ne_of_gt ((lt_min hsp hc).trans_le (Convex.min_le_combo dp c
            (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))))
          (abs_combo_le hu hap.2 (by rwa [abs_of_pos hc])) (by simpa using hδb.le)) hflow',
    eigenCount_hessianEnd_of_reducible P' π' hred' hβ hβi] at h0
  rw [← flow_sub_eq_potential hadd hadd' hnorm hC hC' hn hn']
  exact_mod_cast (show (3 : ℤ) ≤ n - n' by omega)

omit hM hreg hα hβ hαn hβn hflow hred hred' hπ hπ' hδ hδ' hadd hadd' hnorm

include hM hreg in
/-- **The values of solutions with a reducible end** in normalised potentials of admissible ends. -/
theorem values_with_reducible_end (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') :
    ∀ δ δ', IsShift P π δ → IsShift P' π' δ' → ∀ f f' : Form M → ℝ,
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P π A - perturbedChernSimons P π A') =
            f A' - f A) →
      (∀ A A' C (n : ℤ), IsPath A A' C →
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P' π' δ' (C t)) 0 1 n →
          (n : ℝ) + 8 * (perturbedChernSimons P' π' A - perturbedChernSimons P' π' A') =
            f' A' - f' A) →
      f 0 + 8 * perturbedChernSimons P π 0 = f' 0 + 8 * perturbedChernSimons P' π' 0 →
      ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
        (¬ IsIrreducible e p → 0 ≤
          f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q)) ∧
        (IsIrreducible e p → ¬ IsIrreducible e' q → 1 ≤
          f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q)) :=
  fun _ _ hδ hδ' _ _ hadd hadd' hnorm p hp q hq _ hw =>
    have hr := hasOnlyTrivialReducible_of_isAdmissible hπ
    have hr' := hasOnlyTrivialReducible_of_isAdmissible hπ'
    ⟨fun _ => value_nonneg_of_critical H hM hreg hp hq (hπ.2.1 p hp) (hπ'.2.1 q hq) hw hr hr'
        hπ.1 hπ'.1 hδ hδ' hadd hadd' hnorm,
      fun hpi hqi => (show (1 : ℝ) ≤ 3 by norm_num).trans
        (three_le_value_of_reducible H hM hreg hp hq (hπ.2.1 p hp) (hπ'.2.1 q hq) hw hr hr'
          hπ.1 hπ'.1 hδ hδ' hadd hadd' hnorm hpi hqi)⟩

include hM hreg in
/-- **The pair of potentials exists** for admissible ends and regular data. -/
theorem exists_isFlowPotentialPair_of_isAdmissible (hπ : IsAdmissible P π)
    (hπ' : IsAdmissible P' π') : ∃ f f' : Form M → ℝ, IsFlowPotentialPair H f f' :=
  exists_isFlowPotentialPair hM hπ hπ' hreg (values_with_reducible_end H hM hreg hπ hπ')

end FarTopology.InstantonClosed

end
