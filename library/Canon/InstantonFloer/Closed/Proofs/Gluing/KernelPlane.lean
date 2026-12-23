/-
The plane of kernel vectors along paths near a regular trajectory of index two.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FlowLineRegular
import Canon.InstantonFloer.Closed.Proofs.Gluing.BorderedPathKernel
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingSides
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BorderedLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SliceDecay
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Planes of kernel vectors near a trajectory

Along a regular trajectory with a plane of kernel vectors two pairings with fields over intervals
of times border the linearised equation in square mean.  The same pairings border it along all
paths which are uniformly near, with the same ends or with a late end moved nearby, and the
kernel vectors with given pairings depend continuously on the path in square mean, uniformly in
the time.  On the velocity of a trajectory the pairings are those of two differences of its
points, so they are continuous for uniform nearness.

## Main results

* `FarTopology.InstantonClosed.intervalPairing_velocity`: the pairing of a velocity.
* `FarTopology.InstantonClosed.exists_separatingPairings`,
  `FarTopology.InstantonClosed.exists_borderedPlane`: the pairings at a trajectory.
* `FarTopology.InstantonClosed.exists_radius_kernelPlane`: the planes along nearby paths.
* `FarTopology.InstantonClosed.exists_radius_norm_kernel_sub_le`: their continuity.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- **A plane of solutions bordered by a pair of functionals** which separate it. -/
theorem exists_borderedInverse_pair (hA : ∀ φ, Continuous fun t => A t φ)
    {B : ℝ →ᵇ (H →L[ℝ] H)} (honto : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i A B f v)
    {j k : ℝ →ᵇ H} (hj : IsWeakPath i A B 0 j) (hk : IsWeakPath i A B 0 k)
    (hker : ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → ∃ a b : ℝ, v = a • j + b • k)
    (Q : (ℝ →ᵇ H) →L[ℝ] ℝ × ℝ) (hdet : (Q j).1 * (Q k).2 - (Q j).2 * (Q k).1 ≠ 0) :
    ∃ R : (ℝ →ᵇ H) × (ℝ × ℝ) →L[ℝ] (ℝ →ᵇ H),
      ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A B w.1 v ∧ Q v = w.2) ↔ v = R w := by
  set D := (Q j).1 * (Q k).2 - (Q j).2 * (Q k).1 with hD
  refine exists_borderedInverse_of_solutions hA honto Q fun y =>
    ⟨((y.1 * (Q k).2 - y.2 * (Q k).1) / D) • j + (((Q j).1 * y.2 - (Q j).2 * y.1) / D) • k,
      ⟨by simpa [Pi.smul_def] using (hj.smul _).add (hk.smul _), Prod.ext ?_ ?_⟩,
      fun u ⟨hu, huQ⟩ => ?_⟩
  · simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    rw [hD]
    ring
  · simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    rw [hD]
    ring
  · obtain ⟨a, b, rfl⟩ := hker u hu
    subst huQ
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    congr 1 <;> congr 1 <;> field_simp <;> rw [hD] <;> ring

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Two independent vectors are not related. -/
theorem sub_smul_ne_zero {v k : S} (h : LinearIndependent ℝ ![v, k]) (r : ℝ) :
    k - r • v ≠ 0 := fun h0 =>
  one_ne_zero (LinearIndependent.pair_iff.1 h (-r) 1 (by rw [← h0]; module)).2

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

omit [ConnectedSpace M] in
/-- **The pairing of a velocity over an interval** is that of the difference of the points. -/
theorem intervalPairing_velocity (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    (φ : PairFields e) (a b : ℝ) {u : sectionsSubmodule e} (hu : (u : PairPath M) = velocity A) :
    ∫ s in a..b, ⟪boundedFields isConnection_trivial u s, (φ : Completion (PairFields e))⟫ =
      l2Inner e (A b) (toPair φ).2 - l2Inner e (A a) (toPair φ).2 := by
  obtain ⟨-, -, hφ⟩ := isSmoothPair_toPair φ
  have hw : IsSmoothPath fun _ : ℝ => (toPair φ).2 := fun i => (hφ i).1.comp contMDiff_snd
  have hd : ∀ s, HasDerivAt (fun r => l2Inner e (A r) (toPair φ).2)
      ⟪boundedFields isConnection_trivial u s, (φ : Completion (PairFields e))⟫ s := fun s => by
    refine (hasDerivAt_l2Inner e h.2.1 hw s).congr_deriv ?_
    show _ = ⟪((smoothField e ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩ s : PairFields e) :
      Completion (PairFields e)), _⟫
    rw [Completion.inner_coe, inner_eq_integral_pairInner, toPair_smoothField]
    simp [l2Inner, pairInner, hu, velocity, formVelocity]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((boundedFields isConnection_trivial u).continuous.inner
      continuous_const).intervalIntegrable a b)

omit [ConnectedSpace M] in
/-- A section that does not vanish pairs positively with a field over an interval. -/
theorem exists_intervalPairing_pos {u : sectionsSubmodule e} (hu : u ≠ 0) :
    ∃ (φ : PairFields e) (a b : ℝ), a ≤ b ∧ 0 <
      ∫ s in a..b, ⟪boundedFields isConnection_trivial u s, (φ : Completion (PairFields e))⟫ := by
  set v := boundedFields isConnection_trivial u
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (injective_boundedFields isConnection_trivial (by
      rw [map_zero]; exact BoundedContinuousFunction.ext h))
  refine ⟨smoothField e ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩ t, ?_⟩
  have hw : (smoothField e ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩ t :
    Completion (PairFields e)) = v t := rfl
  have hc : Continuous fun s => ⟪v s, v t⟫ := v.continuous.inner continuous_const
  obtain ⟨η, hη, hpos⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto t).eventually (lt_mem_nhds (real_inner_self_pos.2 ht)))
  refine ⟨t, t + η / 2, by linarith, ?_⟩
  rw [hw]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun s hs => hpos ?_) (by linarith)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The pairing of a form with a continuous one moves little with a uniformly small move. -/
theorem exists_l2Inner_sub_le {w : Form M} (hw : ∀ i, Continuous (w i)) :
    ∃ K, 0 ≤ K ∧ ∀ (a b : Form M) (δ : ℝ), (∀ i, Continuous (a i)) → (∀ i, Continuous (b i)) →
      0 ≤ δ → (∀ i x, ‖a i x - b i x‖ ≤ δ) → |l2Inner e a w - l2Inner e b w| ≤ K * δ := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : MeasureTheory.IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  choose C hC using fun i => (isCompact_univ (X := M)).exists_bound_of_continuousOn
    (hw i).continuousOn
  have hwK : ∀ i x, ‖w i x‖ ≤ ∑ i, |C i| := fun i x => (hC i x (mem_univ x)).trans
    ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))
  refine ⟨3 * (∑ i, |C i|) * (Manifold.frameVolume e.toFun).real univ, by positivity,
    fun a b δ ha hb hδ hab => ?_⟩
  have hsub : l2Inner e a w - l2Inner e b w = l2Inner e (a - b) w := by
    rw [l2Inner, l2Inner, ← MeasureTheory.integral_sub (integrable_inner_forms e ha hw)
      (integrable_inner_forms e hb hw)]
    simp [l2Inner, inner_sub_left]
  rw [hsub]
  exact (abs_l2Inner_le hδ (fun i x => hab i x) hwK).trans_eq (by ring)

omit [ConnectedSpace M] in
/-- The term of an end is symmetric. -/
theorem inner_endTerm_comm {c : Form M} (hc : IsConnection c)
    (x y : Completion (PairFields e)) :
    ⟪endTerm P π hc x, y⟫ = ⟪x, endTerm P π hc y⟫ := by
  refine Completion.induction_on₂ x y
    (isClosed_eq (((endTerm P π hc).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((endTerm P π hc).continuous.comp continuous_snd))) fun u v => ?_
  rw [endTerm_coe, endTerm_coe, Completion.inner_coe, Completion.inner_coe, inner_sub_left,
    inner_sub_right, isSymmetric_extendedHessianEnd isConnection_trivial u v,
    isSymmetric_hessianEnd P π hc u v]

omit [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The ends of two paths are as near as the paths are. -/
theorem norm_end_sub_le {q : Form M} {A' : ℝ → Form M} (h : IsEndPath e α β A)
    (h' : IsEndPath e α q A') {ρ : ℝ} (hρ : ∀ t i x, ‖A' t i x - A t i x‖ ≤ ρ) :
    ∀ i x, ‖q i x - β i x‖ ≤ ρ := fun i x => le_of_forall_pos_le_add fun η hη => by
  obtain ⟨t, h1, h2⟩ := ((eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop h.2.2.2 (half_pos hη)).and
    (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h'.2.2.2
      (half_pos hη))).exists
  have h3 := norm_sub_le_norm_sub_add_norm_sub (q i x) (A' t i x) (β i x)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (A' t i x) (A t i x) (β i x)
  have h5 := h2 i x
  rw [norm_sub_rev] at h5
  linarith [h1 i x, hρ t i x]

variable {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

omit [ConnectedSpace M] in
/-- A pairing over an interval moves little on velocities with the trajectories. -/
theorem exists_pairing_velocity_sub_le (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    {φ : PairFields e} {a b : ℝ} {Q₀ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ}
    (hQ : ∀ w, Q₀ w = ∫ s in a..b, ⟪w s, (φ : Completion (PairFields e))⟫)
    {v : sectionsSubmodule e} (hv : (v : PairPath M) = velocity A) :
    ∃ K, 0 ≤ K ∧ ∀ {α' β' : Form M} {A' : ℝ → Form M},
      InstantonFloer.Closed.IsFlowLine P π α' β' A' → ∀ v' : sectionsSubmodule e,
        (v' : PairPath M) = velocity A' → ∀ δ, 0 ≤ δ → (∀ t i x, ‖A' t i x - A t i x‖ ≤ δ) →
          |Q₀ (boundedFields isConnection_trivial v') -
            Q₀ (boundedFields isConnection_trivial v)| ≤ K * δ := by
  obtain ⟨K, hK, hle⟩ := exists_l2Inner_sub_le (e := e) (w := (toPair φ).2) fun i =>
    ((isSmoothPair_toPair φ).2.2 i).1.continuous
  refine ⟨2 * K, by positivity, fun {α' β' A'} h' v' hv' δ hδ hn => ?_⟩
  rw [hQ, hQ, intervalPairing_velocity h _ _ _ hv, intervalPairing_velocity h' _ _ _ hv',
    sub_sub_sub_comm]
  have hcont : ∀ {z : ℝ → Form M}, IsSmoothPath z → ∀ t i, Continuous (z t i) := fun hz t i =>
    (contMDiff_slice (hz i) t).continuous
  refine (abs_sub _ _).trans ((add_le_add
    (hle _ _ _ (hcont h'.2.1 b) (hcont h.2.1 b) hδ (hn b))
    (hle _ _ _ (hcont h'.2.1 a) (hcont h.2.1 a) hδ (hn a))).trans_eq (by ring))

omit [ConnectedSpace M] in
/-- A pairing positive on a given section moves little on velocities with the trajectories. -/
theorem exists_pairing_pos (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    {v : sectionsSubmodule e} (hv : (v : PairPath M) = velocity A) {u : sectionsSubmodule e}
    (hu : u ≠ 0) :
    ∃ Q₀ : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ,
      0 < Q₀ (boundedFields isConnection_trivial u) ∧
      ∃ K, 0 ≤ K ∧ ∀ {α' β' : Form M} {A' : ℝ → Form M},
        InstantonFloer.Closed.IsFlowLine P π α' β' A' → ∀ v' : sectionsSubmodule e,
          (v' : PairPath M) = velocity A' → ∀ δ, 0 ≤ δ → (∀ t i x, ‖A' t i x - A t i x‖ ≤ δ) →
            |Q₀ (boundedFields isConnection_trivial v') -
              Q₀ (boundedFields isConnection_trivial v)| ≤ K * δ := by
  obtain ⟨φ, a, b, hab, hpos⟩ := exists_intervalPairing_pos hu
  obtain ⟨Q₀, hQ₀, -⟩ := exists_intervalPairing (φ : Completion (PairFields e)) hab
  exact ⟨Q₀, (hQ₀ _).symm ▸ hpos, exists_pairing_velocity_sub_le h hQ₀ hv⟩

omit [ConnectedSpace M] in
/-- **Two pairings separate a plane with the velocity**, and on velocities they move little with
the trajectories. -/
theorem exists_separatingPairings (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    {v k : sectionsSubmodule e} (hv : (v : PairPath M) = velocity A)
    (hind : LinearIndependent ℝ ![v, k]) :
    ∃ Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ × ℝ,
      (Q (boundedFields isConnection_trivial v)).1 * (Q (boundedFields isConnection_trivial k)).2 -
        (Q (boundedFields isConnection_trivial v)).2 *
          (Q (boundedFields isConnection_trivial k)).1 ≠ 0 ∧
      ∃ K, 0 ≤ K ∧ ∀ {α' β' : Form M} {A' : ℝ → Form M},
        InstantonFloer.Closed.IsFlowLine P π α' β' A' → ∀ v' : sectionsSubmodule e,
          (v' : PairPath M) = velocity A' → ∀ δ, 0 ≤ δ → (∀ t i x, ‖A' t i x - A t i x‖ ≤ δ) →
            ‖Q (boundedFields isConnection_trivial v') -
              Q (boundedFields isConnection_trivial v)‖ ≤ K * δ := by
  obtain ⟨Q₀, hpos₀, K₀, hK₀, hle₀⟩ := exists_pairing_pos h hv (u := v) (hind.ne_zero 0)
  obtain ⟨Q₁, hpos₁, K₁, hK₁, hle₁⟩ := exists_pairing_pos h hv (sub_smul_ne_zero hind
    (Q₀ (boundedFields isConnection_trivial k) / Q₀ (boundedFields isConnection_trivial v)))
  rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at hpos₁
  refine ⟨Q₀.prod Q₁, ((mul_pos hpos₀ hpos₁).trans_eq ?_).ne', max K₀ K₁,
    hK₀.trans (le_max_left _ _), fun {α' β' A'} h' v' hv' δ hδ hn => ?_⟩
  · simp only [ContinuousLinearMap.prod_apply]
    field_simp [hpos₀.ne']
  · rw [Prod.norm_def]
    exact max_le ((hle₀ h' v' hv' δ hδ hn).trans (by gcongr; exact le_max_left _ _))
      ((hle₁ h' v' hv' δ hδ hn).trans (by gcongr; exact le_max_right _ _))

/-- Every bounded right hand side is reached along a regular trajectory. -/
theorem exists_isWeakPath_of_isRegular (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    (hreg : IsRegular P π A) {hα : IsConnection α} {hβ : IsConnection β}
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hB : ∀ t, B t = endTerm P π (h.1 t))
    (f : ℝ →ᵇ Completion (PairFields e)) :
    ∃ u : ℝ →ᵇ Completion (PairFields e), IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      B f u := by
  obtain ⟨B', hB', hK, κ, hκ, C, hp, hm⟩ :=
    exists_endTermPath (P := P) (π := π) (isEndPath_of_isFlowLine h) hα hβ
  obtain rfl : B' = B := DFunLike.ext _ _ fun t => (hB' t).trans (hB t).symm
  have hend : ∀ {c : Form M} (hc : IsConnection c)
      (Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd isConnection_trivial u -
        hessianEnd P π hc u : PairFields e) : Completion (PairFields e))) →
      Bc = endTerm P π hc := fun {c} hc Bc hBc => ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe Bc.continuous (endTerm P π hc).continuous fun u => by
      rw [hBc, endTerm_coe])
  exact (Submodule.eq_top_iff'.1 (rightHandSides_eq_top_of_isRegular isConnection_trivial h hα hβ
    hreg hinjα hinjβ hK (fun t x y => by rw [hB]; exact inner_endTerm_comm (h.1 t) x y)
    (linearizedOperator_eq_endTerm h.1) hκ
    (fun Bc hBc t ht => by rw [hend hβ Bc hBc]; exact hp t ht)
    (fun Bc hBc t ht => by rw [hend hα Bc hBc]; exact hm t ht))) f

/-- Bounded solutions of the homogeneous equation are kernel sections. -/
theorem exists_kernel_section (h : IsEndPath e α β A) {hα : IsConnection α} {hβ : IsConnection β}
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hB : ∀ t, B t = endTerm P π (h.1 t))
    {u : ℝ →ᵇ Completion (PairFields e)} (hu : IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      B (0 : ℝ →ᵇ Completion (PairFields e)) u) :
    ∃ w : sectionsSubmodule e, boundedFields isConnection_trivial w = u ∧
      linearizedOperator P π A w = 0 := by
  obtain ⟨B', hB', hK, κ, hκ, C, hp, hm⟩ := exists_endTermPath (P := P) (π := π) h hα hβ
  obtain rfl : B' = B := DFunLike.ext _ _ fun t => (hB' t).trans (hB t).symm
  obtain ⟨μp, hgp⟩ := exists_isEndGap_endTerm P π hβ hinjβ
  obtain ⟨μm, hgm⟩ := exists_isEndGap_endTerm P π hα hinjα
  obtain ⟨w, hw, hDw⟩ := hK.exists_section_of_isWeak isConnection_trivial
    (linearizedOperator_eq_endTerm h.1) hκ hp hm hgp hgm 0 u (by
      rw [map_zero]
      exact hu)
  exact ⟨w, hw, by simpa using hDw⟩

/-- **A pairing which separates the plane borders the equation** at a regular trajectory. -/
theorem exists_borderedPlane (h : InstantonFloer.Closed.IsFlowLine P π α β A)
    (hreg : IsRegular P π A) {hα : IsConnection α} {hβ : IsConnection β}
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hB : ∀ t, B t = endTerm P π (h.1 t))
    {v k : sectionsSubmodule e} (hv : (v : PairPath M) = velocity A)
    (hk : linearizedOperator P π A k = 0)
    (hspan : ∀ u : sectionsSubmodule e, linearizedOperator P π A u = 0 →
      ∃ r s : ℝ, u = r • v + s • k)
    (Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ × ℝ)
    (hdet : (Q (boundedFields isConnection_trivial v)).1 *
        (Q (boundedFields isConnection_trivial k)).2 -
      (Q (boundedFields isConnection_trivial v)).2 *
        (Q (boundedFields isConnection_trivial k)).1 ≠ 0) :
    ∃ R : (ℝ →ᵇ Completion (PairFields e)) × (ℝ × ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e)),
      ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
        (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
          B w.1 u ∧ Q u = w.2) ↔ u = R w := by
  have hE := isEndPath_of_isFlowLine h
  have hweak : ∀ {u : sectionsSubmodule e}, linearizedOperator P π A u = 0 →
      IsWeakPath toCompletion
        (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B (0 : ℝ →ᵇ _) (boundedFields isConnection_trivial u) :=
    fun hu => isWeak_boundedFields_of_kernel hE hα hβ hB hu
  refine exists_borderedInverse_pair (fun _ => continuous_const)
    (exists_isWeakPath_of_isRegular h hreg hinjα hinjβ hB)
    (hweak (by rw [hv]; exact linearizedOperator_velocity h)) (hweak hk) (fun u hu => ?_) Q hdet
  obtain ⟨w, rfl, hw⟩ := exists_kernel_section hE hinjα hinjβ hB hu
  obtain ⟨a, b, rfl⟩ := hspan w hw
  exact ⟨a, b, by rw [map_add, map_smul, map_smul]⟩

variable {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ × ℝ}
  {R : (ℝ →ᵇ Completion (PairFields e)) × (ℝ × ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}

variable {A' : ℝ → Form M} {q : Form M}
  {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- **The planes of kernel vectors of a bordered path**: every value of the pairings has one
kernel vector, and two independent values give framings by the evaluations which separate
them. -/
theorem kernelPlane_of_bordered (h' : IsEndPath e α q A') {hα : IsConnection α}
    {hq : IsConnection q} (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjq : Function.Injective (hessianEnd P π hq)) (hB' : ∀ t, B' t = endTerm P π (h'.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B' w.1 u ∧ Q u = w.2) ↔ u = R w) :
    (∀ y, ∃ u : sectionsSubmodule e, linearizedOperator P π A' u = 0 ∧
      Q (boundedFields isConnection_trivial u) = y) ∧
    ∀ u₀ u₁ : sectionsSubmodule e, linearizedOperator P π A' u₀ = 0 →
      linearizedOperator P π A' u₁ = 0 →
      (Q (boundedFields isConnection_trivial u₀)).1 *
          (Q (boundedFields isConnection_trivial u₁)).2 -
        (Q (boundedFields isConnection_trivial u₀)).2 *
          (Q (boundedFields isConnection_trivial u₁)).1 ≠ 0 →
      ∀ q' : Fin 2 → PairPath M → ℝ, (∀ i, q' i ∈ evalForms M) →
        q' 0 u₀ * q' 1 u₁ - q' 1 u₀ * q' 0 u₁ ≠ 0 →
        IsPathFraming e (fun t => hessian P π (A' t))
          ⟨0, 2, Fin.elim0, fun w i => q' i w, 0⟩ := by
  obtain ⟨⟨K, hK⟩, hker, honto⟩ := exists_kernelMap_of_bordered h' hinjα hinjq hB' hR
  refine ⟨fun y => ⟨K y, (hK y).2, ?_⟩, fun u₀ u₁ hu₀ hu₁ hy q' hq' hdet => ?_⟩
  · rw [(hK y).1]
    exact ((hR (0, y) _).2 rfl).2
  have huniq : ∀ u : sectionsSubmodule e, linearizedOperator P π A' u = 0 →
      u = K (Q (boundedFields isConnection_trivial u)) := fun u hu =>
    injective_boundedFields isConnection_trivial (by
      rw [(hK _).1]
      exact (hR (0, _) _).1 ⟨isWeak_boundedFields_of_kernel h' hα hq hB' hu, rfl⟩)
  refine isPathFraming_two_of_det_ne_zero ?_ (fun f hf => ?_) hq'
    (sectionsSubmodule_le_orientationSubmodule u₀.2)
    (sectionsSubmodule_le_orientationSubmodule u₁.2) ?_ ?_ (fun w hw h0 => ?_) hdet
  · rw [pathOperator_hessian_zero]
    exact isLinearMap_linearizedOperator h'.1 orientationSubmodule_le_smoothPaths
  · rw [pathOperator_hessian_zero]
    exact honto f hf
  · rw [pathOperator_hessian_zero]; exact hu₀
  · rw [pathOperator_hessian_zero]; exact hu₁
  rw [pathOperator_hessian_zero] at h0
  obtain ⟨u, rfl⟩ : ∃ u : sectionsSubmodule e, (u : PairPath M) = w :=
    ⟨⟨w, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (hker w hw h0)⟩, rfl⟩
  have h3 := huniq u h0
  have h₀ := huniq u₀ hu₀
  have h₁ := huniq u₁ hu₁
  revert h3 h₀ h₁ hy
  generalize Q (boundedFields isConnection_trivial u) = y,
    Q (boundedFields isConnection_trivial u₀) = y₀, Q (boundedFields isConnection_trivial u₁) = y₁
  intro hy h3 h₀ h₁
  set d := y₀.1 * y₁.2 - y₀.2 * y₁.1 with hd
  refine ⟨(y.1 * y₁.2 - y.2 * y₁.1) / d, (y₀.1 * y.2 - y₀.2 * y.1) / d, ?_⟩
  have hy' : y = ((y.1 * y₁.2 - y.2 * y₁.1) / d) • y₀ +
      ((y₀.1 * y.2 - y₀.2 * y.1) / d) • y₁ := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp <;> rw [hd] <;> ring
  rw [hy', map_add, map_smul, map_smul, ← h₀, ← h₁] at h3
  exact congrArg Subtype.val h3

omit [T2Space M] [ConnectedSpace M] in
/-- The bound by the solutions of a bordered equation of the difference of two bounded solutions
of equations near it with equal pairings. -/
theorem norm_sub_le_of_bordered_near {B₁ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ]
      Completion (PairFields e))}
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w)
    (hsmall : ‖B' - B‖ * ‖R‖ ≤ 1 / 2) {v₁ v₂ : ℝ →ᵇ Completion (PairFields e)}
    (hv₁ : IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      B₁ (0 : ℝ →ᵇ Completion (PairFields e)) v₁)
    (hv₂ : IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      B' (0 : ℝ →ᵇ Completion (PairFields e)) v₂)
    (hQ : Q v₁ = Q v₂) {r : ℝ} (hr : 0 ≤ r) (hle : ∀ t, ‖(B₁ t - B' t) (v₁ t)‖ ≤ r) :
    ‖v₂ - v₁‖ ≤ 2 * ‖R‖ * r := by
  have hv : IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
      B' ⇑(mulOp (B₁ - B') v₁) ⇑(v₂ - v₁) := by
    convert IsWeakPath.sub hv₂ (hv₁.change ⇑B') using 1
    all_goals
      funext t
      simp
  refine (norm_le_of_bordered_near hR hsmall hv).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [map_sub, hQ, sub_self, norm_zero]
  exact max_le ((BoundedContinuousFunction.norm_le hr).2 fun t => by simpa using hle t) hr

omit [ConnectedSpace M] in
/-- Near a path the terms are as near as a bordered equation needs. -/
theorem exists_radius_norm_endTermPath_sub (h : ∀ t, IsConnection (A t))
    (hB : ∀ t, B t = endTerm P π (h t)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ η > 0, ∀ {A' : ℝ → Form M} (h' : ∀ t, IsConnection (A' t))
      {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
      (∀ t, B' t = endTerm P π (h' t)) → (∀ t i x, ‖A' t i x - A t i x‖ ≤ η) →
      ‖B' - B‖ * r ≤ 1 / 2 := by
  obtain ⟨C, hC, hCle⟩ := exists_norm_endTermPath_sub_le P π
  refine ⟨1 / (2 * (C + 1) * (r + 1)), by positivity, fun {A'} h' {B'} hB' hn => ?_⟩
  refine (mul_le_mul (hCle h h' hB hB' (by positivity) hn)
    (le_add_of_nonneg_right zero_le_one) hr (by positivity)).trans ?_
  field_simp
  linarith

/-- **The planes of kernel vectors along nearby paths.** -/
theorem exists_radius_kernelPlane (h : IsEndPath e α β A) {hα : IsConnection α}
    {hβ : IsConnection β} (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w) :
    ∃ η > 0, ∀ {A' : ℝ → Form M} {q : Form M}, IsEndPath e α q A' → IsConnection q →
      (∀ t i x, ‖A' t i x - A t i x‖ ≤ η) →
      (∀ y, ∃ u : sectionsSubmodule e, linearizedOperator P π A' u = 0 ∧
        Q (boundedFields isConnection_trivial u) = y) ∧
      ∀ u₀ u₁ : sectionsSubmodule e, linearizedOperator P π A' u₀ = 0 →
        linearizedOperator P π A' u₁ = 0 →
        (Q (boundedFields isConnection_trivial u₀)).1 *
            (Q (boundedFields isConnection_trivial u₁)).2 -
          (Q (boundedFields isConnection_trivial u₀)).2 *
            (Q (boundedFields isConnection_trivial u₁)).1 ≠ 0 →
        ∀ q' : Fin 2 → PairPath M → ℝ, (∀ i, q' i ∈ evalForms M) →
          q' 0 u₀ * q' 1 u₁ - q' 1 u₀ * q' 0 u₁ ≠ 0 →
          IsPathFraming e (fun t => hessian P π (A' t))
            ⟨0, 2, Fin.elim0, fun w i => q' i w, 0⟩ := by
  obtain ⟨η₀, hη₀, -, hinj'⟩ := exists_radius_endTerm P π hβ hinjβ
  obtain ⟨η₁, hη₁, hsmall⟩ := exists_radius_norm_endTermPath_sub h.1 hB (norm_nonneg R)
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun {A' q} h' hq hn => ?_⟩
  obtain ⟨B', hB', -⟩ := exists_endTermPath (P := P) (π := π) h' hα hq
  obtain ⟨R', hR'⟩ := exists_borderedInverse_near hR
    (hsmall h'.1 hB' fun t i x => (hn t i x).trans (min_le_right _ _))
  exact kernelPlane_of_bordered h' hinjα
    (hinj' hq fun i x => (norm_end_sub_le h h' hn i x).trans (min_le_left _ _)) hB' hR'

/-- **Kernel vectors with equal pairings** along nearby paths are as near as the terms of the
paths are on one of them. -/
theorem exists_radius_norm_kernel_sub_le (h : IsEndPath e α β A) (hα : IsConnection α)
    (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w) :
    ∃ η > 0, ∀ {A₁ A₂ : ℝ → Form M} {q₁ q₂ : Form M} (h₁ : IsEndPath e α q₁ A₁)
      (h₂ : IsEndPath e α q₂ A₂), IsConnection q₁ → IsConnection q₂ →
      (∀ t i x, ‖A₂ t i x - A t i x‖ ≤ η) → ∀ u₁ u₂ : sectionsSubmodule e,
      linearizedOperator P π A₁ u₁ = 0 → linearizedOperator P π A₂ u₂ = 0 →
      Q (boundedFields isConnection_trivial u₁) = Q (boundedFields isConnection_trivial u₂) →
      ∀ r, 0 ≤ r → (∀ t, ‖(endTerm P π (h₁.1 t) - endTerm P π (h₂.1 t))
        (boundedFields isConnection_trivial u₁ t)‖ ≤ r) →
      ‖boundedFields isConnection_trivial u₂ - boundedFields isConnection_trivial u₁‖ ≤
        2 * ‖R‖ * r := by
  obtain ⟨η, hη, hsmall⟩ := exists_radius_norm_endTermPath_sub h.1 hB (norm_nonneg R)
  refine ⟨η, hη, fun {A₁ A₂ q₁ q₂} h₁ h₂ hq₁ hq₂ hn₂ u₁ u₂ hu₁ hu₂ hQ r hr hle => ?_⟩
  obtain ⟨B₁, hB₁, -⟩ := exists_endTermPath (P := P) (π := π) h₁ hα hq₁
  obtain ⟨B₂, hB₂, -⟩ := exists_endTermPath (P := P) (π := π) h₂ hα hq₂
  exact norm_sub_le_of_bordered_near hR (hsmall h₂.1 hB₂ hn₂)
    (isWeak_boundedFields_of_kernel h₁ hα hq₁ hB₁ hu₁)
    (isWeak_boundedFields_of_kernel h₂ hα hq₂ hB₂ hu₂) hQ hr
    fun t => by rw [hB₁, hB₂]; exact hle t

end FarTopology.InstantonClosed

end
