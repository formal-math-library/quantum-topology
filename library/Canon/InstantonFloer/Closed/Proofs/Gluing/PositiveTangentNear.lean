/-
Near a positive tangent of index two the nearby trajectories have positive tangents near it.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.AuxiliaryPair
import Canon.InstantonFloer.Closed.Proofs.Gluing.KernelPlane
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairBorder
import Canon.InstantonFloer.Closed.Proofs.Gluing.PairSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.PlaneTransfer

/-!
# Positive tangents near a positive tangent

Along paths near a trajectory of index two with the same ends the kernel vectors with the pairings
of the velocity and of a positive tangent span positive planes, as these planes vary continuously
in square mean and the sign is constant along segments.  A nearby trajectory with a moved end,
continued far out back to the first end, is such a path, and the continuation keeps its sign.
On the velocity of that trajectory the pairings are near those of the first velocity, so its
kernel vector with the pairings of the tangent is a positive tangent, near the first one in
square mean uniformly in the time.

## Main results

* `FarTopology.InstantonClosed.isPositivePlane_iff_of_segment`: the planes along a segment.
* `FarTopology.InstantonClosed.exists_isPositiveTangent_near`: positive tangents nearby.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {fα fβ : Border (PairPath M) (PairPath M)}

/-- Adding a multiple of the second vector to a positive multiple of the first keeps a plane
positive. -/
theorem IsPositivePlane.smul_add {L : ℝ → Pair M → Pair M} {v k : PairPath M}
    (h : IsPositivePlane e L fα fβ v k) (hv : v ∈ orientationSubmodule e)
    (hk : k ∈ orientationSubmodule e) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsPositivePlane e L fα fβ (a • v + b • k) k := by
  obtain ⟨f, hn, hm, hf, hs, hpos⟩ := h
  refine ⟨f, hn, hm, hf, hs, ?_⟩
  have hl : ∀ i, f.Q (a • v + b • k) i = a * f.Q v i + b * f.Q k i := fun i => by
    rw [hf.2.2.2.1 _ (Submodule.smul_mem _ a hv) _ (Submodule.smul_mem _ b hk),
      hf.2.2.2.2.1 a _ hv, hf.2.2.2.2.1 b _ hk]
    simp
  rw [hl, hl]
  exact (mul_pos ha hpos).trans_eq (by ring)

/-- The two vectors of a positive plane are independent. -/
theorem IsPositivePlane.linearIndependent {L : ℝ → Pair M → Pair M} {v k : PairPath M}
    (h : IsPositivePlane e L fα fβ v k) (hv : v ∈ orientationSubmodule e)
    (hk : k ∈ orientationSubmodule e) : LinearIndependent ℝ ![v, k] := by
  obtain ⟨f, hn, -, hf, -, hpos⟩ := h
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hl : ∀ i, a * f.Q v i + b * f.Q k i = 0 := fun i => by
    have h0 : f.Q (a • v + b • k) i = f.Q 0 i := by rw [hab]
    rw [hf.2.Q_zero (zero_mem _), hf.2.2.2.1 _ (Submodule.smul_mem _ a hv) _
      (Submodule.smul_mem _ b hk), hf.2.2.2.2.1 a _ hv, hf.2.2.2.2.1 b _ hk] at h0
    simpa using h0
  exact ⟨mul_right_cancel₀ hpos.ne' (by
      linear_combination f.Q k (Fin.cast hn.symm 1) * hl (Fin.cast hn.symm 0) -
        f.Q k (Fin.cast hn.symm 0) * hl (Fin.cast hn.symm 1)),
    mul_right_cancel₀ hpos.ne' (by
      linear_combination f.Q v (Fin.cast hn.symm 0) * hl (Fin.cast hn.symm 1) -
        f.Q v (Fin.cast hn.symm 1) * hl (Fin.cast hn.symm 0))⟩

/-- A value near the first of two independent values has on it a positive coefficient. -/
theorem exists_pos_coefficient {y₀ y₁ : ℝ × ℝ} (hy : y₀.1 * y₁.2 - y₀.2 * y₁.1 ≠ 0) :
    ∃ ε > 0, ∀ y : ℝ × ℝ, ‖y - y₀‖ ≤ ε → ∃ a b : ℝ, 0 < a ∧ y = a • y₀ + b • y₁ := by
  set d := y₀.1 * y₁.2 - y₀.2 * y₁.1 with hd
  have hc : Continuous fun y : ℝ × ℝ => (y.1 * y₁.2 - y.2 * y₁.1) / d := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto y₀).eventually (lt_mem_nhds (show (0 : ℝ) < d / d by
      rw [div_self hy]; exact one_pos)))
  refine ⟨ε / 2, half_pos hε, fun y hy' => ⟨(y.1 * y₁.2 - y.2 * y₁.1) / d,
    (y₀.1 * y.2 - y₀.2 * y.1) / d, hball (by rw [dist_eq_norm]; linarith), Prod.ext ?_ ?_⟩⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp <;> rw [hd] <;> ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A₀ A₁ : ℝ → Form M}
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] ℝ × ℝ} {y₀ y₁ : ℝ × ℝ}

omit [ConnectedSpace M] in
/-- Kernel vectors with independent pairings are independent. -/
theorem linearIndependent_of_pairing (hy : y₀.1 * y₁.2 - y₀.2 * y₁.1 ≠ 0)
    {u v : sectionsSubmodule e} (hu : Q (boundedFields isConnection_trivial u) = y₀)
    (hv : Q (boundedFields isConnection_trivial v) = y₁) :
    LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h : a • y₀ + b • y₁ = 0 := by
    rw [← hu, ← hv, ← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, hab,
      map_zero, map_zero]
  have h1 : a * y₀.1 + b * y₁.1 = 0 := congrArg Prod.fst h
  have h2 : a * y₀.2 + b * y₁.2 = 0 := congrArg Prod.snd h
  exact ⟨mul_right_cancel₀ hy (by linear_combination y₁.2 * h1 - y₁.1 * h2),
    mul_right_cancel₀ hy (by linear_combination y₀.1 * h2 - y₀.2 * h1)⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Nearby points of a segment of paths are uniformly near, and the segment is as near to a path
as its ends are. -/
theorem norm_segment_sub_le {C : ℝ → Form M} {η : ℝ} (h₀ : ∀ t i x, ‖A₀ t i x - C t i x‖ ≤ η)
    (h₁ : ∀ t i x, ‖A₁ t i x - C t i x‖ ≤ η) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (∀ t i x, ‖((1 - σ) • A₀ t + σ • A₁ t) i x - C t i x‖ ≤ η) ∧
      ∀ τ t i x, ‖((1 - τ) • A₀ t + τ • A₁ t) i x - ((1 - σ) • A₀ t + σ • A₁ t) i x‖ ≤
        |τ - σ| * (2 * η) := by
  refine ⟨fun t i x => ?_, fun τ t i x => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [add_comm]
    exact norm_mix_sub_le hσ (fun _ => h₁ t i x) fun _ => h₀ t i x
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [show (1 - τ) • A₀ t i x + τ • A₁ t i x - ((1 - σ) • A₀ t i x + σ • A₁ t i x) =
      (τ - σ) • (A₁ t i x - A₀ t i x) by module, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ (C t i x) _).trans ?_)
      (abs_nonneg _)
    rw [norm_sub_rev (C t i x)]
    linarith [h₀ t i x, h₁ t i x]

omit [ConnectedSpace M] in
/-- **Along a switchable family with continuous planes the planes are all positive or none.** -/
theorem IsSwitchableFamily.isPositivePlane_iff {L : ℝ → ℝ → Pair M → Pair M}
    (hfam : IsSwitchableFamily e L fα fβ) {A : Form M} {hA : IsConnection A}
    {u v : Icc (0 : ℝ) 1 → sectionsSubmodule e}
    (hu : Continuous fun σ => boundedFields hA (u σ))
    (hv : Continuous fun σ => boundedFields hA (v σ))
    (hind : ∀ σ, LinearIndependent ℝ ![u σ, v σ])
    (hker : ∀ σ : Icc (0 : ℝ) 1, pathOperator (L σ) (fun _ => 0) (u σ) = 0 ∧
      pathOperator (L σ) (fun _ => 0) (v σ) = 0)
    (hfr : ∀ σ : Icc (0 : ℝ) 1, ∀ q : Fin 2 → PairPath M → ℝ, (∀ i, q i ∈ evalForms M) →
      q 0 (u σ) * q 1 (v σ) - q 1 (u σ) * q 0 (v σ) ≠ 0 →
        IsPathFraming e (L σ) ⟨0, 2, Fin.elim0, fun w i => q i w, 0⟩) (σ τ : Icc (0 : ℝ) 1) :
    IsPositivePlane e (L σ) fα fβ (u σ) (v σ) ↔ IsPositivePlane e (L τ) fα fβ (u τ) (v τ) := by
  have hloc : IsLocallyConstant fun σ : Icc (0 : ℝ) 1 =>
      IsPositivePlane e (L σ) fα fβ (u σ) (v σ) := (IsLocallyConstant.iff_eventually_eq _).2
    fun σ₀ => (eventually_isPositivePlane_iff (hfam.switchable σ₀ σ₀.2)
      (.of_forall fun σ : Icc (0 : ℝ) 1 => hfam.switchable σ σ.2) (hu.tendsto σ₀) (hv.tendsto σ₀)
      (hind σ₀) (hker σ₀).1 (hker σ₀).2 (.of_forall hker) (hfr σ₀) (.of_forall hfr)
      fun b s hb hs => by
        rw [nhds_subtype_eq_comap_nhdsWithin]
        exact ((hfam.eventually_isPathSign σ₀.2 hb hs).comap _).mono fun σ hσ _ => hσ.2).mono
      fun σ h => propext h
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact iff_of_eq (hloc.apply_eq_of_preconnectedSpace σ τ)

omit [ConnectedSpace M] in
/-- Selections of kernel vectors with given pairings vary continuously along a segment and are the
only ones. -/
theorem continuous_of_pairing {c : ℝ}
    (hcont : ∀ σ τ : Icc (0 : ℝ) 1, ∀ u v : sectionsSubmodule e,
      linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) u = 0 →
      linearizedOperator P π (fun t => (1 - (τ : ℝ)) • A₀ t + (τ : ℝ) • A₁ t) v = 0 →
      Q (boundedFields isConnection_trivial u) = Q (boundedFields isConnection_trivial v) →
      ‖boundedFields isConnection_trivial v - boundedFields isConnection_trivial u‖ ≤
        c * |(τ : ℝ) - σ| * ‖boundedFields isConnection_trivial u‖)
    {w : Icc (0 : ℝ) 1 → sectionsSubmodule e} {y : ℝ × ℝ}
    (hw : ∀ σ : Icc (0 : ℝ) 1,
      linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) (w σ) = 0)
    (hwQ : ∀ σ, Q (boundedFields isConnection_trivial (w σ)) = y) :
    (Continuous fun σ => boundedFields isConnection_trivial (w σ)) ∧
      ∀ σ : Icc (0 : ℝ) 1, ∀ a : sectionsSubmodule e,
        linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) a = 0 →
        Q (boundedFields isConnection_trivial a) = y → w σ = a := by
  refine ⟨continuous_iff_continuousAt.2 fun σ₀ => ?_, fun σ a ha haQ => ?_⟩
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun σ => hcont σ₀ σ _ _ (hw σ₀) (hw σ) ((hwQ σ₀).trans (hwQ σ).symm)) ?_
    exact ((continuous_const.mul
      ((continuous_subtype_val.sub continuous_const).abs)).mul continuous_const).tendsto'
      σ₀ 0 (by simp)
  · refine injective_boundedFields isConnection_trivial ?_
    have h := hcont σ σ _ _ (hw σ) ha ((hwQ σ).trans haQ.symm)
    rw [sub_self, abs_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h
    exact h.symm

omit [ConnectedSpace M] in
/-- **Along a segment of paths near a trajectory the planes with given pairings are all positive
or none.** -/
theorem isPositivePlane_iff_of_segment (hS : HasSwitchTheory P π)
    (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ)
    (h₀ : IsEndPath e α β A₀) (h₁ : IsEndPath e α β A₁)
    (hy : y₀.1 * y₁.2 - y₀.2 * y₁.1 ≠ 0)
    (hex : ∀ σ : Icc (0 : ℝ) 1, ∀ y, ∃ u : sectionsSubmodule e,
      linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) u = 0 ∧
        Q (boundedFields isConnection_trivial u) = y)
    (hfr : ∀ σ : Icc (0 : ℝ) 1, ∀ u₀ u₁ : sectionsSubmodule e,
      linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) u₀ = 0 →
      linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) u₁ = 0 →
      Q (boundedFields isConnection_trivial u₀) = y₀ →
      Q (boundedFields isConnection_trivial u₁) = y₁ →
      ∀ q : Fin 2 → PairPath M → ℝ, (∀ i, q i ∈ evalForms M) →
        q 0 u₀ * q 1 u₁ - q 1 u₀ * q 0 u₁ ≠ 0 →
        IsPathFraming e (fun t => hessian P π ((1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t))
          ⟨0, 2, Fin.elim0, fun w i => q i w, 0⟩)
    {c : ℝ} (hcont : ∀ σ τ : Icc (0 : ℝ) 1, ∀ u v : sectionsSubmodule e,
      linearizedOperator P π (fun t => (1 - (σ : ℝ)) • A₀ t + (σ : ℝ) • A₁ t) u = 0 →
      linearizedOperator P π (fun t => (1 - (τ : ℝ)) • A₀ t + (τ : ℝ) • A₁ t) v = 0 →
      Q (boundedFields isConnection_trivial u) = Q (boundedFields isConnection_trivial v) →
      ‖boundedFields isConnection_trivial v - boundedFields isConnection_trivial u‖ ≤
        c * |(τ : ℝ) - σ| * ‖boundedFields isConnection_trivial u‖)
    {u₀ v₀ u₁ v₁ : sectionsSubmodule e} (hu₀ : linearizedOperator P π A₀ u₀ = 0)
    (hv₀ : linearizedOperator P π A₀ v₀ = 0) (hu₁ : linearizedOperator P π A₁ u₁ = 0)
    (hv₁ : linearizedOperator P π A₁ v₁ = 0)
    (hu₀Q : Q (boundedFields isConnection_trivial u₀) = y₀)
    (hv₀Q : Q (boundedFields isConnection_trivial v₀) = y₁)
    (hu₁Q : Q (boundedFields isConnection_trivial u₁) = y₀)
    (hv₁Q : Q (boundedFields isConnection_trivial v₁) = y₁) :
    IsPositivePlane e (fun t => hessian P π (A₀ t)) fα fβ u₀ v₀ ↔
      IsPositivePlane e (fun t => hessian P π (A₁ t)) fα fβ u₁ v₁ := by
  choose u hu huQ using fun σ => hex σ y₀
  choose v hv hvQ using fun σ => hex σ y₁
  obtain ⟨huc, huu⟩ := continuous_of_pairing hcont hu huQ
  obtain ⟨hvc, hvu⟩ := continuous_of_pairing hcont hv hvQ
  have key := (hS.family α β A₀ A₁ _ _ hα hβ h₀ h₁).isPositivePlane_iff huc hvc
    (fun σ => linearIndependent_of_pairing hy (huQ σ) (hvQ σ))
    (fun σ => by rw [pathOperator_hessian_zero]; exact ⟨hu σ, hv σ⟩)
    (fun σ => hfr σ _ _ (hu σ) (hv σ) (huQ σ) (hvQ σ))
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  have e₀ : (fun t => (1 - (0 : ℝ)) • A₀ t + (0 : ℝ) • A₁ t) = A₀ := funext fun t => by simp
  have e₁ : (fun t => (1 - (1 : ℝ)) • A₀ t + (1 : ℝ) • A₁ t) = A₁ := funext fun t => by simp
  rw [huu ⟨0, left_mem_Icc.2 zero_le_one⟩ u₀ (e₀.symm ▸ hu₀) hu₀Q,
    hvu ⟨0, left_mem_Icc.2 zero_le_one⟩ v₀ (e₀.symm ▸ hv₀) hv₀Q,
    huu ⟨1, right_mem_Icc.2 zero_le_one⟩ u₁ (e₁.symm ▸ hu₁) hu₁Q,
    hvu ⟨1, right_mem_Icc.2 zero_le_one⟩ v₁ (e₁.symm ▸ hv₁) hv₁Q] at key
  simpa using key

omit [ConnectedSpace M] in
/-- The fields of a decaying section tend to zero. -/
theorem tendsto_boundedFields_atTop (u : sectionsSubmodule e) :
    Tendsto (fun t => boundedFields isConnection_trivial u t) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hb⟩ := mem_sections_iff.1 (mem_sections u)
  obtain ⟨-, -, C, hC⟩ := mem_weightedBounded_weightExponent_iff.1
    (coe_smoothField_mem_weightedBounded (isConnection_trivial (M := M))
      (u := ⟨u, sectionsSubmodule_le_smoothPaths u.2⟩) hb)
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hC t ht) ?_
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C

omit [ConnectedSpace M] in
/-- The square mean of the form part of the fields is at most that of the fields. -/
theorem l2Inner_le_norm_boundedFields (u : sectionsSubmodule e) (t : ℝ) :
    l2Inner e ((u : PairPath M) t).2 ((u : PairPath M) t).2 ≤
      ‖boundedFields isConnection_trivial u t‖ ^ 2 := by
  rw [norm_boundedFields_apply_sq]
  have hu := isSmoothPair_slice (sectionsSubmodule_le_smoothPaths u.2) t
  exact MeasureTheory.integral_mono (integrable_inner_forms e (fun i => (hu.2.2 i).1.continuous)
    fun i => (hu.2.2 i).1.continuous) (integrable_pairInner_self hu)
    fun x => le_add_of_nonneg_left real_inner_self_nonneg

variable {A : ℝ → Form M}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {R : (ℝ →ᵇ Completion (PairFields e)) × (ℝ × ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}

/-- **Paths with the same ends near a trajectory have alike positive planes** of kernel vectors
with given pairings. -/
theorem exists_radius_isPositivePlane_iff (hS : HasSwitchTheory P π)
    (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ) (h : IsEndPath e α β A)
    (hinjα : Function.Injective (hessianEnd P π hα.1.1))
    (hinjβ : Function.Injective (hessianEnd P π hβ.1.1))
    (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w)
    (hy : y₀.1 * y₁.2 - y₀.2 * y₁.1 ≠ 0) {u₀ v₀ : sectionsSubmodule e}
    (hu₀ : linearizedOperator P π A u₀ = 0) (hv₀ : linearizedOperator P π A v₀ = 0)
    (hu₀Q : Q (boundedFields isConnection_trivial u₀) = y₀)
    (hv₀Q : Q (boundedFields isConnection_trivial v₀) = y₁) :
    ∃ η > 0, ∀ {A' : ℝ → Form M}, IsEndPath e α β A' → (∀ t i x, ‖A' t i x - A t i x‖ ≤ η) →
      ∀ u v : sectionsSubmodule e, linearizedOperator P π A' u = 0 →
        linearizedOperator P π A' v = 0 → Q (boundedFields isConnection_trivial u) = y₀ →
        Q (boundedFields isConnection_trivial v) = y₁ →
        (IsPositivePlane e (fun t => hessian P π (A t)) fα fβ u₀ v₀ ↔
          IsPositivePlane e (fun t => hessian P π (A' t)) fα fβ u v) := by
  obtain ⟨η₁, hη₁, hplane⟩ := exists_radius_kernelPlane h hinjα hinjβ hB hR
  obtain ⟨η₂, hη₂, hnorm⟩ := exists_radius_norm_kernel_sub_le h hα.1.1 hB hR
  obtain ⟨C, hC, hCle⟩ := exists_norm_endTerm_sub_le P π
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun {A'} h' hn u v hu hv huQ hvQ => ?_⟩
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  have hseg : ∀ σ : Icc (0 : ℝ) 1,
      IsEndPath e α β (fun t => (1 - (σ : ℝ)) • A t + (σ : ℝ) • A' t) := fun σ =>
    h.segment h' hα.1.1 hβ.1.1 σ
  have hsn := fun σ : Icc (0 : ℝ) 1 =>
    norm_segment_sub_le (A₀ := A) (C := A) (fun t i x => by simpa using hη.le) hn σ.2
  refine isPositivePlane_iff_of_segment hS hα hβ h h' hy
    (fun σ => (hplane (hseg σ) hβ.1.1 fun t i x =>
      ((hsn σ).1 t i x).trans (min_le_left _ _)).1)
    (fun σ a b ha hb haQ hbQ => (hplane (hseg σ) hβ.1.1 fun t i x =>
      ((hsn σ).1 t i x).trans (min_le_left _ _)).2 a b ha hb (by rw [haQ, hbQ]; exact hy))
    (c := 2 * ‖R‖ * (C * (2 * η))) (fun σ τ a b ha hb hab => ?_)
    hu₀ hv₀ hu hv hu₀Q hv₀Q huQ hvQ
  refine (hnorm (hseg σ) (hseg τ) hβ.1.1 hβ.1.1
    (fun t i x => ((hsn τ).1 t i x).trans (min_le_right _ _)) a b ha hb hab
    (C * (2 * η) * |(τ : ℝ) - σ| * ‖boundedFields isConnection_trivial a‖) (by positivity)
    fun t => ?_).trans_eq (by ring)
  refine ((endTerm P π ((hseg σ).1 t) - endTerm P π ((hseg τ).1 t)).le_opNorm _).trans
    (mul_le_mul ?_ ((boundedFields isConnection_trivial a).norm_coe_le_norm t) (norm_nonneg _)
      (by positivity))
  rw [norm_sub_rev]
  rcases eq_or_ne (τ : ℝ) σ with hτ | hτ
  · obtain rfl : τ = σ := Subtype.ext hτ
    simp
  · exact (hCle _ _ _ (mul_pos (abs_pos.2 (sub_ne_zero.2 hτ)) (by positivity))
      ((hsn σ).2 τ t)).trans_eq (by ring)

/-- **Kernel vectors along the continuations tend to those of the continued path.** -/
theorem exists_radius_tendsto_continued (h : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w) :
    ∃ η > 0, ∀ {A' : ℝ → Form M} {q : Form M} {W : ℝ → ℝ → Form M}, IsEndPath e α q A' →
      IsConnection q → (∀ t i x, ‖A' t i x - A t i x‖ ≤ η) →
      (∀ᶠ S in atTop, IsEndPath e α β (W S) ∧ (∀ t i x, ‖W S t i x - A t i x‖ ≤ η) ∧
        ∀ t, t ≤ S - 1 → W S t = A' t) →
      ∀ (u : sectionsSubmodule e) (w : ℝ → sectionsSubmodule e),
        linearizedOperator P π A' u = 0 →
        (∀ᶠ S in atTop, linearizedOperator P π (W S) (w S) = 0 ∧
          Q (boundedFields isConnection_trivial (w S)) =
            Q (boundedFields isConnection_trivial u)) →
        Tendsto (fun S => boundedFields isConnection_trivial (w S)) atTop
          (𝓝 (boundedFields isConnection_trivial u)) := by
  obtain ⟨η, hη, hnorm⟩ := exists_radius_norm_kernel_sub_le h hα hB hR
  obtain ⟨C, hC, hCle⟩ := exists_norm_endTerm_sub_le P π
  refine ⟨η, hη, fun {A' q W} h' hq hn hW u w hu hw => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  set r := ε / (2 * (2 * ‖R‖ + 1))
  have hr : 0 < r := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_boundedFields_atTop u).norm.eventually
    (ge_mem_nhds (show ‖(0 : Completion (PairFields e))‖ < r / (C * (2 * η) + 1) by
      rw [norm_zero]; positivity)))
  filter_upwards [hW, hw, eventually_ge_atTop (N + 1)] with S ⟨hWe, hWn, hWeq⟩ ⟨hw0, hwQ⟩ hS
  rw [dist_eq_norm]
  refine (hnorm h' hWe hq hβ hWn u (w S) hu hw0 hwQ.symm r hr.le fun t => ?_).trans_lt ?_
  · rcases le_or_gt t (S - 1) with ht | ht
    · have hcongr : ∀ {p p' : Form M}, p' = p → ∀ (hp : IsConnection p) (hp' : IsConnection p'),
          endTerm P π hp' = endTerm P π hp := fun hpp hp hp' => by subst hpp; rfl
      rw [hcongr (hWeq t ht) (h'.1 t) (hWe.1 t), sub_self]
      simp [hr.le]
    · refine ((endTerm P π (h'.1 t) - endTerm P π (hWe.1 t)).le_opNorm _).trans
        ((mul_le_mul ((norm_sub_rev _ _).trans_le (hCle (h'.1 t) (hWe.1 t) (2 * η)
          (by positivity) fun i x => ?_)) (hN t (by linarith)) (norm_nonneg _)
          (by positivity)).trans ?_)
      · have h3 := norm_sub_le_norm_sub_add_norm_sub (W S t i x) (A t i x) (A' t i x)
        rw [norm_sub_rev (A t i x)] at h3
        linarith [hn t i x, hWn t i x]
      · rw [mul_div_assoc']
        exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  · rw [show 2 * ‖R‖ * r = ε * (2 * ‖R‖ / (2 * (2 * ‖R‖ + 1))) by simp only [r]; ring]
    exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 (by linarith [norm_nonneg R]))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- A path near `A` with a moved late end, continued far out back to the end of `A`, is near `A`
and is the path before. -/
theorem eventually_continuation_near {q : Form M} {A' : ℝ → Form M} (h : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) (h' : IsEndPath e α q A') (hq : IsConnection q)
    {η : ℝ} (hη : 0 < η) (hn : ∀ t i x, ‖A' t i x - A t i x‖ ≤ η / 2) :
    ∀ᶠ S in atTop,
      IsEndPath e α β (fun t => preglue q A' (fun r => preglue β (fun _ => q) (fun _ => β) 0 r) S
        (t - S)) ∧
      (∀ t i x, ‖preglue q A' (fun r => preglue β (fun _ => q) (fun _ => β) 0 r) S (t - S) i x -
        A t i x‖ ≤ η) ∧
      ∀ t, t ≤ S - 1 → preglue q A' (fun r => preglue β (fun _ => q) (fun _ => β) 0 r) S
        (t - S) = A' t := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0)
    tendsto_abs_atTop_atTop h.2.2.2 (half_pos hη))
  have hc := isEndPath_splice_const (e := e) hq hβ
  have hcn : ∀ r i x, ‖preglue β (fun _ => q) (fun _ => β) 0 r i x - β i x‖ ≤ η / 2 :=
    fun r i x => by
      rw [preglue_eq_mix]
      exact norm_mix_sub_le (spliceCutOff_mem r) (fun _ => norm_end_sub_le h h' hn i x)
        fun _ => by simpa using (half_pos hη).le
  filter_upwards [eventually_ge_atTop (R + 1)] with S hS
  refine ⟨?_, fun t i x => ?_, fun t ht => ?_⟩
  · simpa [sub_eq_add_neg] using (isEndPath_preglue hα hβ hq h'.1 h'.2.1 hc.1 hc.2.1
      h'.2.2.1 hc.2.2.2 S).comp_add_time hα hβ (-S)
  · rw [preglue_eq_mix, sub_add_cancel]
    refine norm_mix_sub_le (spliceCutOff_mem _) (fun _ => (hn t i x).trans (by linarith))
      fun hne => ?_
    have ht : R ≤ t := by
      by_contra hlt
      exact hne (spliceCutOff_of_le (by linarith [not_le.1 hlt]))
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (preglue β (fun _ => q) (fun _ => β) 0 (t - S - S) i x) (β i x) (A t i x)
    have h4 := hR t ht i x
    rw [norm_sub_rev] at h4
    linarith [hcn (t - S - S) i x]
  · rw [preglue_of_le _ _ _ _ (by linarith), sub_add_cancel]

/-- **Paths with a moved end near a trajectory have alike positive planes** of kernel vectors
with given pairings, for the framings of their own ends. -/
theorem exists_radius_isPositivePlane_iff_moved (hS : HasSwitchTheory P π)
    (d : OrientationData P π) (hα : IsEndFraming P π α fα) (hβ : β ∈ criticalSet P π)
    (hβi : IsIrreducible e β) (h : IsEndPath e α β A)
    (hinjα : Function.Injective (hessianEnd P π hα.1.1))
    (hinjβ : Function.Injective (hessianEnd P π hβ.1))
    (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w)
    (hy : y₀.1 * y₁.2 - y₀.2 * y₁.1 ≠ 0) {u₀ v₀ : sectionsSubmodule e}
    (hu₀ : linearizedOperator P π A u₀ = 0) (hv₀ : linearizedOperator P π A v₀ = 0)
    (hu₀Q : Q (boundedFields isConnection_trivial u₀) = y₀)
    (hv₀Q : Q (boundedFields isConnection_trivial v₀) = y₁) :
    ∃ δ > 0, ∀ k ∈ gaugeGroup M, ∀ {A' : ℝ → Form M},
      IsEndPath e α (gaugeTransform e k β) A' → (∀ t i x, ‖A' t i x - A t i x‖ ≤ δ) →
      ∀ u v : sectionsSubmodule e, linearizedOperator P π A' u = 0 →
        linearizedOperator P π A' v = 0 → Q (boundedFields isConnection_trivial u) = y₀ →
        Q (boundedFields isConnection_trivial v) = y₁ →
        (IsPositivePlane e (fun t => hessian P π (A t)) fα (pointFraming d β) u₀ v₀ ↔
          IsPositivePlane e (fun t => hessian P π (A' t)) fα
            (pointFraming d (gaugeTransform e k β)) u v) := by
  have hf₀ := isEndFraming_pointFraming d hβ hβi
  obtain ⟨η₁, hη₁, hiff⟩ :=
    exists_radius_isPositivePlane_iff hS hα hf₀ h hinjα hinjβ hB hR hy hu₀ hv₀ hu₀Q hv₀Q
  obtain ⟨η₂, hη₂, hplane⟩ := exists_radius_kernelPlane h hinjα hinjβ hB hR
  obtain ⟨η₃, hη₃, hlim⟩ := exists_radius_tendsto_continued h hα.1.1 hβ.1 hB hR
  obtain ⟨ε₀, hε₀, hzero⟩ := exists_radius_framing_levelZero hβ.1 hinjβ
  obtain ⟨δ₀, hδ₀, hcont⟩ := exists_continued_end hS d hα hβ hβi hε₀
    fun p hp q hq C hC hn => hzero p q C hp.1 hq.1 hC hn
  obtain ⟨η, hη, hη₁', hη₂', hη₃'⟩ : ∃ η > 0, η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ :=
    ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨min δ₀ (η / 2), lt_min hδ₀ (half_pos hη), fun k hk A' h' hn u v hu hv huQ hvQ => ?_⟩
  have hq : gaugeTransform e k β ∈ criticalSet P π := gaugeTransform_mem_criticalSet P π hk hβ
  have hfq := isEndFraming_pointFraming d hq (isIrreducible_gaugeTransform hβi hk)
  have hqn : ∀ i x, ‖gaugeTransform e k β i x - β i x‖ ≤ δ₀ := fun i x =>
    (norm_end_sub_le h h' hn i x).trans (min_le_left _ _)
  have hn' : ∀ t i x, ‖A' t i x - A t i x‖ ≤ η / 2 := fun t i x =>
    (hn t i x).trans (min_le_right _ _)
  obtain ⟨W, hWd⟩ : ∃ W : ℝ → ℝ → Form M, W = fun S t => preglue (gaugeTransform e k β) A'
      (fun r => preglue β (fun _ => gaugeTransform e k β) (fun _ => β) 0 r) S (t - S) := ⟨_, rfl⟩
  have hW : ∀ᶠ S in atTop, IsEndPath e α β (W S) ∧ (∀ t i x, ‖W S t i x - A t i x‖ ≤ η) ∧
      ∀ t, t ≤ S - 1 → W S t = A' t := by
    rw [hWd]
    exact eventually_continuation_near h hα.1.1 hβ.1 h' hq.1 hη hn'
  have hsign : ∀ b σ, IsPathFraming e (fun t => hessian P π (A' t)) b →
      IsPathSign e (fun t => hessian P π (A' t)) b fα
        (pointFraming d (gaugeTransform e k β)) σ →
      ∀ᶠ S in atTop, IsPathFraming e (fun t => hessian P π (W S t)) b →
        IsPathSign e (fun t => hessian P π (W S t)) b fα (pointFraming d β) σ :=
    fun b σ hb hσ => by
      rw [hWd]
      exact (hcont k A' b hk hqn h' hb).mono fun S hS _ => hS σ hσ
  obtain ⟨w, hw⟩ := (hW.mono fun S hS => (hplane hS.1 hβ.1 fun t i x =>
    (hS.2.1 t i x).trans hη₂').1 y₀).choice
  obtain ⟨z, hz⟩ := (hW.mono fun S hS => (hplane hS.1 hβ.1 fun t i x =>
    (hS.2.1 t i x).trans hη₂').1 y₁).choice
  have hn₃ : ∀ t i x, ‖A' t i x - A t i x‖ ≤ η₃ := fun t i x =>
    (hn' t i x).trans ((half_le_self hη.le).trans hη₃')
  have hW₃ : ∀ᶠ S in atTop, IsEndPath e α β (W S) ∧ (∀ t i x, ‖W S t i x - A t i x‖ ≤ η₃) ∧
      ∀ t, t ≤ S - 1 → W S t = A' t :=
    hW.mono fun S hS => ⟨hS.1, fun t i x => (hS.2.1 t i x).trans hη₃', hS.2.2⟩
  have hw' := hlim h' hq.1 hn₃ hW₃ u w hu (hw.mono fun S hS => ⟨hS.1, hS.2.trans huQ.symm⟩)
  have hz' := hlim h' hq.1 hn₃ hW₃ v z hv (hz.mono fun S hS => ⟨hS.1, hS.2.trans hvQ.symm⟩)
  have key := eventually_isPositivePlane_iff (L := fun S t => hessian P π (W S t))
    (hS.switchable α _ A' fα _ hα hfq h')
    (hW.mono fun S hS' => hS.switchable α β (W S) fα _ hα hf₀ hS'.1)
    hw' hz' (linearIndependent_of_pairing hy huQ hvQ)
    (by rw [pathOperator_hessian_zero]; exact hu) (by rw [pathOperator_hessian_zero]; exact hv)
    ((hw.and hz).mono fun S hS => by
      rw [pathOperator_hessian_zero]
      exact ⟨hS.1.1, hS.2.1⟩)
    ((hplane h' hq.1 fun t i x => (hn' t i x).trans ((half_le_self hη.le).trans hη₂')).2
      u v hu hv (by rw [huQ, hvQ]; exact hy))
    ((hW.and (hw.and hz)).mono fun S hS => (hplane hS.1.1 hβ.1 fun t i x =>
      (hS.1.2.1 t i x).trans hη₂').2 _ _ hS.2.1.1 hS.2.2.1
        (by rw [hS.2.1.2, hS.2.2.2]; exact hy))
    hsign
  obtain ⟨S, hS₀, ⟨hwS, hzS⟩, hS₁⟩ := (hW.and ((hw.and hz).and key)).exists
  exact (hiff hS₀.1 (fun t i x => (hS₀.2.1 t i x).trans hη₁') _ _ hwS.1 hzS.1 hwS.2 hzS.2).trans
    hS₁

omit [T2Space M] in
/-- Nondegeneracy along admissible data gives injective Hessians at irreducible points. -/
theorem injective_hessianEnd_of_isAdmissible (hπ : IsAdmissible P π) (hα : IsEndFraming P π α fα) :
    Function.Injective (hessianEnd P π hα.1.1) :=
  injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hπ.2.1 α hα.1)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **Kernel vectors of positive planes along a trajectory of index two span all**. -/
theorem exists_combination_of_isIndexTwoTrajectory
    (hB₀ : IsIndexTwoTrajectory P π α β A) {v k : sectionsSubmodule e}
    (hv : linearizedOperator P π A v = 0) (hk : linearizedOperator P π A k = 0)
    (hind : LinearIndependent ℝ ![v, k]) :
    ∀ u : sectionsSubmodule e, linearizedOperator P π A u = 0 →
      ∃ r s : ℝ, u = r • v + s • k := by
  obtain ⟨-, p, p', hp, hp', -, -, -, hspan⟩ := hB₀
  rw [← coe_sectionsSubmodule, SetLike.mem_coe] at hp hp'
  lift p to sectionsSubmodule e using hp
  lift p' to sectionsSubmodule e using hp'
  have hall : ∀ u : sectionsSubmodule e, linearizedOperator P π A u = 0 →
      ∃ r s : ℝ, u = r • p + s • p' := fun u hu => by
    obtain ⟨r, s, hrs⟩ := hspan u (mem_sections u) hu
    exact ⟨r, s, Subtype.ext hrs⟩
  obtain ⟨a, b, rfl⟩ := hall v hv
  obtain ⟨c, f, rfl⟩ := hall k hk
  intro u hu
  obtain ⟨r, s, rfl⟩ := hall u hu
  have hd : a * f - b * c ≠ 0 := fun hd => by
    have hz := LinearIndependent.pair_iff.1 hind
    have h1 := hz f (-b) (by
      rw [show f • (a • p + b • p') + -b • (c • p + f • p') = (a * f - b * c) • p by module, hd,
        zero_smul])
    have h2 := hz c (-a) (by
      rw [show c • (a • p + b • p') + -a • (c • p + f • p') = -(a * f - b * c) • p' by module, hd,
        neg_zero, zero_smul])
    have h3 := hz 1 0 (by
      rw [neg_eq_zero.1 h1.2, neg_eq_zero.1 h2.2]
      module)
    exact one_ne_zero h3.1
  set D := a * f - b * c with hD
  refine ⟨(r * f - s * c) / D, (a * s - b * r) / D, ?_⟩
  match_scalars <;> field_simp <;> rw [hD] <;> ring

/-- **The velocity of a nearby trajectory is mostly the first of the two kernel vectors**: the
plane of the velocity with the second vector is positive if theirs is. -/
theorem exists_radius_isPositivePlane_velocity (h : IsEndPath e α β A) (hα : IsConnection α)
    (hB : ∀ t, B t = endTerm P π (h.1 t))
    (hR : ∀ w (u : ℝ →ᵇ Completion (PairFields e)), (IsWeakPath toCompletion
      (fun _ => -(toCompletion (S := PairFields e) ∘ₗ extendedHessianEnd isConnection_trivial))
        B w.1 u ∧ Q u = w.2) ↔ u = R w)
    (hy : y₀.1 * y₁.2 - y₀.2 * y₁.1 ≠ 0) :
    ∃ δ > 0, ∀ {A' : ℝ → Form M} {q : Form M}, IsEndPath e α q A' → IsConnection q →
      (∀ t i x, ‖A' t i x - A t i x‖ ≤ δ) → ∀ w u v : sectionsSubmodule e,
        linearizedOperator P π A' w = 0 → linearizedOperator P π A' u = 0 →
        linearizedOperator P π A' v = 0 → Q (boundedFields isConnection_trivial u) = y₀ →
        Q (boundedFields isConnection_trivial v) = y₁ →
        ‖Q (boundedFields isConnection_trivial w) - y₀‖ ≤ δ →
        ∀ f f' : Border (PairPath M) (PairPath M),
        IsPositivePlane e (fun t => hessian P π (A' t)) f f' u v →
          IsPositivePlane e (fun t => hessian P π (A' t)) f f' w v := by
  obtain ⟨η, hη, hnorm⟩ := exists_radius_norm_kernel_sub_le h hα hB hR
  obtain ⟨ε, hε, hcoef⟩ := exists_pos_coefficient hy
  refine ⟨min η ε, lt_min hη hε, fun {A' q} h' hq hn w u v hw hu hv huQ hvQ hnear f f' hpos => ?_⟩
  obtain ⟨a, b, ha, hab⟩ := hcoef _ (hnear.trans (min_le_right _ _))
  obtain rfl : a • u + b • v = w := by
    refine injective_boundedFields isConnection_trivial (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
    have hker : linearizedOperator P π A' (a • u + b • v : sectionsSubmodule e) = 0 := by
      have hl := isLinearMap_linearizedOperator (P := P) (π := π) h'.1
        (sectionsSubmodule_le_smoothPaths (e := e))
      rw [hl.map_add, hl.map_smul, hl.map_smul, hu, hv]
      simp
    simpa using hnorm h' h' hq hq (fun t i x => (hn t i x).trans (min_le_left _ _)) w _ hw hker
      (by rw [hab, map_add, map_smul, map_smul, map_add, map_smul, map_smul, huQ, hvQ]) 0 le_rfl
      fun t => by simp
  exact hpos.smul_add (sectionsSubmodule_le_orientationSubmodule u.2)
    (sectionsSubmodule_le_orientationSubmodule v.2) ha b

variable {d : OrientationData P π} {η : ℝ} {a c : IrreducibleCriticalClass P π}

/-- **Near a positive tangent the nearby trajectories of index two have positive tangents near
it**, in square mean uniformly in the time. -/
theorem exists_isPositiveTangent_near (hS : HasSwitchTheory P π) (hπ : IsAdmissible P π)
    {x : trajectoryModuli d η a c} {k : PairPath M} (hk : IsPositiveTangent d a c x.1 k) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : trajectoryModuli d η a c, (∀ p i, ‖y.1 p i - x.1 p i‖ ≤ δ) →
      ∃ k₂, IsPositiveTangent d a c y.1 k₂ ∧
        ∀ t, l2Inner e ((k₂ t).2 - (k t).2) ((k₂ t).2 - (k t).2) ≤ ε := by
  obtain ⟨A, g, hg, hA, -, hxA⟩ := x.2
  obtain ⟨hks, hk0, hpos⟩ := isPositivePlane_of_isPositiveTangent hk hg hA.1 hxA
  rw [← coe_sectionsSubmodule, SetLike.mem_coe] at hks
  lift k to sectionsSubmodule e using hks
  obtain ⟨v, hv⟩ : ∃ v : sectionsSubmodule e, (v : PairPath M) = velocity A :=
    ⟨⟨_, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (velocity_mem_sections hA.1)⟩, rfl⟩
  rw [← hv, ← pointFraming_rep_gauge d c hg] at hpos
  have hrep : IsEndFraming P π (d.rep a) (d.framing a) := by
    rw [← pointFraming_rep d a]
    exact isEndFraming_pointFraming d (rep_mem_criticalSet d a) (isIrreducible_rep d a)
  have hcrit := gaugeTransform_mem_criticalSet P π hg (rep_mem_criticalSet d c)
  have hirr := isIrreducible_gaugeTransform (isIrreducible_rep d c) hg
  have hinjα := injective_hessianEnd_of_isAdmissible hπ hrep
  have hinjβ := injective_hessianEnd_of_isAdmissible hπ (isEndFraming_pointFraming d hcrit hirr)
  have hE := isEndPath_of_isFlowLine hA.1
  have hind : LinearIndependent ℝ ![v, k] := by
    have h := hpos.linearIndependent (sectionsSubmodule_le_orientationSubmodule v.2)
      (sectionsSubmodule_le_orientationSubmodule k.2)
    exact LinearIndependent.pair_iff.2 fun r s hrs =>
      LinearIndependent.pair_iff.1 h r s (congrArg Subtype.val hrs)
  have hDv : linearizedOperator P π A v = 0 := by
    rw [hv]; exact linearizedOperator_velocity hA.1
  obtain ⟨B, hB, -⟩ := exists_endTermPath (P := P) (π := π) hE hrep.1.1 hcrit.1
  obtain ⟨Q, hdet, K, hK, hvel⟩ := exists_separatingPairings hA.1 hv hind
  obtain ⟨R, hR⟩ := exists_borderedPlane hA.1
    (hπ.2.2 _ hrep.1 _ hcrit A hA.1) hinjα hinjβ hB hv hk0
    (exists_combination_of_isIndexTwoTrajectory hA hDv hk0 hind) Q hdet
  obtain ⟨δ₁, hδ₁, hmoved⟩ := exists_radius_isPositivePlane_iff_moved hS d hrep hcrit hirr hE
    hinjα hinjβ hB hR hdet hDv hk0 rfl rfl
  obtain ⟨δ₂, hδ₂, hplane⟩ := exists_radius_kernelPlane hE hinjα hinjβ hB hR
  obtain ⟨δ₃, hδ₃, hnorm⟩ := exists_radius_norm_kernel_sub_le hE hrep.1.1 hB hR
  obtain ⟨δ₄, hδ₄, hvelocity⟩ :=
    exists_radius_isPositivePlane_velocity hE hrep.1.1 hB hR hdet
  obtain ⟨C, hC, hCle⟩ := exists_norm_endTerm_sub_le P π
  obtain ⟨c₀, hc₀, hc₀d⟩ : ∃ c₀, 0 ≤ c₀ ∧
      c₀ = 2 * ‖R‖ * (C * ‖boundedFields isConnection_trivial k‖) := ⟨_, by positivity, rfl⟩
  obtain ⟨δ, hδ, hδ₁', hδ₂', hδ₃', hδ₄', hδK, hδε⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ K * δ ≤ δ₄ ∧ c₀ * δ ≤ √ε := by
    obtain ⟨δ, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := ((((eventually_le_nhds hδ₁).and
      ((eventually_le_nhds hδ₂).and ((eventually_le_nhds hδ₃).and ((eventually_le_nhds hδ₄).and
      ((((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually
          (eventually_le_nhds hδ₄)).and
        (((continuous_const_mul c₀).tendsto' 0 0 (mul_zero c₀)).eventually
          (eventually_le_nhds (Real.sqrt_pos.2 hε)))))))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    exact ⟨δ, h7, h1, h2, h3, h4, h5, h6⟩
  refine ⟨δ, hδ, fun y hyn => ?_⟩
  obtain ⟨A', g', hg', hA', -, hyA⟩ := y.2
  have hn : ∀ t i z, ‖A' t i z - A t i z‖ ≤ δ := fun t i z => by
    rw [← hyA, ← hxA]; exact hyn (t, z) i
  have hE' := isEndPath_of_isFlowLine hA'.1
  have hq := gaugeTransform_mem_criticalSet P π hg' (rep_mem_criticalSet d c)
  obtain ⟨hex, -⟩ := hplane hE' hq.1 fun t i z => (hn t i z).trans hδ₂'
  obtain ⟨u, hu, huQ⟩ := hex (Q (boundedFields isConnection_trivial v))
  obtain ⟨k₂, hk₂, hk₂Q⟩ := hex (Q (boundedFields isConnection_trivial k))
  obtain ⟨w, hw⟩ : ∃ w : sectionsSubmodule e, (w : PairPath M) = velocity A' :=
    ⟨⟨_, (Set.ext_iff.1 coe_sectionsSubmodule _).2 (velocity_mem_sections hA'.1)⟩, rfl⟩
  have hmul : gaugeTransform e (fun z => star (g z) * g' z) (gaugeTransform e g (d.rep c)) =
      gaugeTransform e g' (d.rep c) := by
    rw [gaugeTransform_mul e (star_mem_gaugeGroup hg) hg', gaugeTransform_star_gaugeTransform hg]
  have hpos' : IsPositivePlane e (fun t => hessian P π (A' t)) (d.framing a)
      (pointFraming d (gaugeTransform e g' (d.rep c))) u k₂ := by
    have h := (hmoved _ (mul_mem_gaugeGroup (star_mem_gaugeGroup hg) hg')
      (by rw [hmul]; exact hE') (fun t i z => (hn t i z).trans hδ₁') u k₂ hu hk₂ huQ hk₂Q).1 hpos
    rwa [hmul] at h
  have hDw : linearizedOperator P π A' w = 0 := by
    rw [hw]; exact linearizedOperator_velocity hA'.1
  have hpos₂ := hvelocity hE' hq.1 (fun t i z => (hn t i z).trans hδ₄') w u k₂ hDw hu hk₂ huQ
    hk₂Q ((hvel hA'.1 w hw δ hδ.le hn).trans hδK) _ _ hpos'
  rw [hw, pointFraming_rep_gauge d c hg'] at hpos₂
  refine ⟨k₂, ⟨A', g', hg', hA'.1, hyA, mem_sections k₂, hk₂, hpos₂⟩, fun t => ?_⟩
  have hle : ‖boundedFields isConnection_trivial (k₂ - k) t‖ ≤ √ε := by
    rw [map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    refine ((boundedFields isConnection_trivial k₂ -
      boundedFields isConnection_trivial k).norm_coe_le_norm t).trans ?_
    refine (hnorm hE hE' hcrit.1 hq.1 (fun t i z => (hn t i z).trans hδ₃') k k₂ hk0 hk₂
      hk₂Q.symm (C * δ * ‖boundedFields isConnection_trivial k‖) (by positivity) fun s => ?_).trans
      ?_
    · refine ((endTerm P π (hE.1 s) - endTerm P π (hE'.1 s)).le_opNorm _).trans
        (mul_le_mul ?_ ((boundedFields isConnection_trivial k).norm_coe_le_norm s) (norm_nonneg _)
          (by positivity))
      rw [norm_sub_rev]
      exact hCle (hE.1 s) (hE'.1 s) δ hδ (hn s)
    · exact le_of_eq_of_le (by rw [hc₀d]; ring) hδε
  exact (l2Inner_le_norm_boundedFields (k₂ - k) t).trans
    (((pow_le_pow_left₀ (norm_nonneg _) hle 2)).trans_eq (Real.sq_sqrt hε.le))

end FarTopology.InstantonClosed

end
