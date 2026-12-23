/-
Invariant metrics of flow spaces for which the orbits and the flow lines are quasi-isometric.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.FlowSpaceProgress
import Canon.Lemmas.ComparisonTheorems.FlowSpace.InvariantMetric

/-!
# Quasi-isometries into a flow space

The metric of a flow space can be changed to another invariant metric with the same topology, for
which the orbit maps of the group are quasi-isometric and so are the flow lines.

## Main definitions

* `ComparisonTheorems.Anosov.FlowSpace.map`: a flow space in another invariant proper metric.

## Main results

* `ComparisonTheorems.Anosov.FlowSpace.exists_quasiIsometric`
-/

open Filter FockGoncharov Set Topology

universe u

namespace ComparisonTheorems.Anosov

variable {G : Type*} [Group G] {S : Set G} {U : Type u} [MetricSpace U] [MulAction G U]
  {V : Type*} [MetricSpace V] [MulAction G V] [ProperSpace U] [IsIsometricSMul G U]
  [IsIsometricSMul G V]

/-- A set that runs to a point of the boundary does so in another invariant metric. -/
theorem RunsTo.image {H : Set U} {u : U} {x : GroupBoundary S} (h : RunsTo H u x) (e : U ≃ₜ V)
    (he : ∀ (g : G) v, e (g • v) = g • e v) : RunsTo (e '' H) (e u) x := by
  obtain ⟨r, hr, D, h1, h2⟩ := h.exists_dist_le
  obtain ⟨E, hE⟩ :=
    ((isCompact_closedBall u D).image e.continuous).isBounded.subset_closedBall (e u)
  have h3 (v : U) (i : ℕ) (hv : dist v (r.1 i • u) ≤ D) :
      edist (e v) (r.1 i • e u) ≤ ENNReal.ofReal E := by
    have h4 : (r.1 i)⁻¹ • v ∈ Metric.closedBall u D := by
      rwa [Metric.mem_closedBall, ← dist_smul (r.1 i), smul_inv_smul]
    have h5 := hE (mem_image_of_mem e h4)
    rw [he, Metric.mem_closedBall, ← dist_smul (r.1 i), smul_inv_smul] at h5
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal h5
  refine ⟨r, hr, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Metric.hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal E) ?_ ?_)⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi⟩ := h2 v hv
    exact ⟨_, mem_range_self i, h3 v i hi⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv, hvi⟩ := h1 i
    refine ⟨_, mem_image_of_mem e hv, ?_⟩
    rw [edist_comm]
    exact h3 v i hvi

omit [ProperSpace U] [IsIsometricSMul G U] [IsIsometricSMul G V] in
/-- The inverse of an equivariant homeomorphism is equivariant. -/
theorem symm_smul {e : U ≃ₜ V} (he : ∀ (g : G) v, e (g • v) = g • e v) (g : G) (v : V) :
    e.symm (g • v) = g • e.symm v := by
  rw [e.symm_apply_eq, he, e.apply_symm_apply]

variable [ProperSpace V]

/-- A **flow space in another invariant proper metric** with the same topology. -/
def FlowSpace.map (X : FlowSpace S U) (e : U ≃ₜ V) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    FlowSpace S V where
  flow :=
    { toFun t v := e (X.flow t (e.symm v))
      cont' := e.continuous.comp (X.flow.cont'.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
      map_add' s t v := by rw [e.symm_apply_apply, X.flow.map_add]
      map_zero' v := by rw [X.flow.map_zero_apply, e.apply_symm_apply] }
  ends v := X.ends (e.symm v)
  properSpace := inferInstance
  isIsometricSMul := inferInstance
  properlyDiscontinuousSMul := by
    have := X.properlyDiscontinuousSMul
    refine ⟨fun {K L} hK hL => (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hK.image e.symm.continuous) (hL.image e.symm.continuous)).subset ?_⟩
    rintro g ⟨_, ⟨v, hv, rfl⟩, hgv⟩
    exact ⟨_, ⟨_, mem_image_of_mem _ hv, (symm_smul he g v).symm⟩, mem_image_of_mem _ hgv⟩
  exists_isCompact := by
    obtain ⟨K, hK, h⟩ := X.exists_isCompact
    refine ⟨e '' K, hK.image e.continuous, fun v => (h (e.symm v)).imp fun g hg => ?_⟩
    exact ⟨_, hg, by rw [he, e.apply_symm_apply]⟩
  flow_smul t g v := by
    change e (X.flow t (e.symm (g • v))) = g • e (X.flow t (e.symm v))
    rw [symm_smul he, X.flow_smul, he]
  runsTo_fst v := by
    have h := (X.runsTo_fst (e.symm v)).image e he
    rwa [image_image, e.apply_symm_apply] at h
  runsTo_snd v := by
    have h := (X.runsTo_snd (e.symm v)).image e he
    rwa [image_image, e.apply_symm_apply] at h
  ends_eq_iff v w := (X.ends_eq_iff _ _).trans (exists_congr fun _ => e.toEquiv.eq_symm_apply)
  isQuotientMap_ends := X.isQuotientMap_ends.comp e.symm.isQuotientMap

omit [ProperSpace U] [IsIsometricSMul G U] in
/-- The orbit maps are quasi-isometric when they are so for the points of a compact set that meets
every orbit. -/
theorem exists_abs_dist_sub_wordLength_le (hS : S.Finite) (hgen : Subgroup.closure S = ⊤)
    {K : Set U} (hcov : ∀ u, ∃ g : G, g • u ∈ K) {C : ℝ} (hC : ∀ x ∈ K, ∀ y ∈ K, ∀ g h : G,
      |dist (g • x) (h • y) - wordLength S (g⁻¹ * h)| ≤ C) (u : U) :
    ∃ C : ℝ, ∀ g h : G, |dist (g • u) (h • u) - wordLength S (g⁻¹ * h)| ≤ C := by
  have hℓ := isProperLength_wordLength hS hgen
  obtain ⟨k, hk⟩ := hcov u
  refine ⟨C + 2 * wordLength S k, fun g h => ?_⟩
  have h1 := hC _ hk _ hk (g * k⁻¹) (h * k⁻¹)
  rw [mul_smul, inv_smul_smul, mul_smul, inv_smul_smul] at h1
  have h2 := hℓ.map_mul_le (k * (g⁻¹ * h)) k⁻¹
  have h3 := hℓ.map_mul_le k (g⁻¹ * h)
  have h4 := hℓ.map_mul_le (k⁻¹ * ((g * k⁻¹)⁻¹ * (h * k⁻¹))) k
  have h5 := hℓ.map_mul_le k⁻¹ ((g * k⁻¹)⁻¹ * (h * k⁻¹))
  have h6 : k * (g⁻¹ * h) * k⁻¹ = (g * k⁻¹)⁻¹ * (h * k⁻¹) := by group
  have h7 : k⁻¹ * ((g * k⁻¹)⁻¹ * (h * k⁻¹)) * k = g⁻¹ * h := by group
  rw [h6, hℓ.map_inv] at h2
  rw [h7] at h4
  rw [hℓ.map_inv] at h5
  have h8 : (wordLength S ((g * k⁻¹)⁻¹ * (h * k⁻¹)) : ℝ) ≤
    wordLength S (g⁻¹ * h) + 2 * wordLength S k := by exact_mod_cast (by omega)
  have h9 : (wordLength S (g⁻¹ * h) : ℝ) ≤
    wordLength S ((g * k⁻¹)⁻¹ * (h * k⁻¹)) + 2 * wordLength S k := by exact_mod_cast (by omega)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

omit [ProperSpace U] [IsIsometricSMul G U] in
/-- The flow moves the points of a flow space at bounded speed. -/
theorem FlowSpace.exists_dist_flow_le (X : FlowSpace S U) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ u s t, dist (X.flow s u) (X.flow t u) ≤ E * |s - t| + E := by
  have := X.isIsometricSMul
  obtain ⟨K, hK, hcov⟩ := X.exists_isCompact
  have hc : Continuous fun p : ℝ × U => dist p.2 (X.flow p.1 p.2) :=
    continuous_snd.dist (X.flow.continuous continuous_fst continuous_snd)
  obtain ⟨E, hE⟩ := (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).image hc).bddAbove
  have h1 (u : U) (t : ℝ) (ht : |t| ≤ 1) : dist u (X.flow t u) ≤ max E 0 := by
    obtain ⟨g, hg⟩ := hcov u
    have h := hE (mem_image_of_mem _ (mk_mem_prod (abs_le.1 ht) hg))
    simp only [X.flow_smul, dist_smul] at h
    exact h.trans (le_max_left _ _)
  have h2 (u : U) (t : ℝ) (ht : |t| ≤ 1) (n : ℕ) : dist u (X.flow (n * t) u) ≤ n * max E 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := h1 (X.flow (n * t) u) t ht
      rw [← X.flow.map_add] at h
      refine (dist_triangle _ (X.flow (n * t) u) _).trans ?_
      rw [Nat.cast_succ, add_one_mul, add_one_mul, add_comm ((n : ℝ) * t)]
      exact add_le_add ih h
  refine ⟨max E 0, le_max_right _ _, fun u s t => ?_⟩
  have h3 : (⌈|s - t|⌉₊ : ℝ) ≤ |s - t| + 1 := (Nat.ceil_lt_add_one (abs_nonneg _)).le
  have h4 : |s - t| ≤ ⌈|s - t|⌉₊ := Nat.le_ceil _
  set n := ⌈|s - t|⌉₊
  obtain hn | hn := n.eq_zero_or_pos
  · rw [hn, Nat.cast_zero] at h4
    rw [sub_eq_zero.1 (abs_nonpos_iff.1 h4), dist_self]
    positivity
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h5 := h2 (X.flow s u) ((t - s) / n)
      (by rwa [abs_div, Nat.abs_cast, div_le_one hn, abs_sub_comm]) n
    rw [mul_div_cancel₀ _ hn.ne', ← X.flow.map_add, sub_add_cancel] at h5
    have h6 := mul_le_mul_of_nonneg_right h3 (le_max_right E 0)
    linarith

omit [ProperSpace U] [IsIsometricSMul G U] in
/-- The flow lines are quasi-isometric when the orbits of the points of a compact set are so. -/
theorem FlowSpace.exists_dist_flow (X : FlowSpace S U) (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) {K : Set U} (hK : IsCompact K)
    (hcov : ∀ u, ∃ g : G, g • u ∈ K) {C : ℝ} (hC : ∀ x ∈ K, ∀ y ∈ K, ∀ g h : G,
      |dist (g • x) (h • y) - wordLength S (g⁻¹ * h)| ≤ C) :
    ∃ L C : ℝ, 0 < L ∧ ∀ u s t, |s - t| / L - C ≤ dist (X.flow s u) (X.flow t u) ∧
      dist (X.flow s u) (X.flow t u) ≤ L * |s - t| + C := by
  obtain ⟨E, hE, hle⟩ := X.exists_dist_flow_le
  obtain ⟨L, hL, hM⟩ := X.exists_abs_le_wordLength hG hS hgen
  obtain ⟨M, hM⟩ := hM K hK
  refine ⟨L + E, |M| / L + |C| + E, by positivity, fun u s t => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hcov (X.flow s u)
    obtain ⟨b, hb⟩ := hcov (X.flow t u)
    have h1 := hM _ ha (t - s) (a * b⁻¹) (by
      rwa [X.flow_smul, ← X.flow.map_add, sub_add_cancel, mul_inv_rev, inv_inv, mul_smul,
        inv_smul_smul])
    have h2 := (abs_le.1 (hC _ ha _ hb a⁻¹ b⁻¹)).1
    rw [inv_smul_smul, inv_smul_smul, inv_inv] at h2
    rw [abs_sub_comm] at h1
    have h3 : |s - t| / (L + E) ≤ |s - t| / L :=
      div_le_div_of_nonneg_left (abs_nonneg _) hL (le_add_of_nonneg_right hE)
    have h4 : |s - t| / L ≤ wordLength S (a * b⁻¹) + |M| / L := by
      rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne', mul_comm _ L]
      exact h1.trans (add_le_add_right (le_abs_self M) _)
    linarith [le_abs_self C]
  · have h1 : 0 ≤ L * |s - t| := by positivity
    have h2 : 0 ≤ |M| / L := by positivity
    linarith [hle u s t, abs_nonneg C]

/-- A space with a properly discontinuous cocompact action of a group has an invariant metric in
which the orbits are quasi-isometric to the group. -/
theorem exists_homeomorph_metricSpace {X : Type u} [TopologicalSpace X] [MulAction G X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] {K : Set X} (hK : IsCompact K) (hcov : ∀ x, ∃ g : G, g • x ∈ K)
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : MetricSpace V) (_ : MulAction G V) (e : X ≃ₜ V), ProperSpace V ∧
      IsIsometricSMul G V ∧ (∀ (g : G) x, e (g • x) = g • e x) ∧ ∃ C : ℝ, ∀ x ∈ e '' K,
      ∀ y ∈ e '' K, ∀ g h : G, |dist (g • x) (h • y) - wordLength S (g⁻¹ * h)| ≤ C := by
  have hℓ := isProperLength_wordLength hS hgen
  obtain ⟨m, rfl, hp, hi, C, hC⟩ := FlowSpace.exists_invariant_properMetric hK hcov
    (ℓ := fun g => (wordLength S g : ℝ)) (fun g => congrArg Nat.cast (hℓ.map_inv g))
    (fun g h => by exact_mod_cast hℓ.map_mul_le g h)
    (fun r => (hℓ.finite_le ⌊r⌋₊).subset fun g hg => Nat.le_floor hg)
  exact ⟨X, m, _, Homeomorph.refl X, hp, hi, fun _ _ => rfl, C, by simpa using hC⟩

omit [ProperSpace U] [IsIsometricSMul G U] in
/-- **The quasi-isometry clauses of the sources.** Up to an equivariant homeomorphism that keeps the
flow and the ends of the flow lines, every flow space is one in which the orbit maps of the group
and the flow lines are quasi-isometric embeddings. -/
theorem FlowSpace.exists_quasiIsometric (X : FlowSpace S U) (hG : Group.IsWordHyperbolic G)
    (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ (V : Type u) (_ : MetricSpace V) (_ : MulAction G V) (Y : FlowSpace S V) (e : U ≃ₜ V),
      (∀ (g : G) u, e (g • u) = g • e u) ∧ (∀ t u, e (X.flow t u) = Y.flow t (e u)) ∧
      (∀ u, Y.ends (e u) = X.ends u) ∧
      (∀ v : V, ∃ C : ℝ, ∀ g h : G, |dist (g • v) (h • v) - wordLength S (g⁻¹ * h)| ≤ C) ∧
      ∃ L C : ℝ, 0 < L ∧ ∀ v s t, |s - t| / L - C ≤ dist (Y.flow s v) (Y.flow t v) ∧
        dist (Y.flow s v) (Y.flow t v) ≤ L * |s - t| + C := by
  have := X.properSpace
  have := X.isIsometricSMul
  have := X.properlyDiscontinuousSMul
  obtain ⟨K, hK, hcov⟩ := X.exists_isCompact
  obtain ⟨V, _, _, e, _, _, he, C, hC⟩ := exists_homeomorph_metricSpace hK hcov hS hgen
  have hcov' (v : V) : ∃ g : G, g • v ∈ e '' K :=
    (hcov (e.symm v)).imp fun g hg => ⟨_, hg, by rw [he, e.apply_symm_apply]⟩
  refine ⟨V, _, _, X.map e he, e, he, fun t u => ?_, fun u => ?_,
    exists_abs_dist_sub_wordLength_le hS hgen hcov' hC,
    (X.map e he).exists_dist_flow hG hS hgen (hK.image e.continuous) hcov' hC⟩
  · exact congrArg (fun v => e (X.flow t v)) (e.symm_apply_apply u).symm
  · exact congrArg X.ends (e.symm_apply_apply u)

end ComparisonTheorems.Anosov
