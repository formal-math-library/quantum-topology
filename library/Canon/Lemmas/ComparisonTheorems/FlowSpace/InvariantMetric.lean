/-
An invariant proper metric for a properly discontinuous cocompact action.
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Invariant proper metrics

A properly discontinuous cocompact action on a locally compact, Hausdorff, second countable space
preserves a proper metric that induces the topology, and for this metric the orbits are the group
with any given proper length, up to an additive constant.

## Main results

* `ComparisonTheorems.FlowSpace.exists_invariant_properMetric`
-/

open BoundedContinuousFunction Filter Function Set Topology

namespace ComparisonTheorems.FlowSpace

section MeanDistance

variable {G X : Type*} [Group G] [MulAction G X]

/-- The mean distance of `g` from the elements near `u`, in the length `ℓ` and with the weight
`f`. -/
noncomputable def meanDistance (f : X → ℝ) (ℓ : G → ℝ) (u : X) (g : G) : ℝ :=
  (∑ᶠ h : G, f (h⁻¹ • u))⁻¹ * ∑ᶠ h : G, f (h⁻¹ • u) * ℓ (g⁻¹ * h)

/-- The mean distance is invariant under the group. -/
theorem meanDistance_smul (f : X → ℝ) (ℓ : G → ℝ) (k g : G) (u : X) :
    meanDistance f ℓ (k • u) (k * g) = meanDistance f ℓ u g := by
  unfold meanDistance
  rw [← finsum_comp_equiv (Equiv.mulLeft k) (f := fun h => f (h⁻¹ • k • u)),
    ← finsum_comp_equiv (Equiv.mulLeft k) (f := fun h => f (h⁻¹ • k • u) * ℓ ((k * g)⁻¹ * h))]
  simp [mul_smul, mul_assoc]

/-- The mean distance is the distance up to an additive constant. -/
theorem abs_meanDistance_sub_le {f : X → ℝ} {ℓ : G → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hinv : ∀ g, ℓ g⁻¹ = ℓ g) (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h) {u : X}
    (hfin : (support fun h : G => f (h⁻¹ • u)).Finite) (hpos : 0 < ∑ᶠ h : G, f (h⁻¹ • u)) {C : ℝ}
    {k : G} (hC : ∀ h : G, f (h⁻¹ • u) ≠ 0 → ℓ (k⁻¹ * h) ≤ C) (g : G) :
    |meanDistance f ℓ u g - ℓ (g⁻¹ * k)| ≤ C := by
  have h1 : ∀ h, f (h⁻¹ • u) ≠ 0 → |ℓ (g⁻¹ * h) - ℓ (g⁻¹ * k)| ≤ C := fun h hh => by
    have h2 := hmul (g⁻¹ * k) (k⁻¹ * h)
    have h3 := hmul (g⁻¹ * h) (h⁻¹ * k)
    have h4 := hinv (k⁻¹ * h)
    rw [mul_inv_rev, inv_inv] at h4
    simp only [mul_assoc, mul_inv_cancel_left] at h2 h3
    rw [abs_le]
    constructor <;> linarith [hC h hh]
  set s := hfin.toFinset
  have hs : ∀ w : G → ℝ, ∑ᶠ h : G, f (h⁻¹ • u) * w h = ∑ h ∈ s, f (h⁻¹ • u) * w h := fun w =>
    finsum_eq_sum_of_support_subset _ fun h hh => by
      simp only [s, Finite.coe_toFinset]
      exact left_ne_zero_of_mul hh
  have hN : ∑ᶠ h : G, f (h⁻¹ • u) = ∑ h ∈ s, f (h⁻¹ • u) := by simpa using hs 1
  rw [hN] at hpos
  have key : meanDistance f ℓ u g - ℓ (g⁻¹ * k) = (∑ h ∈ s, f (h⁻¹ • u))⁻¹ *
      ∑ h ∈ s, f (h⁻¹ • u) * (ℓ (g⁻¹ * h) - ℓ (g⁻¹ * k)) := by
    rw [meanDistance, hN, hs]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [inv_mul_cancel_left₀ hpos.ne']
  rw [key, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  rw [abs_mul, abs_of_nonneg (hf _)]
  exact mul_le_mul_of_nonneg_left (h1 h (by simpa [s] using hh)) (hf _)

end MeanDistance

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- The translates of a compactly supported function are locally finite. -/
theorem locallyFinite_support_translate [LocallyCompactSpace X] [ProperlyDiscontinuousSMul G X]
    {f : X → ℝ} (hf : IsCompact (tsupport f)) :
    LocallyFinite fun h : G => support fun u => f (h⁻¹ • u) := fun u => by
  obtain ⟨V, hV, hVu⟩ := exists_compact_mem_nhds u
  refine ⟨V, hVu, (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hf hV).subset ?_⟩
  rintro h ⟨v, hv, hvV⟩
  exact ⟨v, ⟨h⁻¹ • v, subset_tsupport _ hv, smul_inv_smul h v⟩, hvV⟩

/-- The functions of a point `u` that the invariant metric compares: the mean distances of the
elements of the group, and the values of bumps at the translates of `u`. -/
theorem exists_isEmbedding [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] {f : C(X, ℝ)}
    (hfc : IsCompact (tsupport f)) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hcov : ∀ x, ∃ g : G, f (g⁻¹ • x) = 1) {ℓ : G → ℝ} (hinv : ∀ g, ℓ g⁻¹ = ℓ g)
    (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h) :
    letI : TopologicalSpace (G ⊕ G × X) := ⊥
    ∃ (φ : X → X → ℝ) (e : X → (G ⊕ G × X) →ᵇ ℝ), IsEmbedding e ∧
      (∀ a z, φ a z ∈ Icc (0 : ℝ) 1) ∧ (∀ u g, e u (.inl g) = meanDistance f ℓ u g - ℓ g) ∧
      ∀ u g z, e u (.inr (g, z)) = φ (g⁻¹ • u) z := by
  classical
  let : TopologicalSpace (G ⊕ G × X) := ⊥
  have : DiscreteTopology (G ⊕ G × X) := ⟨rfl⟩
  let ρ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hlf := locallyFinite_support_translate (G := G) hfc
  have hfin : ∀ u, (support fun h : G => f (h⁻¹ • u)).Finite := hlf.point_finite
  have hcont : ∀ h : G, Continuous fun u => f (h⁻¹ • u) := fun h =>
    f.continuous.comp (continuous_const_smul _)
  -- the sum of the weights
  have hN : Continuous fun u => ∑ᶠ h : G, f (h⁻¹ • u) := continuous_finsum hcont hlf
  have hNpos : ∀ u, 0 < ∑ᶠ h : G, f (h⁻¹ • u) := fun u => by
    obtain ⟨g, hg⟩ := hcov u
    have := single_le_finsum g (hfin u) fun h => (hf _).1
    simp only [hg] at this
    linarith
  -- the vector of distances from `h`
  have hA : ∀ h : G, ∃ A : (G ⊕ G × X) →ᵇ ℝ,
      (∀ g, A (.inl g) = ℓ (g⁻¹ * h) - ℓ g) ∧ ∀ i, A (.inr i) = 0 := fun h =>
    ⟨.ofNormedAddCommGroupDiscrete (Sum.elim (fun g => ℓ (g⁻¹ * h) - ℓ g) 0) (|ℓ h|) <| by
      rintro (g | i)
      · have h1 := hmul g⁻¹ h
        have h2 := hmul (g⁻¹ * h) h⁻¹
        rw [mul_inv_cancel_right] at h2
        simp only [hinv] at h1 h2
        simp only [Sum.elim_inl, Real.norm_eq_abs]
        exact abs_le_abs (by linarith) (by linarith)
      · simp, fun _ => rfl, fun _ => rfl⟩
  choose A hA₁ hA₂ using hA
  -- the vector of bumps
  have hQ : ∀ (h : G) (a : X), ∃ Q : (G ⊕ G × X) →ᵇ ℝ, (∀ g, Q (.inl g) = 0) ∧
      ∀ g z, Q (.inr (g, z)) = if g = h then max (f a - dist a z) 0 else 0 := fun h a =>
    ⟨.ofNormedAddCommGroupDiscrete
      (Sum.elim 0 fun i => if i.1 = h then max (f a - dist a i.2) 0 else 0) 1 <| by
      rintro (g | ⟨g, z⟩)
      · simp
      · simp only [Sum.elim_inr, Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(hf a).2, dist_nonneg (x := a) (y := z)]) zero_le_one
        · simp, fun _ => rfl, fun _ _ => rfl⟩
  choose Q hQ₁ hQ₂ using hQ
  have hQc : ∀ h, Continuous (Q h) := fun h => continuous_iff_continuousAt.2 fun a => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (g := fun b => |f b - f a| + dist b a) (fun b => ?_) ?_)
    · refine (dist_le (by positivity)).2 ?_
      rintro (g | ⟨g, z⟩)
      · simpa [hQ₁] using by positivity
      · rw [hQ₂, hQ₂]
        split_ifs
        · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
          rw [sub_sub_sub_comm]
          exact (abs_sub _ _).trans (add_le_add_right (abs_dist_sub_le _ _ _) _)
        · simpa using by positivity
    · have h1 : Tendsto (fun b => |f b - f a| + dist b a) (𝓝 a) (𝓝 (|f a - f a| + dist a a)) :=
        (((f.continuous.sub continuous_const).abs).add
          (continuous_id.dist continuous_const)).tendsto a
      simpa using h1
  have hQ₀ : ∀ h a, f a = 0 → Q h a = 0 := fun h a ha => by
    ext i
    obtain g | ⟨g, z⟩ := i
    · exact hQ₁ h _ g
    · rw [hQ₂, ha, zero_sub, max_eq_right (neg_nonpos.2 dist_nonneg), ite_self]
      rfl
  have hQs : LocallyFinite fun h : G => support fun u => Q h (h⁻¹ • u) :=
    hlf.subset fun h u hu hu' => hu (hQ₀ h _ hu')
  have hAs : LocallyFinite fun h : G => support fun u => f (h⁻¹ • u) • A h :=
    hlf.subset fun h u hu hu' => hu (smul_eq_zero_of_left hu' _)
  let e : X → (G ⊕ G × X) →ᵇ ℝ := fun u =>
    (∑ᶠ h : G, f (h⁻¹ • u))⁻¹ • (∑ᶠ h : G, f (h⁻¹ • u) • A h) + ∑ᶠ h : G, Q h (h⁻¹ • u)
  have he : Continuous e := ((hN.inv₀ fun u => (hNpos u).ne').smul
    (continuous_finsum (fun h => (hcont h).smul continuous_const) hAs)).add
    (continuous_finsum (fun h => (hQc h).comp (continuous_const_smul _)) hQs)
  have hev : ∀ u i, e u i = (∑ᶠ h : G, f (h⁻¹ • u))⁻¹ * (∑ᶠ h : G, f (h⁻¹ • u) * A h i) +
      ∑ᶠ h : G, Q h (h⁻¹ • u) i := fun u i => by
    have h1 := map_finsum (evalCLM ℝ i) (hAs.point_finite u)
    have h2 := map_finsum (evalCLM ℝ i) (hQs.point_finite u)
    simp only [evalCLM_apply, coe_smul, smul_eq_mul] at h1 h2
    simp only [e, coe_add, coe_smul, Pi.add_apply, smul_eq_mul, h1, h2]
  have he₁ : ∀ u g, e u (.inl g) = meanDistance f ℓ u g - ℓ g := fun u g => by
    have h1 : (∑ᶠ h : G, f (h⁻¹ • u)) * ℓ g = ∑ᶠ h : G, f (h⁻¹ • u) * ℓ g := finsum_mul _ _
    rw [hev, meanDistance, ← sub_eq_zero]
    simp only [hA₁, hQ₁, finsum_zero, add_zero, mul_sub]
    rw [finsum_sub_distrib]
    · rw [← h1, mul_sub, inv_mul_cancel_left₀ (hNpos u).ne', sub_self]
    · exact (hfin u).subset fun h hh => left_ne_zero_of_mul hh
    · exact (hfin u).subset fun h hh => left_ne_zero_of_mul hh
  have he₂ : ∀ u g z, e u (.inr (g, z)) = max (f (g⁻¹ • u) - dist (g⁻¹ • u) z) 0 := fun u g z => by
    rw [hev]
    simp only [hA₂, mul_zero, finsum_zero, zero_add, hQ₂]
    rw [finsum_eq_single _ g fun h hh => if_neg hh.symm, if_pos rfl]
  refine ⟨fun a z => max (f a - dist a z) 0, e, IsInducing.isEmbedding
    (isInducing_iff_nhds.2 fun u => le_antisymm (he.tendsto u).le_comap fun V hV => ?_),
    fun a z => ⟨le_max_right _ _, max_le ?_ zero_le_one⟩, he₁, he₂⟩
  swap
  · linarith [(hf a).2, dist_nonneg (x := a) (y := z)]
  obtain ⟨g, hg⟩ := hcov u
  have hW : (g • ·) ⁻¹' V ∈ 𝓝 (g⁻¹ • u) :=
    (continuous_const_smul g).continuousAt.preimage_mem_nhds (by rwa [smul_inv_smul])
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hW
  refine mem_comap.2 ⟨_, Metric.ball_mem_nhds (e u) (lt_min hε one_pos), fun v hv => ?_⟩
  have h1 := (dist_coe_le_dist (f := e v) (g := e u) (.inr (g, g⁻¹ • u))).trans_lt hv
  rw [he₂, he₂, hg, dist_self, sub_zero, max_eq_left zero_le_one, Real.dist_eq] at h1
  have h2 : 1 - min ε 1 < max (f (g⁻¹ • v) - dist (g⁻¹ • v) (g⁻¹ • u)) 0 := by
    linarith [(abs_lt.1 h1).1]
  have h3 : dist (g⁻¹ • v) (g⁻¹ • u) < ε := by
    rcases lt_max_iff.1 h2 with h | h
    · linarith [min_le_left ε 1, (hf (g⁻¹ • v)).2]
    · linarith [min_le_right ε 1]
  simpa using hεV h3

/-- **Invariant proper metrics.** A properly discontinuous cocompact action of a group with a
proper length `ℓ` preserves a proper metric that induces the topology, and `g • x`, `h • y` for `x`
and `y` in the compact set `K` have distance `ℓ (g⁻¹ * h)` up to an additive constant. -/
theorem exists_invariant_properMetric [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    {K : Set X} (hK : IsCompact K) (hcov : ∀ x, ∃ g : G, g • x ∈ K) {ℓ : G → ℝ}
    (hinv : ∀ g, ℓ g⁻¹ = ℓ g) (hmul : ∀ g h, ℓ (g * h) ≤ ℓ g + ℓ h)
    (hfin : ∀ r, {g | ℓ g ≤ r}.Finite) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X› ∧
      ProperSpace X ∧ IsIsometricSMul G X ∧
      ∃ C, ∀ x ∈ K, ∀ y ∈ K, ∀ g h : G, |dist (g • x) (h • y) - ℓ (g⁻¹ * h)| ≤ C := by
  obtain ⟨f, hf1, hfc, -, hf⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  have hcov' : ∀ x, ∃ g : G, f (g⁻¹ • x) = 1 := fun x => by
    obtain ⟨g, hg⟩ := hcov x
    exact ⟨g⁻¹, by rw [inv_inv]; exact hf1 hg⟩
  let : TopologicalSpace (G ⊕ G × X) := ⊥
  obtain ⟨φ, e, he, hφ, he₁, he₂⟩ := exists_isEmbedding hfc hf hcov' hinv hmul
  -- lengths are nonnegative
  have hone : 0 ≤ ℓ 1 := by simpa using hmul 1 1
  have hnonneg : ∀ g, 0 ≤ ℓ g := fun g => by
    have := hmul g g⁻¹
    rw [mul_inv_cancel, hinv] at this
    linarith
  -- the distance in the group of elements near one point
  obtain ⟨C, hC⟩ : ∃ C, ∀ (u : X) (k h : G), f (k⁻¹ • u) ≠ 0 → f (h⁻¹ • u) ≠ 0 →
      ℓ (k⁻¹ * h) ≤ C := by
    obtain ⟨C, hC⟩ := ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      hfc hfc).image ℓ).bddAbove
    refine ⟨C, fun u k h hk hh => hC ⟨k⁻¹ * h, ⟨k⁻¹ • u, ⟨h⁻¹ • u, subset_tsupport _ hh, ?_⟩,
      subset_tsupport _ hk⟩, rfl⟩⟩
    simp [mul_smul]
  have hmean : ∀ (u : X) (k g : G), f (k⁻¹ • u) = 1 → |meanDistance f ℓ u g - ℓ (g⁻¹ * k)| ≤ C :=
    fun u k g hk => by
      have h1 := (locallyFinite_support_translate (G := G) hfc).point_finite u
      have h2 := single_le_finsum k h1 fun h => (hf _).1
      simp only [hk] at h2
      exact abs_meanDistance_sub_le (fun x => (hf x).1) hinv hmul h1 (one_pos.trans_le h2)
        (fun h hh => hC u k h (by simp [hk]) hh) g
  have hdist : ∀ (u v : X) (k k' : G), f (k⁻¹ • u) = 1 → f (k'⁻¹ • v) = 1 →
      |dist (e u) (e v) - ℓ (k⁻¹ * k')| ≤ ℓ 1 + 2 * C + 1 := fun u v k k' hk hk' => by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hmean u k k hk)
    rw [abs_le]
    constructor
    · have h1 := dist_coe_le_dist (f := e u) (g := e v) (.inl k)
      rw [he₁, he₁, Real.dist_eq, sub_sub_sub_cancel_right, abs_sub_comm] at h1
      have h2 := abs_le.1 (hmean u k k hk)
      have h3 := abs_le.1 (hmean v k' k hk')
      rw [inv_mul_cancel] at h2
      linarith [le_abs_self (meanDistance f ℓ v k - meanDistance f ℓ u k)]
    · have h1 : dist (e u) (e v) ≤ ℓ (k⁻¹ * k') + 2 * C + 1 := by
        refine (dist_le (by linarith [hnonneg (k⁻¹ * k')])).2 ?_
        rintro (g | ⟨g, z⟩)
        · have h2 := abs_le.1 (hmean u k g hk)
          have h3 := abs_le.1 (hmean v k' g hk')
          have h4 := hmul (g⁻¹ * k) (k⁻¹ * k')
          have h5 := hmul (g⁻¹ * k') (k'⁻¹ * k)
          have h6 := hinv (k⁻¹ * k')
          rw [mul_inv_rev, inv_inv] at h6
          simp only [mul_assoc, mul_inv_cancel_left] at h4 h5
          rw [he₁, he₁, Real.dist_eq, sub_sub_sub_cancel_right, abs_le]
          constructor <;> linarith
        · rw [he₂, he₂, Real.dist_eq]
          have h2 := hφ (g⁻¹ • u) z
          have h3 := hφ (g⁻¹ • v) z
          rw [abs_le]
          constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, hnonneg (k⁻¹ * k')]
      linarith
  have hiso : ∀ (k : G) u v, dist (e (k • u)) (e (k • v)) ≤ dist (e u) (e v) := fun k u v => by
    refine (dist_le dist_nonneg).2 ?_
    rintro (g | ⟨g, z⟩)
    · have h1 := dist_coe_le_dist (f := e u) (g := e v) (.inl (k⁻¹ * g))
      rw [he₁, he₁, Real.dist_eq, sub_sub_sub_cancel_right, ← meanDistance_smul f ℓ k,
        ← meanDistance_smul f ℓ k _ v, mul_inv_cancel_left] at h1
      rwa [he₁, he₁, Real.dist_eq, sub_sub_sub_cancel_right]
    · have h1 := dist_coe_le_dist (f := e u) (g := e v) (.inr (k⁻¹ * g, z))
      rw [he₂, he₂] at h1
      rw [he₂, he₂]
      simpa [mul_smul] using h1
  let m : MetricSpace X := he.comapMetricSpace e
  have hm : ∀ u v, dist u v = dist (e u) (e v) := fun _ _ => rfl
  refine ⟨m, rfl, ⟨fun u r => ?_⟩, ⟨fun k => Isometry.of_dist_eq fun u v => ?_⟩, ℓ 1 + 2 * C + 1,
    fun x hx y hy g h => ?_⟩
  · obtain ⟨k, hk⟩ := hcov' u
    have h1 : IsCompact (⋃ h ∈ (k * ·) '' {h | ℓ h ≤ r + (ℓ 1 + 2 * C + 1)},
        (h • ·) '' tsupport f) :=
      ((hfin _).image _).isCompact_biUnion fun h _ => hfc.image (continuous_const_smul h)
    refine h1.of_isClosed_subset Metric.isClosed_closedBall fun v hv => ?_
    obtain ⟨k', hk'⟩ := hcov' v
    have h2 := (abs_le.1 (hdist u v k k' hk hk')).1
    rw [Metric.mem_closedBall, dist_comm, hm] at hv
    refine mem_biUnion ⟨k⁻¹ * k', ?_, mul_inv_cancel_left _ _⟩
      ⟨k'⁻¹ • v, subset_tsupport _ (by simp [hk']), smul_inv_smul _ _⟩
    show ℓ (k⁻¹ * k') ≤ _
    linarith
  · rw [hm, hm]
    refine (hiso k u v).antisymm ?_
    simpa using hiso k⁻¹ (k • u) (k • v)
  · rw [hm]
    exact hdist _ _ g h (by simpa using hf1 hx) (by simpa using hf1 hy)

end ComparisonTheorems.FlowSpace
