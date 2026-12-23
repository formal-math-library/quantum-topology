import Canon.AlgebraicGeometry.Adic.Spectrum
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecificLimits.Basic

section NonarchimedeanFieldAgreement

open Filter Topology Uniformity

variable {K : Type*} [Field K] [TopologicalSpace K]

namespace AbsoluteValue

/-- If the `v`-balls `{y | v (y - x) < ε}` form a basis of neighbourhoods of every point, then the
topology of `K` is the metric topology of `v`. -/
theorem eq_topology_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    ‹TopologicalSpace K› =
      @UniformSpace.toTopologicalSpace K (letI := v.toNormedField; inferInstance) := by
  let _ := v.toNormedField
  refine TopologicalSpace.ext_nhds fun x => (h x).eq_of_same_basis ?_
  convert Metric.nhds_basis_ball (x := x) using 1
  ext ε y
  rw [Metric.mem_ball, dist_eq_norm]
  rfl

/-- If the topology of `K` is the metric topology of `v`, then the `v`-balls form a basis of
neighbourhoods of every point. -/
theorem hasBasis_of_eq_topology (v : AbsoluteValue K ℝ)
    (e : ‹TopologicalSpace K› =
      @UniformSpace.toTopologicalSpace K (letI := v.toNormedField; inferInstance))
    (x : K) : (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε} := by
  subst e
  let _ := v.toNormedField
  convert Metric.nhds_basis_ball (x := x) using 1
  ext ε y
  rw [Metric.mem_ball, dist_eq_norm]
  rfl

/-- If the `v`-balls form neighbourhood bases, then `K` is a topological field. -/
theorem isTopologicalDivisionRing_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    IsTopologicalDivisionRing K := by
  have e := v.eq_topology_of_hasBasis h
  subst e
  let _ := v.toNormedField
  infer_instance

/-- If the `v`-balls form neighbourhood bases, then `K` is a topological additive group. -/
theorem isTopologicalAddGroup_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    IsTopologicalAddGroup K :=
  letI := v.isTopologicalDivisionRing_of_hasBasis h
  inferInstance

/-- When the `v`-balls form neighbourhood bases, `v` is nontrivial if and only if the topology of
`K` is not discrete. -/
theorem isNontrivial_iff_not_discreteTopology_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    v.IsNontrivial ↔ ¬ DiscreteTopology K := by
  constructor
  · rintro ⟨x, hx0, hx1⟩ hd
    obtain ⟨y, hy0, hy1⟩ : ∃ y : K, y ≠ 0 ∧ v y < 1 := by
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact ⟨x, hx0, hlt⟩
      · exact ⟨x⁻¹, inv_ne_zero hx0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt⟩
    obtain ⟨ε, hε, hsub⟩ := (h 0).mem_iff.1
      ((isOpen_discrete _).mem_nhds (Set.mem_singleton (0 : K)))
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg y) hy1).eventually
      (gt_mem_nhds hε)).exists
    have hmem : y ^ n ∈ ({0} : Set K) := hsub (by
      change v (y ^ n - 0) < ε
      rwa [sub_zero, map_pow])
    exact pow_ne_zero n hy0 hmem
  · intro hnd
    by_contra hv
    refine hnd (discreteTopology_iff_nhds.2 fun x => le_antisymm ?_ (pure_le_nhds x))
    refine le_pure_iff.2 (Filter.mem_of_superset ((h x).mem_of_mem one_pos) fun y hy => ?_)
    by_contra hyx
    have h1 : v (y - x) = 1 := v.not_isNontrivial_apply hv (sub_ne_zero.2 hyx)
    change v (y - x) < 1 at hy
    rw [h1] at hy
    exact lt_irrefl _ hy

/-- When the `v`-balls form neighbourhood bases, the uniformity of the additive group of `K` has
the basis of the entourages `{(x, y) | v (y - x) < ε}`. -/
theorem hasBasis_uniformity_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    (@uniformity K (@IsTopologicalAddGroup.rightUniformSpace K _ _
      (v.isTopologicalAddGroup_of_hasBasis h))).HasBasis (fun ε : ℝ => 0 < ε)
      fun ε => {p : K × K | v (p.2 - p.1) < ε} := by
  let _ := v.isTopologicalAddGroup_of_hasBasis h
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  rw [uniformity_eq_comap_nhds_zero']
  convert (h 0).comap (fun p : K × K => p.2 + -p.1) using 1
  ext ε p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_eq_add_neg, neg_zero, add_zero]

/-- When the `v`-balls form neighbourhood bases, every `v`-Cauchy sequence converges if and only if
`K` is complete for the uniformity of its additive group. -/
theorem exists_tendsto_iff_completeSpace_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    (∀ u : ℕ → K, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, v (u m - u n) < ε) →
        ∃ L, Tendsto u atTop (𝓝 L)) ↔
      @CompleteSpace K (@IsTopologicalAddGroup.rightUniformSpace K _ _
        (v.isTopologicalAddGroup_of_hasBasis h)) := by
  have hU := v.hasBasis_uniformity_of_hasBasis h
  let _ := v.isTopologicalAddGroup_of_hasBasis h
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  have hcauchy : ∀ u : ℕ → K, CauchySeq u ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, v (u m - u n) < ε := fun u => by
    rw [hU.cauchySeq_iff]
    exact ⟨fun H ε hε => (H ε hε).imp fun N hN m hm n hn => hN n hn m hm,
      fun H ε hε => (H ε hε).imp fun N hN m hm n hn => hN n hn m hm⟩
  constructor
  · intro H
    have : (𝓤 K).IsCountablyGenerated :=
      (hU.to_hasBasis (p' := fun _ : ℕ => True)
        (s' := fun n => {p : K × K | v (p.2 - p.1) < 1 / ((n : ℝ) + 1)})
        (fun ε hε => by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact ⟨n, trivial, fun p hp => lt_trans hp hn⟩)
        (fun n _ => ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, subset_rfl⟩)).isCountablyGenerated
    exact UniformSpace.complete_of_cauchySeq_tendsto fun u hu => H u ((hcauchy u).1 hu)
  · intro _ u hu
    exact cauchySeq_tendsto_of_complete ((hcauchy u).2 hu)

/-- When the `v`-balls form neighbourhood bases, every `v`-Cauchy sequence converges if and only if
`K` is complete for the metric `(x, y) ↦ v (y - x)`. -/
theorem exists_tendsto_iff_completeSpace_metric_of_hasBasis (v : AbsoluteValue K ℝ)
    (h : ∀ x : K, (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {y | v (y - x) < ε}) :
    (∀ u : ℕ → K, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, v (u m - u n) < ε) →
        ∃ L, Tendsto u atTop (𝓝 L)) ↔
      @CompleteSpace K (letI := v.toNormedField; inferInstance) := by
  have e := v.eq_topology_of_hasBasis h
  subst e
  let _ := v.toNormedField
  have hcauchy : ∀ u : ℕ → K, CauchySeq u ↔
      ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, v (u m - u n) < ε := fun u => by
    rw [Metric.cauchySeq_iff]
    simp only [dist_eq_norm]
    rfl
  constructor
  · intro H
    exact Metric.complete_of_cauchySeq_tendsto fun u hu => H u ((hcauchy u).1 hu)
  · intro _ u hu
    exact cauchySeq_tendsto_of_complete ((hcauchy u).2 hu)

/-- The printed definition, for a given absolute value: `|·| = v` is a nonarchimedean norm on `K`
inducing its topology, the topology is not discrete, and `K` is complete with respect to `|·|`.
This matches the notion of a nonarchimedean field in the sources below.
See more: scholze-weinstein-berkeley, Definition 4.2.3.
See more: fontaine-ouyang, Definition A.13.
See more: scholze-perfectoid-spaces, Definition 2.1 (phrased via a nontrivial rank-1 valuation;
completeness assumed just after it). -/
def IsCompleteNondiscreteNonarchimedeanNorm (v : AbsoluteValue K ℝ) : Prop :=
  IsNonarchimedean v ∧
    ‹TopologicalSpace K› =
      @UniformSpace.toTopologicalSpace K (letI := v.toNormedField; inferInstance) ∧
    ¬ DiscreteTopology K ∧ @CompleteSpace K (letI := v.toNormedField; inferInstance)

theorem definesNonarchimedeanField_iff_isCompleteNondiscreteNonarchimedeanNorm
    (v : AbsoluteValue K ℝ) :
    v.DefinesNonarchimedeanField ↔ v.IsCompleteNondiscreteNonarchimedeanNorm := by
  constructor
  · intro hv
    exact ⟨hv.isNonarchimedean, v.eq_topology_of_hasBasis hv.hasBasis_nhds,
      (v.isNontrivial_iff_not_discreteTopology_of_hasBasis hv.hasBasis_nhds).1 hv.isNontrivial,
      (v.exists_tendsto_iff_completeSpace_metric_of_hasBasis hv.hasBasis_nhds).1
        hv.exists_tendsto⟩
  · rintro ⟨hna, e, hnd, hc⟩
    have h := v.hasBasis_of_eq_topology e
    exact ⟨hna, (v.isNontrivial_iff_not_discreteTopology_of_hasBasis h).2 hnd, h,
      (v.exists_tendsto_iff_completeSpace_metric_of_hasBasis h).2 hc⟩

end AbsoluteValue

variable (K) in
/-- The printed definition: `K` is a topological field, complete for the uniformity of its
additive group and not discrete, whose topology is induced by a nonarchimedean (multiplicative)
absolute value.
See more: scholze-weinstein-berkeley, Definition 4.2.3. -/
def IsCompleteNondiscreteNonarchimedeanNormedField : Prop :=
  ∃ hK : IsTopologicalDivisionRing K,
    @CompleteSpace K (@IsTopologicalAddGroup.rightUniformSpace K _ _ (letI := hK; inferInstance)) ∧
    ¬ DiscreteTopology K ∧
    ∃ v : AbsoluteValue K ℝ, IsNonarchimedean v ∧
      ‹TopologicalSpace K› =
        @UniformSpace.toTopologicalSpace K (letI := v.toNormedField; inferInstance)

theorem isNonarchimedeanField_iff_isCompleteNondiscreteNonarchimedeanNormedField :
    IsNonarchimedeanField K ↔ IsCompleteNondiscreteNonarchimedeanNormedField K := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v.isTopologicalDivisionRing_of_hasBasis hv.hasBasis_nhds,
      (v.exists_tendsto_iff_completeSpace_of_hasBasis hv.hasBasis_nhds).1 hv.exists_tendsto,
      (v.isNontrivial_iff_not_discreteTopology_of_hasBasis hv.hasBasis_nhds).1 hv.isNontrivial,
      v, hv.isNonarchimedean, v.eq_topology_of_hasBasis hv.hasBasis_nhds⟩
  · rintro ⟨hK, hc, hnd, v, hna, e⟩
    have h := v.hasBasis_of_eq_topology e
    exact ⟨v, hna, (v.isNontrivial_iff_not_discreteTopology_of_hasBasis h).2 hnd, h,
      (v.exists_tendsto_iff_completeSpace_of_hasBasis h).2 hc⟩

/-- The characterisation by Mathlib's normed fields: `K` is a nonarchimedean field if and only if
`K` carries a nontrivially normed field structure, with the same field operations, inducing its
topology, whose distance is ultrametric and which is complete. -/
theorem isNonarchimedeanField_iff_exists_nontriviallyNormedField :
    IsNonarchimedeanField K ↔ ∃ N : NontriviallyNormedField K,
      N.toNormedField.toField = ‹Field K› ∧
      @UniformSpace.toTopologicalSpace K (letI := N; inferInstance) = ‹TopologicalSpace K› ∧
      @IsUltrametricDist K (letI := N; inferInstance) ∧
      @CompleteSpace K (letI := N; inferInstance) := by
  constructor
  · rintro ⟨v, hv⟩
    have hc := (v.exists_tendsto_iff_completeSpace_metric_of_hasBasis hv.hasBasis_nhds).1
      hv.exists_tendsto
    have e := v.eq_topology_of_hasBasis hv.hasBasis_nhds
    let _ := v.toNormedField
    obtain ⟨x, hx0, hx1⟩ := hv.isNontrivial
    exact ⟨NontriviallyNormedField.ofNormNeOne ⟨x, hx0, hx1⟩, rfl, e.symm,
      IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hv.isNonarchimedean, hc⟩
  · rintro ⟨N, hF, hT, hU, hC⟩
    subst hF hT
    let _ := N
    have hv : ∀ a : K, NormedField.toAbsoluteValue K a = ‖a‖ := fun _ => rfl
    refine ⟨⟨NormedField.toAbsoluteValue K, IsUltrametricDist.isNonarchimedean_norm, ?_,
      fun x => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
      exact ⟨x, ne_of_apply_ne norm (by rw [norm_zero]; exact (zero_lt_one.trans hx).ne'),
        by rw [hv]; exact hx.ne'⟩
    · convert Metric.nhds_basis_ball (x := x) using 1
      ext ε y
      rw [Metric.mem_ball, dist_eq_norm]
      rfl
    · exact cauchySeq_tendsto_of_complete
        (Metric.cauchySeq_iff.2 fun ε hε => by
          simpa only [ge_iff_le, dist_eq_norm, hv] using hu ε hε)

/-- A nonarchimedean field is not discrete. -/
theorem IsNonarchimedeanField.not_discreteTopology [IsNonarchimedeanField K] :
    ¬ DiscreteTopology K :=
  ((isNonarchimedeanField_iff_isCompleteNondiscreteNonarchimedeanNormedField (K := K)).1
    ‹_›).2.2.1

/-- A nonarchimedean field is a topological field, complete for the uniformity of its additive
group. -/
theorem IsNonarchimedeanField.exists_completeSpace [IsNonarchimedeanField K] :
    ∃ hK : IsTopologicalDivisionRing K,
      @CompleteSpace K
        (@IsTopologicalAddGroup.rightUniformSpace K _ _ (letI := hK; inferInstance)) :=
  let ⟨hK, hc, _⟩ :=
    (isNonarchimedeanField_iff_isCompleteNondiscreteNonarchimedeanNormedField (K := K)).1 ‹_›
  ⟨hK, hc⟩

end NonarchimedeanFieldAgreement
