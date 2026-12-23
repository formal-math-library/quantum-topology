import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimitProd

namespace DirectLimitProdSanity

open Set Topology RealInfinity

/-- The bridge applied at `ℝ^∞`: the direct limit topology of the stages `ℝᵏ` makes `ℝ^∞` their
sequential colimit.
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem realInfinity_isSeqColimit :
    @IsSeqUnion RealInfinity
      (directLimitTopology RealInfinity.stage RealInfinity.stageTopology)
      (fun k ↦ RealInfinity.stage k) RealInfinity.stageTopology
      fun k ↦ ((↑) : RealInfinity.stage k → RealInfinity) :=
  isSeqColimit_directLimitTopology stage_subset_succ exists_stage_mem continuous_inclusion_stage

/-- The converse applied at `ℝ^∞` with each stage `ℝᵏ` carrying the subspace topology from
`ℝ^∞`: the topology of `ℝ^∞` is the direct limit of `ℝ¹ ⊂ ℝ² ⊂ ⋯` as subspaces, as the print
phrases it. Not true by definition: it needs the stages to be subspaces.
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem realInfinity_eq_directLimitTopology_subspace :
    (inferInstance : TopologicalSpace RealInfinity) =
      directLimitTopology RealInfinity.stage fun _ ↦ instTopologicalSpaceSubtype := by
  have h : (fun k ↦ (instTopologicalSpaceSubtype : TopologicalSpace (stage k))) = stageTopology :=
    funext fun k ↦ (stageTopology_eq_induced k).symm
  refine IsSeqUnion.eq_directLimitTopology ?_
  rw [h]
  exact isSeqColimit_stage

/-- The converse applied at `ℝ^∞` (with the topologies of the stages given by coordinates): the topology of `ℝ^∞` is the direct limit topology
of its stages, read back from the sequential-colimit property.
Original citation: Milnor, Stasheff, Characteristic Classes, §5.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §4.5.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem realInfinity_eq_directLimitTopology :
    (inferInstance : TopologicalSpace RealInfinity) =
      directLimitTopology RealInfinity.stage RealInfinity.stageTopology :=
  IsSeqUnion.eq_directLimitTopology isSeqColimit_stage

/-- Milnor–Stasheff Lemma 5.5 at `A = B = ℝ^∞` (the case used for Lemma 5.4): the product
topology of `ℝ^∞ × ℝ^∞` is the direct limit topology of the stages `ℝᵏ × ℝᵏ`.
Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem realInfinity_prod_eq_directLimitTopology :
    (inferInstance : TopologicalSpace (RealInfinity × RealInfinity)) =
      directLimitTopology (fun k ↦ RealInfinity.stage k ×ˢ RealInfinity.stage k)
        (fun k ↦ TopologicalSpace.induced (Equiv.Set.prod _ _)
          (@instTopologicalSpaceProd _ _ (stageTopology k) (stageTopology k))) :=
  let _ := stageTopology
  have _ := locallyCompactSpace_stage
  (congrArg (fun t => @instTopologicalSpaceProd RealInfinity RealInfinity t t)
    RealInfinity.topologicalSpace_eq).trans <| directLimitTopology_prod stage_subset_succ stage_subset_succ exists_stage_mem exists_stage_mem
    continuous_inclusion_stage continuous_inclusion_stage

/-- The set of pairs `(x, y)` with `|x i| + |y i| < 1 / (i + 1)` for every `i` is open in
`ℝ^∞ × ℝ^∞`. It is no product of two sets, and its trace on each `ℝᵏ × ℝᵏ` is cut out by finitely
many strict inequalities; openness in the product topology is what Lemma 5.5 gives.
Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_shrinkingPairBox :
    IsOpen {p : RealInfinity × RealInfinity | ∀ i, |p.1 i| + |p.2 i| < 1 / ((i : ℝ) + 1)} := by
  let _ := stageTopology
  refine (isSeqColimit_prod_stage.isOpen_iff _).2 fun k ↦ ?_
  have hpre : Prod.map ((↑) : stage k → RealInfinity) ((↑) : stage k → RealInfinity) ⁻¹'
      {p : RealInfinity × RealInfinity | ∀ i, |p.1 i| + |p.2 i| < 1 / ((i : ℝ) + 1)} =
      ⋂ i ∈ Finset.range k, {p : stage k × stage k |
        |(p.1 : RealInfinity) i| + |(p.2 : RealInfinity) i| < 1 / ((i : ℝ) + 1)} := by
    ext p
    simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, mem_iInter,
      Finset.mem_range]
    refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
    by_cases hi : i < k
    · exact h i hi
    · rw [p.1.2 i (not_lt.1 hi), p.2.2 i (not_lt.1 hi), abs_zero, add_zero]
      positivity
  rw [hpre]
  refine isOpen_biInter_finset fun i _ ↦ ?_
  have hc : Continuous fun x : stage k ↦ (x : RealInfinity) i :=
    (continuous_apply i).comp continuous_induced_dom
  exact isOpen_lt ((continuous_abs.comp (hc.comp continuous_fst)).add
    (continuous_abs.comp (hc.comp continuous_snd))) continuous_const

/-- Lemma 5.5 with a constant second factor, applied at `ℝ^∞ × ℝ`: the set of `(x, a)` with
`|x i| < 1 / (i + 1) + |a|` for every `i` is open. Its trace on each `ℝᵏ × ℝ` is cut out by
finitely many strict inequalities; the set is no product of two sets.
Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem isOpen_shrinkingBox_real :
    IsOpen {p : RealInfinity × ℝ | ∀ i, |p.1 i| < 1 / ((i : ℝ) + 1) + |p.2|} := by
  let _ := stageTopology
  have _ := locallyCompactSpace_stage
  refine (isSeqColimit_stage.prod_const.isOpen_iff _).2 fun k ↦ ?_
  have hpre : Prod.map ((↑) : stage k → RealInfinity) (id : ℝ → ℝ) ⁻¹'
      {p : RealInfinity × ℝ | ∀ i, |p.1 i| < 1 / ((i : ℝ) + 1) + |p.2|} =
      ⋂ i ∈ Finset.range k, {p : stage k × ℝ |
        |(p.1 : RealInfinity) i| < 1 / ((i : ℝ) + 1) + |p.2|} := by
    ext p
    simp only [mem_preimage, Prod.map_fst, Prod.map_snd, id, mem_ofPred_eq, mem_iInter,
      Finset.mem_range]
    refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
    by_cases hi : i < k
    · exact h i hi
    · rw [p.1.2 i (not_lt.1 hi), abs_zero]
      positivity
  rw [hpre]
  refine isOpen_biInter_finset fun i _ ↦ ?_
  have hc : Continuous fun x : stage k ↦ (x : RealInfinity) i :=
    (continuous_apply i).comp continuous_induced_dom
  exact isOpen_lt (continuous_abs.comp (hc.comp continuous_fst))
    (continuous_const.add (continuous_abs.comp continuous_snd))

/-- The pair `(e₀, e₀)` of first unit vectors lies outside that open set, while `(0, 0)` lies in
it: the set is a proper open neighbourhood of the origin.
Original citation: Milnor, Stasheff, Characteristic Classes, Lemma 5.5.
See more: Glöckner–Gramlich–Hartnick, Final group topologies, Kac-Moody groups and Pontryagin duality,
arXiv:math/0603537, Proposition 4.7.
Catalogue: ht-not-mso-k-mo-k-bso-k-bo-k. -/
theorem shrinkingPairBox_proper :
    ((0 : RealInfinity), (0 : RealInfinity)) ∈
        {p : RealInfinity × RealInfinity | ∀ i, |p.1 i| + |p.2 i| < 1 / ((i : ℝ) + 1)} ∧
      ((show RealInfinity from Finsupp.single 0 1), (show RealInfinity from Finsupp.single 0 1)) ∉
        {p : RealInfinity × RealInfinity | ∀ i, |p.1 i| + |p.2 i| < 1 / ((i : ℝ) + 1)} := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_⟩
  · show |(0 : ℕ →₀ ℝ) i| + |(0 : ℕ →₀ ℝ) i| < _
    simp only [Finsupp.coe_zero, Pi.zero_apply, abs_zero, add_zero]
    positivity
  · have h0 := h 0
    change |(Finsupp.single 0 1 : ℕ →₀ ℝ) 0| + |(Finsupp.single 0 1 : ℕ →₀ ℝ) 0| < _ at h0
    simp only [Finsupp.single_eq_same, abs_one, Nat.cast_zero, zero_add, ne_eq, one_ne_zero,
      not_false_eq_true, div_self] at h0
    norm_num at h0

end DirectLimitProdSanity
