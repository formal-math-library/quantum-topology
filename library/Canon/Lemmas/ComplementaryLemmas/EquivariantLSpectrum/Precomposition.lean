import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ThomSpace

/-!
# Precomposition on Thom spaces

Precomposition with a fixed pair `(m, v)` is a continuous map of Thom spaces over compact sets of
linear isometries.

## Main results

* `ComplementaryLemmas.IsThomContinuous.comp_right`: families that are continuous on Thom spaces stay so
  after precomposition.
-/

open CategoryTheory CoordinateFree OnePoint Topology

noncomputable section

namespace ComplementaryLemmas

variable {E E' F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : Submodule ℝ E} {V' : Submodule ℝ E'} {W : Submodule ℝ F}

attribute [local instance] FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace

/-- Precomposition with a linear isometry is continuous. -/
theorem continuous_isometry_precomp (m : LinearIsometrySpace E E') :
    Continuous fun f : LinearIsometrySpace E' F =>
      (⟨f.toLinearIsometry.comp m.toLinearIsometry⟩ : LinearIsometrySpace E F) :=
  continuous_induced_rng.2 (((@ContinuousMap.continuous_precomp _ _ _
    (colimitTopology _) (colimitTopology _) (colimitTopology F) m.toContinuousMap).comp
      (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))).congr fun _ => rfl)

variable [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W]

/-- Precomposition with a fixed pair preserves continuity on Thom spaces. -/
theorem IsThomContinuous.comp_right {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {y₀ : Y}
    {κ : ThomPoint V W → T → Y} (hκ : IsThomContinuous y₀ κ) (m : ThomPoint V V') :
    IsThomContinuous y₀ fun (p : ThomPoint V' W) t => κ (p.comp m) t := by
  intro K hK
  let c (f : LinearIsometrySpace E' F) : LinearIsometrySpace E F :=
    ⟨f.toLinearIsometry.comp m.isometry.toLinearIsometry⟩
  have hc : Continuous c := continuous_isometry_precomp m.isometry
  let φ (z : {p : ThomPoint V' W // p.isometry ∈ K}) :
      {p : ThomPoint V W // p.isometry ∈ c '' K} := ⟨z.1.comp m, _, z.2, rfl⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (ThomPoint.isEmbedding_pair.continuous_iff.2 ?_) _
    refine ((hc.comp ThomPoint.continuous_isometry).comp continuous_subtype_val).prodMk ?_
    exact (ThomPoint.continuous_apply_subspace.comp ((ThomPoint.continuous_isometry.comp
      continuous_subtype_val).prodMk (continuous_const (y := (⟨m.vector, m.vector_mem⟩ : V'))))).add
        (ThomPoint.continuous_vector.comp continuous_subtype_val)
  have hprop (s : Set {p : ThomPoint V W // p.isometry ∈ c '' K}) (hs : IsCompact s) :
      IsCompact (φ ⁻¹' s) := by
    obtain ⟨r, hr⟩ := (hs.image (ThomPoint.continuous_vector.comp
      continuous_subtype_val)).isBounded.subset_closedBall 0
    have hb : IsCompact {z : {p : ThomPoint V' W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} := by
      refine Subtype.isCompact_iff.2 ?_
      have he : Subtype.val '' {z : {p : ThomPoint V' W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} =
          {p : ThomPoint V' W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
        Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
      exact he ▸ ThomPoint.isCompact_part hK r
    refine hb.of_isClosed_subset (hs.isClosed.preimage hφ) fun z hz => ?_
    have hn : ‖z.1.isometry m.vector + z.1.vector‖ ≤ r := by
      have := hr (Set.mem_image_of_mem _ hz)
      rwa [mem_closedBall_zero_iff] at this
    exact (ThomPoint.norm_le_of_inner_eq_zero (z.1.inner_eq_zero _ m.vector_mem)).2.trans hn
  have hmap : Continuous (OnePoint.map φ) := by
    refine OnePoint.continuous_map hφ ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs =>
      ⟨_, hprop s hs, fun z hz => hz⟩
  refine ((hκ _ (hK.image hc)).comp ((hmap.comp continuous_fst).prodMk continuous_snd)).congr
    fun q => ?_
  obtain ⟨q, t⟩ := q
  induction q using OnePoint.rec <;> rfl

end ComplementaryLemmas
