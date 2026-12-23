import Canon.AlgebraicTopology.Spectrum.Equivariant.LSpectrum
import Canon.Lemmas.FoundationalLemmas.GeneratedSpectrum
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.TwistedHalfSmash

/-!
# The part of a Thom space over a compact set of linear isometries

For finite-dimensional subspaces `V` and `W` and a compact set `K` of linear isometries, the pairs
`(f, w)` with `f ∈ K` form a closed subspace of the product of `K` and `W`. So the part of the Thom
space over `K` is a compact Hausdorff space, and `((f, w), v) ↦ f v + w` extends to a continuous map
on one-point compactifications.

## Main results

* `ComplementaryLemmas.ThomPoint.isClosedEmbedding_pair`: the closed embedding.
* `ComplementaryLemmas.ThomPoint.isCompact_part`: a set of pairs with bounded vectors and isometries in a
  compact set has compact closure.
* `ComplementaryLemmas.isThomContinuous_move`: the maps `v ↦ f v + w` of spheres are continuous on Thom
  spaces.
-/

open CategoryTheory CoordinateFree OnePoint Topology
open scoped InnerProductSpace

noncomputable section

namespace ComplementaryLemmas

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : Submodule ℝ E} {W : Submodule ℝ F}

attribute [local instance] FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace

namespace ThomPoint

/-- The pairs `(f, w)` form a subspace of the product. -/
theorem isEmbedding_pair : IsEmbedding fun p : ThomPoint V W => (p.isometry, p.vector) :=
  ⟨⟨rfl⟩, fun _ _ h => ThomPoint.ext (fun x => congrArg (fun q => q.1 x) h) (congrArg Prod.snd h)⟩

instance : T2Space (ThomPoint V W) := isEmbedding_pair.t2Space

/-- The isometry of a pair depends continuously on it. -/
theorem continuous_isometry : Continuous fun p : ThomPoint V W => p.isometry :=
  continuous_fst.comp isEmbedding_pair.continuous

/-- The vector of a pair depends continuously on it. -/
theorem continuous_vector : Continuous fun p : ThomPoint V W => p.vector :=
  continuous_snd.comp isEmbedding_pair.continuous

/-- Evaluation of linear isometries on a finite-dimensional subspace is continuous. -/
theorem continuous_apply_subspace [FiniteDimensional ℝ V] :
    Continuous fun q : LinearIsometrySpace E F × V => q.1 (q.2 : E) :=
  FoundationalLemmas.continuous_linearIsometrySpace_apply_norm V

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The pairs over all linear isometries form a closed subspace of the product. -/
theorem isClosedEmbedding_pair :
    IsClosedEmbedding fun p : ThomPoint V W => (p.isometry, p.vector) := by
  refine ⟨isEmbedding_pair, ?_⟩
  have : Set.range (fun p : ThomPoint V W => (p.isometry, p.vector)) =
      (⋂ v : V, {q : LinearIsometrySpace E F × F | q.1 (v : E) ∈ W ∧ ⟪q.1 (v : E), q.2⟫_ℝ = 0}) ∩
        {q | q.2 ∈ W} := by
    ext q
    refine ⟨?_, fun h => ⟨⟨q.1, q.2, fun v hv => (Set.mem_iInter.1 h.1 ⟨v, hv⟩).1, h.2,
      fun v hv => (Set.mem_iInter.1 h.1 ⟨v, hv⟩).2⟩, rfl⟩⟩
    rintro ⟨p, rfl⟩
    exact ⟨Set.mem_iInter.2 fun v => ⟨p.map_mem _ v.2, p.inner_eq_zero _ v.2⟩, p.vector_mem⟩
  rw [this]
  have hc (v : V) : Continuous fun q : LinearIsometrySpace E F × F => q.1 (v : E) :=
    (continuous_apply_subspace (V := V)).comp (continuous_fst.prodMk continuous_const)
  have hW : IsClosed (W : Set F) := W.closed_of_finiteDimensional
  exact (isClosed_iInter fun v => (hW.preimage (hc v)).inter
    (isClosed_eq ((hc v).inner continuous_snd) continuous_const)).inter (hW.preimage continuous_snd)

/-- The pairs with isometry in a compact set and bounded vector form a compact set. -/
theorem isCompact_part {K : Set (LinearIsometrySpace E F)} (hK : IsCompact K) (r : ℝ) :
    IsCompact {p : ThomPoint V W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} := by
  have hb : IsCompact ((Subtype.val : W → F) '' Metric.closedBall 0 r) :=
    (isCompact_closedBall (0 : W) r).image continuous_subtype_val
  have he : {p : ThomPoint V W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} =
      (fun p : ThomPoint V W => (p.isometry, p.vector)) ⁻¹'
        (K ×ˢ ((Subtype.val : W → F) '' Metric.closedBall 0 r)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_image, mem_closedBall_zero_iff]
    exact and_congr_right fun _ => ⟨fun h => ⟨⟨p.vector, p.vector_mem⟩, h, rfl⟩,
      fun ⟨w, hw, h⟩ => h ▸ hw⟩
  exact he ▸ isClosedEmbedding_pair.isCompact_preimage (hK.prod hb)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- If `x ⊥ a` then `‖x‖` and `‖a‖` are at most `‖x + a‖`. -/
theorem norm_le_of_inner_eq_zero {x a : F} (h : ⟪x, a⟫_ℝ = 0) :
    ‖x‖ ≤ ‖x + a‖ ∧ ‖a‖ ≤ ‖x + a‖ := by
  have hsq : ‖x + a‖ * ‖x + a‖ = ‖x‖ * ‖x‖ + ‖a‖ * ‖a‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_real h
  have h0 := norm_nonneg (x + a)
  have h1 := norm_nonneg x
  have h2 := norm_nonneg a
  constructor <;> nlinarith

/-- The map `v ↦ f v + w` of a pair `(f, w)`. -/
def move (p : ThomPoint V W) (v : V) : W :=
  ⟨p.isometry v + p.vector, add_mem (p.map_mem _ v.2) p.vector_mem⟩

end ThomPoint

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The maps `v ↦ f v + w` of spheres are continuous on Thom spaces. -/
theorem isThomContinuous_move : IsThomContinuous (∞ : OnePoint W)
    fun (p : ThomPoint V W) (x : OnePoint V) => OnePoint.map p.move x := by
  intro K hK
  let φ (z : {p : ThomPoint V W // p.isometry ∈ K} × V) : W := z.1.1.move z.2
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact (ThomPoint.continuous_apply_subspace.comp ((ThomPoint.continuous_isometry.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).add
        (ThomPoint.continuous_vector.comp (continuous_subtype_val.comp continuous_fst))
  have hprop (s : Set W) (hs : IsCompact s) : IsCompact (φ ⁻¹' s) := by
    obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall (0 : W)
    have hb : IsCompact ({z : {p : ThomPoint V W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} ×ˢ
        Metric.closedBall (0 : V) r) := by
      refine IsCompact.prod (Subtype.isCompact_iff.2 ?_) (isCompact_closedBall _ _)
      have he : Subtype.val '' {z : {p : ThomPoint V W // p.isometry ∈ K} | ‖z.1.vector‖ ≤ r} =
          {p : ThomPoint V W | p.isometry ∈ K ∧ ‖p.vector‖ ≤ r} :=
        Set.ext fun p => ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
      exact he ▸ ThomPoint.isCompact_part hK r
    refine hb.of_isClosed_subset (hs.isClosed.preimage hφ) fun z hz => ?_
    have hn : ‖z.1.1.isometry (z.2 : E) + z.1.1.vector‖ ≤ r := by
      have := hr hz
      rwa [mem_closedBall_zero_iff] at this
    have := ThomPoint.norm_le_of_inner_eq_zero (z.1.1.inner_eq_zero _ z.2.2)
    refine ⟨this.2.trans hn, mem_closedBall_zero_iff.2 ?_⟩
    refine le_trans ?_ (this.1.trans hn)
    exact (z.1.1.isometry.toLinearIsometry.norm_map z.2).ge
  have hmap : Continuous (OnePoint.map φ) := by
    refine OnePoint.continuous_map hφ ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun s hs =>
      ⟨_, hprop s hs, fun z hz => hz⟩
  refine (hmap.comp FoundationalLemmas.SpectrumGenerators.continuous_onePointSmash).congr fun q => ?_
  obtain ⟨z, v⟩ := q
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z => induction v using OnePoint.rec <;> rfl

end ComplementaryLemmas
