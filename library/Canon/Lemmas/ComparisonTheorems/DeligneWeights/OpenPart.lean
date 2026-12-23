/-
The open parts of a compactified hypercovering as open subspaces of the compactifications.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Compact
import Canon.Lemmas.FurtherNotions.WeightFiltration.Neighbourhoods.Contractible
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.FurtherNotions.DeligneWeights

/-!
# The topology of the open parts

The open part `U_p` of a compactified hypercovering is an open subspace of the smooth projective
variety `X_p`.  So its open subsets are metrizable and it has a basis of contractible open sets.

## Main results

* `ComparisonTheorems.DeligneWeights.isOpenEmbedding_inclusion`
* `ComparisonTheorems.DeligneWeights.exists_contractible_openPart`
-/

open Module Module.Grassmannian FurtherNotions FurtherNotions.WeightFiltration Set TopologicalSpace Topology

noncomputable section

namespace ComparisonTheorems.DeligneWeights

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  (H : CompactifiedHypercovering X r) (p : Fin (r + 1))

/-- The points of a smooth projective variety are a metrizable space. -/
theorem metrizableSpace_points (S : SmoothProjectiveVariety) : MetrizableSpace S.points := by
  obtain ⟨n, P, -, ⟨e⟩⟩ := S.isZariskiClosed.exists_homeomorph_zeroSet (finBasis ℂ _)
  exact e.isEmbedding.metrizableSpace

/-- **The open part `U_p` is an open subspace of its compactification.** -/
theorem isOpenEmbedding_inclusion : IsOpenEmbedding (H.inclusion p) := by
  have hcoe := OnePoint.isOpenEmbedding_coe (X := M)
  have hf : Continuous (H.inclusion p) := (H.inclusion p).hom.continuous
  have hg : Continuous fun x => (x, H.toBase p x) := continuous_id.prodMk (H.continuous_toBase p)
  refine ⟨⟨.of_comp hf hg ?_, fun y z h => Subtype.ext (Prod.ext h (OnePoint.coe_injective
    (y.2.symm.trans ((congrArg (H.toBase p) h).trans z.2))))⟩, ?_⟩
  · refine (funext fun y => Prod.ext rfl y.2.symm : Prod.map id OnePoint.some ∘ Subtype.val =
      (fun x => (x, H.toBase p x)) ∘ H.inclusion p) ▸ ?_
    exact (IsInducing.id.prodMap hcoe.isInducing).comp IsInducing.subtypeVal
  · refine (Set.ext fun x => ?_ : H.toBase p ⁻¹' range OnePoint.some = range (H.inclusion p)) ▸
      hcoe.isOpen_range.preimage (H.continuous_toBase p)
    exact ⟨fun ⟨m, hm⟩ => ⟨⟨(x, m), hm.symm⟩, rfl⟩, fun ⟨y, hy⟩ => ⟨y.1.2, hy ▸ y.2.symm⟩⟩

/-- The open subsets of `U_p` are paracompact. -/
theorem paracompactSpace_openPart (V : Opens (H.openPart p)) : ParacompactSpace V := by
  have := metrizableSpace_points (H.levels.obj p)
  have := ((isOpenEmbedding_inclusion H p).isEmbedding.comp
    (IsEmbedding.subtypeVal (p := (· ∈ V)))).metrizableSpace
  let := metrizableSpaceMetric V
  infer_instance

/-- The open part is a Hausdorff space. -/
theorem t2Space_openPart : T2Space (H.openPart p) := by
  have := t2Space_pairs (H.levels.obj p).points
  exact (isOpenEmbedding_inclusion H p).isEmbedding.t2Space

/-- **The open part has a basis of contractible open sets.** -/
theorem exists_contractible_openPart {y : H.openPart p} {U : Opens (H.openPart p)} (hy : y ∈ U) :
    ∃ W ≤ U, y ∈ W ∧ ContractibleSpace W := by
  classical
  have hi := isOpenEmbedding_inclusion H p
  obtain ⟨N, hN, h⟩ := exists_contractibleNeighbourhoods (H.levels.obj p)
    (fun x => if x = H.inclusion p y then H.inclusion p '' U else univ) fun x => by
      split_ifs with hx
      · exact hx ▸ hi.isOpenMap.image_mem_nhds (U.2.mem_nhds hy)
      · exact Filter.univ_mem
  obtain ⟨ho, hyN, hNU⟩ := hN (H.inclusion p y)
  rw [if_pos rfl] at hNU
  have hc := h {H.inclusion p y} (Finset.singleton_nonempty _)
  rw [Finset.set_biInter_singleton] at hc
  have := hc ⟨_, hyN⟩
  exact ⟨⟨H.inclusion p ⁻¹' N (H.inclusion p y), ho.preimage hi.continuous⟩,
    fun z hz => hi.injective.mem_set_image.1 (hNU hz), hyN,
    (hi.isEmbedding.homeomorphOfSubsetRange (hNU.trans (image_subset_range _ _))).contractibleSpace⟩

end ComparisonTheorems.DeligneWeights
