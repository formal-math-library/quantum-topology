/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldClusterComplex

/-!
# The cluster complex is given by its maximal simplices

A simplicial complex on the cluster variables is the cluster complex exactly when its maximal
simplices are the clusters and every simplex lies in a maximal one.

## Main results

* `Cluster.SemifieldSeed.mem_clusterComplex_iff`: the simplices are the nonempty finite parts of the
  clusters.
* `Cluster.SemifieldSeed.eq_clusterComplex_iff`: the cluster complex by its maximal simplices.
-/

namespace Cluster.SemifieldSeed

open ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S₀ : SemifieldSeed P F ι}

/-- The simplices of the cluster complex are the nonempty finite parts of the clusters. -/
theorem mem_clusterComplex_iff {s : Finset {z : F // z ∈ S₀.clusterVariables}} :
    s ∈ S₀.clusterComplex ↔ s.Nonempty ∧ ∃ C : S₀.SeedClass, ↑s ⊆ C.cluster :=
  and_congr_right fun _ => ⟨fun ⟨S, hS, h⟩ => ⟨SeedClass.mk S₀ S hS, h⟩, fun ⟨C, hC⟩ => by
    obtain ⟨⟨S, hS⟩, rfl⟩ := Quot.exists_rep C
    exact ⟨S, hS, hC⟩⟩

/-- A cluster is finite and has one variable for each label. -/
theorem SeedClass.exists_coe_eq_cluster (C : S₀.SeedClass) :
    ∃ c : Finset {z : F // z ∈ S₀.clusterVariables}, ↑c = C.cluster ∧ c.card = Fintype.card ι := by
  obtain ⟨⟨S, hS⟩, rfl⟩ := Quot.exists_rep C
  let x : ι ↪ {z : F // z ∈ S₀.clusterVariables} :=
    ⟨fun i => ⟨S.x i, Set.mem_iUnion₂_of_mem hS (Set.mem_range_self i)⟩, fun i j h =>
      S.algebraicIndependent.injective (Subtype.ext_iff.1 h)⟩
  refine ⟨Finset.univ.map x, ?_, Finset.card_map x⟩
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
  exact Set.ext fun z => exists_congr fun i => Subtype.ext_iff

/-- **The cluster complex by its maximal simplices.**  With at least one label, it is the simplicial
complex on the cluster variables in which every simplex lies in a maximal one and the maximal
simplices are the clusters. -/
theorem eq_clusterComplex_iff [Nonempty ι]
    {K : AbstractSimplicialComplex {z : F // z ∈ S₀.clusterVariables}} :
    K = S₀.clusterComplex ↔ (∀ s ∈ K, ∃ t, s ⊆ t ∧ Maximal (· ∈ K) t) ∧
      ∀ t : Finset {z : F // z ∈ S₀.clusterVariables},
        Maximal (· ∈ K) t ↔ ∃ C : S₀.SeedClass, ↑t = C.cluster := by
  constructor
  · rintro rfl
    have hmax {t : Finset {z : F // z ∈ S₀.clusterVariables}} {C : S₀.SeedClass}
        (ht : ↑t = C.cluster) : Maximal (· ∈ S₀.clusterComplex) t := by
      obtain ⟨c, hc, hcard⟩ := C.exists_coe_eq_cluster
      obtain rfl : t = c := Finset.coe_injective (ht.trans hc.symm)
      refine ⟨mem_clusterComplex_iff.2 ⟨Finset.card_pos.1 (hcard ▸ Fintype.card_pos), C, ht.le⟩,
        fun s hs hts => ?_⟩
      obtain ⟨-, D, hD⟩ := mem_clusterComplex_iff.1 hs
      obtain ⟨d, hd, hdcard⟩ := D.exists_coe_eq_cluster
      rw [← hd, Finset.coe_subset] at hD
      exact (Finset.eq_of_subset_of_card_le hts
        ((Finset.card_le_card hD).trans (hdcard.trans hcard.symm).le)).ge
    have hle {s : Finset {z : F // z ∈ S₀.clusterVariables}} (hs : s ∈ S₀.clusterComplex) :
        ∃ t, s ⊆ t ∧ ∃ C : S₀.SeedClass, ↑t = C.cluster := by
      obtain ⟨-, C, hC⟩ := mem_clusterComplex_iff.1 hs
      obtain ⟨c, hc, -⟩ := C.exists_coe_eq_cluster
      exact ⟨c, Finset.coe_subset.1 (hc ▸ hC), C, hc⟩
    refine ⟨fun s hs => ?_, fun t => ⟨fun ht => ?_, fun ⟨C, hC⟩ => hmax hC⟩⟩
    · obtain ⟨t, hst, C, hC⟩ := hle hs
      exact ⟨t, hst, hmax hC⟩
    · obtain ⟨c, htc, C, hC⟩ := hle ht.1
      exact ⟨C, (ht.eq_of_le (hmax hC).1 htc) ▸ hC⟩
  · rintro ⟨hle, hmax⟩
    refine SetLike.ext fun s => ?_
    rw [mem_clusterComplex_iff]
    constructor
    · intro hs
      obtain ⟨t, hst, ht⟩ := hle s hs
      obtain ⟨C, hC⟩ := (hmax t).1 ht
      exact ⟨(K.isRelLowerSet_faces hs).1, C, hC ▸ Finset.coe_subset.2 hst⟩
    · rintro ⟨hs, C, hC⟩
      obtain ⟨c, hc, -⟩ := C.exists_coe_eq_cluster
      exact (K.isRelLowerSet_faces ((hmax c).2 ⟨C, hc⟩).1).2 (Finset.coe_subset.1 (hc ▸ hC)) hs

end Cluster.SemifieldSeed
