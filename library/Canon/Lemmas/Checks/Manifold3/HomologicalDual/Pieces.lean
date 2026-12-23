/-
Chains on the parts of a compact orientable surface.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Surface.ChiMinus

/-!
# Chains on the parts of a compact orientable surface

A singular chain of a space that is cut into open parts is the sum of its parts.  The interior of
each part of a compact orientable surface is connected, and the surface has a chain with boundary in
the boundary of the surface that generates the local homology at every interior point.

## Main results

* `Checks.HomologicalDual.exists_sum_of_isOpen_cover`: the parts of a chain.
* `Checks.HomologicalDual.relChainClass_sum_eq`: the local class of a part.
* `Checks.HomologicalDual.isPreconnected_diff_boundary`: the interior of a part is connected.
* `Checks.HomologicalDual.exists_chain_span_relChainClass`: the generating chain.
-/

open AlgebraicTopology Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomologicalDual

/-- **The parts of a chain.**  A chain of a space that is cut into open parts is the sum of chains
carried by the parts, whose boundaries lie where the boundary of the chain lies. -/
theorem exists_sum_of_isOpen_cover {X : Type} [TopologicalSpace X] {κ : Type*} [Fintype κ]
    {C : κ → Set X} (hC : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = univ) {A : Set X} {n : ℕ} {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X A (n - 1)) :
    ∃ w : κ → singularChain X n, (∀ j, w j ∈ singularChainsIn X (C j) n) ∧
      (∀ j, singularChainBoundary X n (w j) ∈ singularChainsIn X A (n - 1)) ∧ ∑ j, w j = z := by
  classical
  have hcl : ∀ j, IsOpen (C j)ᶜ := fun j => by
    have h : (C j)ᶜ = ⋃ i ∈ {i | i ≠ j}, C i := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.superset (mem_univ x))
        exact ⟨i, fun h => hx (h ▸ hi), hi⟩
      · rintro ⟨i, hij, hi⟩ hj
        exact disjoint_left.1 (hdisj hij) hi hj
    rw [h]
    exact isOpen_biUnion fun i _ => hC i
  have hsplit : ∀ j, ∃ u ∈ singularChainsIn X (C j) n, ∃ v ∈ singularChainsIn X (C j)ᶜ n,
      z = u + v := fun j =>
    exists_add_of_mem_singularChainsIn_union_of_disjoint (hC j) (hcl j) disjoint_compl_right
      ((mem_singularChainsIn_iff z).2 fun σ _ t => by rw [union_compl_self]; exact mem_univ _)
  choose w hw v hv hwv using hsplit
  refine ⟨w, hw, fun j => ?_, ?_⟩
  · rw [mem_singularChainsIn_iff]
    intro σ hσ t
    have h1 := singularChainBoundary_mem_singularChainsIn (hw j)
    have h2 := singularChainBoundary_mem_singularChainsIn (hv j)
    have h3 : singularChainBoundary X n (v j) σ = 0 := by
      by_contra h
      exact (mem_singularChainsIn_iff _).1 h2 σ (Finsupp.mem_support_iff.2 h) t
        ((mem_singularChainsIn_iff _).1 h1 σ hσ t)
    refine (mem_singularChainsIn_iff _).1 hz σ ?_ t
    rw [hwv j, map_add, Finsupp.mem_support_iff, Finsupp.add_apply, h3, add_zero]
    exact Finsupp.mem_support_iff.1 hσ
  · -- the difference avoids every part
    have h : ∀ i, z - ∑ j, w j ∈ singularChainsIn X (C i)ᶜ n := fun i => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwv i, add_sub_add_left_eq_sub]
      refine sub_mem (hv i) (sum_mem fun j hj => singularChainsIn_mono ?_ n (hw j))
      exact fun x hx hx' => disjoint_left.1 (hdisj (Finset.ne_of_mem_erase hj)) hx hx'
    refine (sub_eq_zero.1 ?_).symm
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.superset
      (mem_univ (SingularSimplex.toMap σ (stdSimplex.vertex 0))))
    exact (mem_singularChainsIn_iff _).1 (h i) σ hσ _ hi

/-- The interior of a compact connected open part of a surface is connected. -/
theorem isPreconnected_diff_boundary {S : Type*} [TopologicalSpace S] {C : Set S} (hC : IsOpen C)
    {g n : ℕ} (h : Surface.IsOfType C g n 0) : IsPreconnected (C \ boundary 2 S) := by
  have := h.compactSpace
  have := h.connectedSpace
  have h1 := (isPreconnected_compl_boundary h.isTopologicalManifold).image Subtype.val
    continuous_subtype_val.continuousOn
  rwa [boundary_subtype_of_isOpen hC, ← preimage_compl, Subtype.image_preimage_coe,
    ← sdiff_eq] at h1

/-- At a point of one part a chain and its part there have the same class in local homology. -/
theorem relChainClass_sum_eq {X : Type} [TopologicalSpace X] {κ : Type*} [Fintype κ]
    {C : κ → Set X} (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) {n : ℕ}
    {w : κ → singularChain X n} (hw : ∀ j, w j ∈ singularChainsIn X (C j) n) {i : κ} {x : X}
    (hx : x ∈ C i) (hb : singularChainBoundary X n (w i) ∈ singularChainsIn X {x}ᶜ (n - 1)) :
    relChainClass {x}ᶜ n (∑ j, w j) = relChainClass {x}ᶜ n (w i) := by
  classical
  refine (relChainClass_eq_of_homologousRel hb (.of_sub (.of_mem ?_))).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
  refine sum_mem fun j hj => singularChainsIn_mono (fun y hy h => ?_) n (hw j)
  exact disjoint_left.1 (hdisj (Finset.ne_of_mem_erase hj)) hy (mem_singleton_iff.1 h ▸ hx)

/-- An open embedding of a surface carries a fundamental cycle to a chain that generates the local
homology at the images of the interior points. -/
theorem span_relChainClass_push {F S : Type} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace S] [T1Space S]
    {o : Manifold.Orientation (𝓡∂ 2) F} {μ : singularChain F 2}
    (hμ : Manifold.IsFundamentalCycle o μ) {f : C(F, S)} (hf : IsOpenEmbedding f) {x : F}
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    Submodule.span ℤ {relChainClass {f x}ᶜ 2 (singularChainPush 2 f μ)} = ⊤ := by
  have hfx : f '' {x} = {f x} := image_singleton
  have hbd : ∀ y ∈ (𝓡∂ 2).boundary F, f y ∈ ({f x}ᶜ : Set S) := fun y hy h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (hf.injective h ▸ hy)
  have hb : singularChainBoundary S 2 (singularChainPush 2 f μ) ∈ singularChainsIn S {f x}ᶜ 1 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 1 f hbd hμ.2.1
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq ({f x}ᶜ : Set S) 1 κ
  obtain ⟨b, hb', h1⟩ := exists_homologousRel_singularChainPush hf (K := {x})
    (by rw [hfx]; exact isClosed_singleton) c (by rwa [hfx])
  obtain ⟨a, ha⟩ := Manifold.IsLocalCycleAt.exists_homologousRel_zsmul hμ.1 hx (hμ.2.2 x hx) hb'
  have h2 := h1.trans (ha.singularChainPush_compl hf.injective).symm
  rw [hfx, map_zsmul] at h2
  rw [relChainClass_eq_of_homologousRel (n := 2) hc h2, relChainClass_zsmul (n := 2) hb]
  exact zsmul_mem (Submodule.mem_span_singleton_self _) a

/-- **A generating chain.**  A compact orientable surface has a chain with boundary in the boundary
of the surface that generates the local homology at every interior point. -/
theorem exists_chain_span_relChainClass {S : Type} [TopologicalSpace S] [T2Space S] {k : ℕ}
    (h : Surface.HasChiMinus S k) :
    ∃ z : singularChain S 2, singularChainBoundary S 2 z ∈ singularChainsIn S (boundary 2 S) 1 ∧
      ∀ s ∈ (boundary 2 S)ᶜ, Submodule.span ℤ {relChainClass {s}ᶜ 2 z} = ⊤ := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, -⟩ := h
  have hpart : ∀ j, ∃ w ∈ singularChainsIn S (C j) 2,
      singularChainBoundary S 2 w ∈ singularChainsIn S (boundary 2 S) 1 ∧
        ∀ s ∈ C j, s ∉ boundary 2 S → Submodule.span ℤ {relChainClass {s}ᶜ 2 w} = ⊤ := fun j => by
    obtain ⟨N, W, ⟨e⟩⟩ := (htype j).exists_bordism
    obtain ⟨μ, hμ⟩ := W.exists_isFundamentalCycle
    let f : C(W.carrier, S) := ⟨fun x => (e x : S), by fun_prop⟩
    have hf : IsOpenEmbedding f := (hopen j).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
    have hfb : ∀ x, f x ∈ boundary 2 S ↔ x ∈ (𝓡∂ 2).boundary W.carrier := fun x => by
      rw [mem_boundary_iff_of_isOpenEmbedding hf, boundary_eq_modelBoundary]
    refine ⟨singularChainPush 2 f μ, singularChainPush_mem_singularChainsIn_of_forall _ _
      (fun x => (e x).2) _, ?_, fun s hs hsb => ?_⟩
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn 1 f (fun x hx => (hfb x).2 hx) hμ.2.1
    · obtain ⟨x, rfl⟩ : ∃ x, f x = s := ⟨e.symm ⟨s, hs⟩, by simp [f]⟩
      exact span_relChainClass_push hμ hf (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2
        fun h => hsb ((hfb x).2 h))
  choose w hw hwb hgen using hpart
  refine ⟨∑ j, w j, by rw [map_sum]; exact sum_mem fun j _ => hwb j, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.superset (mem_univ s))
  have hb := singularChainsIn_mono (subset_compl_singleton_iff.2 hs) 1 (hwb i)
  rw [relChainClass_sum_eq (n := 2) hdisj hw hi hb]
  exact hgen i s hi hs

end Checks.HomologicalDual
