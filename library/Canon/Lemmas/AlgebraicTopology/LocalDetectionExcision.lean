/-
Excision for singular chains relative to the complement of a set, along an open embedding.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.LocalDetection

/-!
# Excision along an open embedding

Let `f : Y → X` be an open embedding and `K` a subset of `Y` whose image is closed in `X`.  The
homology of `Y` relative to the complement of `K` is the homology of `X` relative to the
complement of `f '' K`.  On singular chains: every chain of `X` whose boundary misses `f '' K`
is homologous, relative to the complement of `f '' K`, to the image of a chain of `Y` whose
boundary misses `K`; and a chain of `Y` is homologous to zero relative to the complement of `K`
exactly when its image is so relative to the complement of `f '' K`.  Hence detection at the
points (`AlgebraicTopology.IsLocallyDetected`) passes from a compact subset of `Y` to its image.

The proofs apply the theorem on small simplices to the two open sets `Set.range f` and
`(f '' K)ᶜ`, which cover `X` and meet in `f '' Kᶜ`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary from the chains of degree `i + 1` to the chains of degree `i`. -/
private def boundarySucc (X : Type u) [TopologicalSpace X] (i : ℕ) :
    singularChain X (i + 1) →ₗ[ℤ] singularChain X i :=
  singularChainBoundary X (i + 1)

/-- The boundary of the boundary of a chain vanishes. -/
private theorem boundarySucc_boundarySucc (i : ℕ) (e : singularChain X (i + 2)) :
    boundarySucc X i (boundarySucc X (i + 1) e) = 0 :=
  singularChainBoundary_singularChainBoundary i e

/-- The boundary of the boundary of a chain vanishes, also when the first boundary is the zero
map out of the chains of degree zero. -/
private theorem singularChainBoundary_boundarySucc (i : ℕ) (e : singularChain X (i + 1)) :
    singularChainBoundary X i (boundarySucc X i e) = 0 := by
  cases i with
  | zero => rfl
  | succ m => exact singularChainBoundary_singularChainBoundary m e

/-- The boundary commutes with the maps induced by a continuous map. -/
private theorem boundarySucc_singularChainPush (i : ℕ) (f : C(Y, X))
    (e : singularChain Y (i + 1)) :
    boundarySucc X i (singularChainPush (i + 1) f e) =
      singularChainPush i f (boundarySucc Y i e) :=
  singularChainBoundary_singularChainPush (i + 1) f e

/-- The boundary of a chain carried by `S` is carried by `S`. -/
private theorem boundarySucc_mem_singularChainsIn {S : Set X} {i : ℕ}
    {e : singularChain X (i + 1)} (he : e ∈ singularChainsIn X S (i + 1)) :
    boundarySucc X i e ∈ singularChainsIn X S i := by
  have h := singularChainBoundary_mem_singularChainsIn (n := i + 1) he
  exact h

/-- The image of a chain is carried by the range of the map. -/
private theorem singularChainPush_mem_range (i : ℕ) (f : C(Y, X)) (c : singularChain Y i) :
    singularChainPush i f c ∈ singularChainsIn X (Set.range f) i :=
  singularChainPush_mem_singularChainsIn_of_forall i f Set.mem_range_self c

omit [TopologicalSpace Y] in
/-- Every chain is carried by the union of the range of `f` and the complement of the image of
a set, since these two sets cover the target. -/
private theorem mem_singularChainsIn_range_union_compl_image (f : Y → X) (K : Set Y) {i : ℕ}
    (c : singularChain X i) : c ∈ singularChainsIn X (Set.range f ∪ (f '' K)ᶜ) i := by
  rw [Set.compl_subset_iff_union.1 (Set.compl_subset_compl.2 (Set.image_subset_range f K))]
  exact (mem_singularChainsIn_iff c).2 fun _ _ _ => Set.mem_univ _

/-- A chain of `Y` whose image is carried by the complement of `f '' K` is carried by the
complement of `K`, for an injective map `f`. -/
private theorem mem_singularChainsIn_compl_of_singularChainPush_mem {f : C(Y, X)}
    (hf : Function.Injective f) {K : Set Y} {i : ℕ} {c : singularChain Y i}
    (hc : singularChainPush i f c ∈ singularChainsIn X (f '' K)ᶜ i) :
    c ∈ singularChainsIn Y Kᶜ i := by
  refine mem_singularChainsIn_of_singularChainPush_mem hf ?_
  rw [← Set.range_sdiff_image hf K, Set.sdiff_eq]
  exact mem_singularChainsIn_inter (singularChainPush_mem_range i f c) hc

/-- The images of chains which are homologous relative to the complement of `K` are homologous
relative to the complement of the image of `K`, for an injective map. -/
theorem HomologousRel.singularChainPush_compl {f : C(Y, X)} (hf : Function.Injective f)
    {K : Set Y} {i : ℕ} {c c' : singularChain Y i} (h : HomologousRel Kᶜ c c') :
    HomologousRel (f '' K)ᶜ (singularChainPush i f c) (singularChainPush i f c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  replace hw : boundarySucc Y i w = c' - c - u := hw
  refine ⟨singularChainPush (i + 1) f w, singularChainPush i f u,
    singularChainPush_mem_singularChainsIn i f ?_ hu, ?_⟩
  · rintro y hy ⟨y', hy', h⟩
    exact hy (hf h ▸ hy')
  · change boundarySucc X i (singularChainPush (i + 1) f w) = _
    rw [boundarySucc_singularChainPush, hw, map_sub, map_sub]

/-- **Excision, surjectivity.**  Every chain of `X` whose boundary misses `f '' K` is
homologous, relative to the complement of `f '' K`, to the image of a chain of `Y` whose
boundary misses `K`. -/
theorem exists_homologousRel_singularChainPush {f : C(Y, X)} (hf : Topology.IsOpenEmbedding f)
    {K : Set Y} (hK : IsClosed (f '' K)) {i : ℕ} (z : singularChain X i)
    (hz : singularChainBoundary X i z ∈ singularChainsIn X (f '' K)ᶜ (i - 1)) :
    ∃ c : singularChain Y i, singularChainBoundary Y i c ∈ singularChainsIn Y Kᶜ (i - 1) ∧
      HomologousRel (f '' K)ᶜ z (singularChainPush i f c) := by
  obtain ⟨e, -, cU, hcU, cV, hcV, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hf.isOpen_range hK.isOpen_compl
      (mem_singularChainsIn_range_union_compl_image f K z) (Submodule.mem_sup_right hz)
  replace he : boundarySucc X i e = z - cU - cV := he
  obtain ⟨c, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hf.isEmbedding hcU
  refine ⟨c, mem_singularChainsIn_compl_of_singularChainPush_mem hf.injective ?_,
    -e, -cV, Submodule.neg_mem _ hcV, ?_⟩
  · have h0 := singularChainBoundary_boundarySucc i e
    rw [he, map_sub, map_sub, sub_sub, sub_eq_zero] at h0
    rw [← singularChainBoundary_singularChainPush, eq_sub_of_add_eq h0.symm]
    exact Submodule.sub_mem _ hz (singularChainBoundary_mem_singularChainsIn hcV)
  · change boundarySucc X i (-e) = _
    rw [map_neg, he]
    abel

/-- **Excision, injectivity.**  A chain of `Y` whose image is homologous to zero relative to
the complement of `f '' K` is homologous to zero relative to the complement of `K`. -/
theorem homologousRel_compl_of_singularChainPush {f : C(Y, X)}
    (hf : Topology.IsOpenEmbedding f) {K : Set Y} (hK : IsClosed (f '' K)) {i : ℕ}
    {c : singularChain Y i} (h : HomologousRel (f '' K)ᶜ (singularChainPush i f c) 0) :
    HomologousRel Kᶜ c 0 := by
  obtain ⟨w, u, hu, hw⟩ := h
  replace hw : boundarySucc X i w = 0 - singularChainPush i f c - u := hw
  have hdw : boundarySucc X i w ∈
      singularChainsIn X (Set.range f) i ⊔ singularChainsIn X (f '' K)ᶜ i := by
    rw [hw, zero_sub, sub_eq_add_neg]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ (singularChainPush_mem_range i f c))
      (Submodule.neg_mem _ hu)
  obtain ⟨g, -, e₁, he₁, e₂, he₂, hg⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hf.isOpen_range hK.isOpen_compl
      (mem_singularChainsIn_range_union_compl_image f K w) hdw
  replace hg : boundarySucc X (i + 1) g = w - e₁ - e₂ := hg
  obtain ⟨e, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hf.isEmbedding he₁
  have h0 := boundarySucc_boundarySucc i g
  rw [hg, map_sub, map_sub, sub_sub, sub_eq_zero, hw, boundarySucc_singularChainPush] at h0
  have hpush : singularChainPush i f (-c - boundarySucc Y i e) = u + boundarySucc X i e₂ := by
    rw [map_sub, map_neg, ← sub_eq_zero, ← sub_eq_zero.2 h0]
    abel
  refine ⟨e, -c - boundarySucc Y i e,
    mem_singularChainsIn_compl_of_singularChainPush_mem hf.injective ?_, ?_⟩
  · rw [hpush]
    exact Submodule.add_mem _ hu (boundarySucc_mem_singularChainsIn he₂)
  · change boundarySucc Y i e = 0 - c - (-c - boundarySucc Y i e)
    abel

/-- **Excision for detection.**  Detection for a compact subset of an open subspace gives
detection for its image in a Hausdorff space. -/
theorem IsLocallyDetected.of_isOpenEmbedding [T2Space X] {f : Y → X}
    (hf : Topology.IsOpenEmbedding f) {n : ℕ} {K : Set Y} (hK : IsCompact K)
    (h : IsLocallyDetected n K) : IsLocallyDetected n (f '' K) := by
  let F : C(Y, X) := ⟨f, hf.continuous⟩
  have hF : Topology.IsOpenEmbedding F := hf
  have hKc : IsClosed (F '' K) := (hK.image hf.continuous).isClosed
  refine ⟨fun i hi z hz => ?_, fun z hz hx => ?_⟩
  · obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hF hKc z hz
    have h1 := HomologousRel.singularChainPush_compl hF.injective (h.1 i hi c hc)
    rw [map_zero] at h1
    exact hzc.trans h1
  · obtain ⟨c, hc, hzc⟩ := exists_homologousRel_singularChainPush hF hKc z hz
    have hy : ∀ y ∈ K, HomologousRel {y}ᶜ c 0 := by
      intro y hy
      have hclosed : IsClosed (F '' {y}) := by
        rw [Set.image_singleton]
        exact isClosed_singleton
      refine homologousRel_compl_of_singularChainPush hF hclosed ?_
      obtain ⟨w, u, hu, hw⟩ := hzc
      have hsub : (F '' K)ᶜ ⊆ (F '' {y})ᶜ :=
        Set.compl_subset_compl.2 (Set.image_mono (Set.singleton_subset_iff.2 hy))
      have h2 : HomologousRel (F '' {y})ᶜ z (singularChainPush n F c) :=
        ⟨w, u, singularChainsIn_mono hsub n hu, hw⟩
      refine h2.symm.trans ?_
      rw [Set.image_singleton]
      exact hx (F y) ⟨y, hy, rfl⟩
    have h1 := HomologousRel.singularChainPush_compl hF.injective (h.2 c hc hy)
    rw [map_zero] at h1
    exact hzc.trans h1

end AlgebraicTopology
