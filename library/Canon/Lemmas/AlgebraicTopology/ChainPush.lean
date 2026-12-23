/-
Push-forwards of singular chains along injective maps and embeddings; connected components.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Push-forwards of singular chains along embeddings

The push-forward of singular chains along an injective continuous map is injective, and it
reflects the subsets which carry a chain.  A chain carried by the range of an embedding is the
push-forward of a chain.  Every chain splits along the connected components of the space.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The push-forward of chains along an injective map is injective. -/
theorem singularChainPush_injective (n : ℕ) {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (singularChainPush n f) :=
  Finsupp.mapDomain_injective (singularSimplexMap_injective n hf)

/-- The chains carried by a subset are the push-forwards of the chains of the subspace. -/
theorem singularChainsIn_eq_range_singularChainPush (S : Set X) (n : ℕ) :
    singularChainsIn X S n =
      LinearMap.range (singularChainPush n ((ContinuousMap.id X).restrict S)) :=
  rfl

/-- A chain carried by the range of an embedding is the push-forward of a chain. -/
theorem exists_singularChainPush_eq_of_isEmbedding {f : C(X, Y)} (hf : Topology.IsEmbedding f)
    {n : ℕ} {c : singularChain Y n} (hc : c ∈ singularChainsIn Y (Set.range f) n) :
    ∃ c' : singularChain X n, singularChainPush n f c' = c := by
  rw [singularChainsIn_eq_range_singularChainPush] at hc
  obtain ⟨d, rfl⟩ := hc
  let e : X ≃ₜ Set.range f := hf.toHomeomorph
  let g : C(Set.range f, X) := ⟨e.symm, e.symm.continuous⟩
  have hfg : f.comp g = (ContinuousMap.id Y).restrict (Set.range f) := by
    ext y
    change f (e.symm y) = (y : Y)
    exact congrArg Subtype.val (e.apply_symm_apply y)
  exact ⟨singularChainPush n g d, by rw [← singularChainPush_comp, hfg]⟩

/-- If the push-forward of a chain along an injective map is carried by the image of a set, the
chain is carried by the set. -/
theorem mem_singularChainsIn_of_singularChainPush_mem {f : C(X, Y)} (hf : Function.Injective f)
    {S : Set X} {n : ℕ} {c : singularChain X n}
    (hc : singularChainPush n f c ∈ singularChainsIn Y (f '' S) n) :
    c ∈ singularChainsIn X S n := by
  classical
  rw [mem_singularChainsIn_iff] at hc ⊢
  intro σ hσ t
  have hmem : singularSimplexMap n f σ ∈ (singularChainPush n f c).support := by
    rw [singularChainPush, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective n hf)]
    exact Finset.mem_image_of_mem _ hσ
  obtain ⟨s, hs, hst⟩ := hc _ hmem t
  rw [toMap_singularSimplexMap] at hst
  exact hf hst ▸ hs

/-- The images of two points of the standard simplex under a singular simplex lie in the same
connected component. -/
theorem connectedComponentsMk_toMap_eq {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (s t : stdSimplex ℝ (Fin (n + 1))) :
    ConnectedComponents.mk (SingularSimplex.toMap σ s) =
      ConnectedComponents.mk (SingularSimplex.toMap σ t) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  rw [ConnectedComponents.coe_eq_coe']
  refine (SingularSimplex.toMap σ).continuous.mapsTo_connectedComponent t ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ s

/-- A finite sum of chains, the one of index `b` carried by `S b`, is carried by every set which
contains the sets `S b` of the sum. -/
theorem sum_mem_singularChainsIn {ι : Type*} {S : ι → Set X} {T : Set X} {n : ℕ}
    {w : ι → singularChain X n} (s : Finset ι)
    (hw : ∀ b ∈ s, w b ∈ singularChainsIn X (S b) n) (hT : ∀ b ∈ s, S b ⊆ T) :
    ∑ b ∈ s, w b ∈ singularChainsIn X T n :=
  Submodule.sum_mem _ fun b hb => singularChainsIn_mono (hT b hb) n (hw b hb)

/-- **A chain splits along the connected components**: it is a finite sum of chains, one
carried by each connected component, and the pieces of a cycle are cycles. -/
theorem exists_connectedComponents_decomposition {n : ℕ} (c : singularChain X n) :
    ∃ w : ConnectedComponents X → singularChain X n,
      (∀ a, w a ∈ singularChainsIn X (ConnectedComponents.mk ⁻¹' {a}) n) ∧
      (Function.support w).Finite ∧ ∑ᶠ a, w a = c ∧
      (singularChainBoundary X n c = 0 → ∀ a, singularChainBoundary X n (w a) = 0) := by
  classical
  let comp : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → ConnectedComponents X := fun σ =>
    ConnectedComponents.mk (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  let w : ConnectedComponents X → singularChain X n := fun a => c.filter fun σ => comp σ = a
  let s : Finset (ConnectedComponents X) := c.support.image comp
  have hcarried : ∀ a, w a ∈ singularChainsIn X (ConnectedComponents.mk ⁻¹' {a}) n := by
    intro a
    rw [mem_singularChainsIn_iff]
    intro σ hσ t
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← hσ.2]
    exact connectedComponentsMk_toMap_eq σ t _
  have hsupp : Function.support w ⊆ s := by
    intro a ha
    rw [Function.mem_support, Ne, ← Finsupp.support_eq_empty, ← Ne,
      ← Finset.nonempty_iff_ne_empty] at ha
    obtain ⟨σ, hσ⟩ := ha
    rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨σ, hσ.1, hσ.2⟩)
  have hsum : ∑ a ∈ s, w a = c := by
    ext σ
    rw [Finsupp.finsetSum_apply]
    simp only [w, Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem comp (Finsupp.mem_support_iff.2 (Ne.symm hne)))
  have hfin : ∑ᶠ a, w a = c := by
    rw [finsum_eq_sum_of_support_subset w hsupp, hsum]
  refine ⟨w, hcarried, s.finite_toSet.subset hsupp, hfin, fun hc a => ?_⟩
  have hbd : ∀ b, singularChainBoundary X n (w b) ∈
      singularChainsIn X (ConnectedComponents.mk ⁻¹' {b}) (n - 1) := fun b =>
    singularChainBoundary_mem_singularChainsIn (hcarried b)
  have hzero : ∑ b ∈ s, singularChainBoundary X n (w b) = 0 := by
    rw [← map_sum, hsum, hc]
  have hrest : singularChainBoundary X n (w a) ∈
      singularChainsIn X (ConnectedComponents.mk ⁻¹' {a}ᶜ) (n - 1) := by
    by_cases ha : a ∈ s
    · rw [← Finset.add_sum_erase s _ ha] at hzero
      rw [eq_neg_of_add_eq_zero_left hzero]
      refine Submodule.neg_mem _ (sum_mem_singularChainsIn (S := fun b =>
        ConnectedComponents.mk ⁻¹' {b}) _ (fun b _ => hbd b) fun b hb => ?_)
      exact Set.preimage_mono (Set.singleton_subset_iff.2 (Finset.ne_of_mem_erase hb))
    · have hwa : w a = 0 := by
        by_contra hne
        exact ha (hsupp hne)
      rw [hwa, map_zero]
      exact Submodule.zero_mem _
  refine eq_zero_of_mem_singularChainsIn_of_disjoint ?_ (hbd a) hrest
  exact Disjoint.preimage _ disjoint_compl_right

end AlgebraicTopology
