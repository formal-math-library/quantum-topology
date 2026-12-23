import Canon.Lemmas.Clasper.AtlasSqueeze

/-!
# Graph claspers away from a closed set

Star charts without disk-leaves can be taken away from every closed set that misses the surface, so
a graph clasper in a manifold is one in the complement of the set.

## Main results

* `Clasper.IsAtlas.exists_isAtlas_of_isClosed`: star charts away from a closed set.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Star charts for a set are star charts for the empty set. -/
theorem IsAtlas.empty (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    IsAtlas o ∅ leaf diskLeaf node edge ends twist χ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun _ _ _ => notMem_empty _, fun _ _ _ => notMem_empty _,
    fun _ => ⟨∅, by simp, fun _ _ => by simp⟩⟩

/-- Without disk-leaves there are star charts away from every closed set that misses the surface,
with the same values on the stars. -/
theorem IsAtlas.exists_isAtlas_of_isClosed
    (h : IsAtlas o ∅ leaf diskLeaf node edge ends twist χ) (h0 : nd = 0) (hγ : IsClosed γ)
    (hd : Disjoint ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) γ) :
    ∃ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
      IsAtlas o γ leaf diskLeaf node edge ends twist χ' ∧ ∀ c, EqOn (χ' c) (χ c) (stdStar c) := by
  subst h0
  obtain ⟨χ', h', hsub, he⟩ := h.exists_isAtlas_subset_eqOn hγ.isOpen_compl hd.subset_compl_right
  exact ⟨χ', ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1, h'.2.2.2.2.2.2.1,
    fun l _ hp => (hsub (.inl l) (mem_image_of_mem _ hp)).1,
    fun v _ hp => (hsub (.inr (.inr v)) (mem_image_of_mem _ hp)).1, fun d => d.elim0⟩, he⟩

end Clasper

end
