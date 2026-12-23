/-
The surface of a graph clasper has no interior points.
-/
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.SurgeryTube

/-!
# The surface of a clasper has no interior

In a star chart the surface of a graph clasper is the part of height zero, so the points above and
below the surface are not on it.

## Main results

* `Clasper.IsAtlas.apply_notMem_carrier`: the points of a star chart off the plane.
* `Clasper.GraphClasper.dense_compl_carrier`: the complement of the surface is dense.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Every point of the surface of a clasper has height zero in a star chart. -/
theorem IsAtlas.exists_eq_of_mem_carrier {G : GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool} {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes →
      ℝ × ℂ → M} (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) {x : M}
    (hx : x ∈ G.carrier) : ∃ c, ∃ ζ : ℂ, (0, ζ) ∈ chartDomain c ∧ χ c (0, ζ) = x := by
  obtain ⟨-, -, hleaf, hdisk, hnode, hedge, -⟩ := h
  have key : ∀ c, ∀ p ∈ chartDomain c, p.1 = 0 → χ c p = x →
      ∃ c, ∃ ζ : ℂ, (0, ζ) ∈ chartDomain c ∧ χ c (0, ζ) = x := fun c p hp h0 e =>
    ⟨c, p.2, by rwa [← h0], by rwa [← h0]⟩
  rcases hx with ((hx | hx) | hx) | hx <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  · rw [hleaf j] at hj
    obtain ⟨p, hp, e⟩ := hj
    exact key (Sum.inl j) p (stdPiece_subset_chartDomain (Sum.inl j) hp) hp.1.1 e
  · rw [hdisk j] at hj
    obtain ⟨p, hp, e⟩ := hj
    exact key (Sum.inr (Sum.inl j)) p (stdPiece_subset_chartDomain (Sum.inr (Sum.inl j)) hp) hp.1 e
  · rw [hnode j] at hj
    obtain ⟨p, hp, e⟩ := hj
    exact key (Sum.inr (Sum.inr j)) p (stdPiece_subset_chartDomain (Sum.inr (Sum.inr j)) hp) hp.1 e
  · have he := hedge (ends.symm (j, false))
    rw [ends.apply_symm_apply] at he
    rw [he] at hj
    obtain ⟨p, hp, e⟩ := hj
    refine key _ p (slotRot_image_stdBand_subset_chartDomain _ hp) ?_ e
    obtain ⟨q, hq, rfl⟩ := hp
    exact hq.1

/-- **A point of a star chart off the plane of height zero is not on the clasper.** -/
theorem IsAtlas.apply_notMem_carrier {G : GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool} {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes →
      ℝ × ℂ → M} (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) (h0 : p.1 ≠ 0) : χ c p ∉ G.carrier := by
  intro hx
  obtain ⟨c', ζ, hζ, e⟩ := h.exists_eq_of_mem_carrier hx
  rcases (h.2.2.2.2.2.2.1 c' c _ p hζ hp).1 e with ⟨-, rfl⟩ | ⟨x, y, -, -, -, -, q, -, h1, h2⟩
  · exact h0 rfl
  · have hq : q.1 = 0 := (congrArg Prod.fst h1).symm
    refine h0 ((congrArg Prod.fst h2).trans ?_)
    show (stdFlip _ q).1 = 0
    unfold stdFlip
    split <;> simp [hq]

/-- **The complement of the surface of a clasper is dense.** -/
theorem GraphClasper.dense_compl_carrier (G : GraphClasper o γ) : Dense G.carrierᶜ := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨c, ζ, hζ, rfl⟩ := h.exists_eq_of_mem_carrier (interior_subset hx)
  -- move up from the surface
  have hc : Tendsto (fun t : ℝ => χ c (t, ζ)) (𝓝[≠] 0) (𝓝 (χ c (0, ζ))) := by
    refine Tendsto.comp (g := χ c) ((h.1 c).continuousOn.continuousAt
      ((isOpen_chartDomain c).mem_nhds hζ)) ?_
    exact (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.prodMk continuous_const).tendsto 0))
  have hd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t, ζ) : ℝ × ℂ) ∈ chartDomain c :=
    (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.prodMk continuous_const).tendsto 0))
      ((isOpen_chartDomain c).mem_nhds hζ)
  have hi : ∀ᶠ t : ℝ in 𝓝[≠] 0, χ c (t, ζ) ∈ interior G.carrier := hc (isOpen_interior.mem_nhds hx)
  obtain ⟨t, h1, h2, h3⟩ := (hi.and (hd.and self_mem_nhdsWithin)).exists
  exact h.apply_notMem_carrier h2 h3 (interior_subset h1)

end Clasper

end
