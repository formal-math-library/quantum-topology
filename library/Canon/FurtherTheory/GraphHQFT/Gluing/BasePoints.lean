import Canon.FurtherTheory.GraphHQFT.RibbonGraph

/-!
# The boundary of a glued cobordism

Every component of the boundary of one of two cobordisms that are glued stays on the boundary, with
its base points, or becomes inner.

* `FurtherTheory.GraphHQFT.keepsBoundary_gluing₀`, `FurtherTheory.GraphHQFT.keepsBoundary_gluing₁`
* `FurtherTheory.GraphHQFT.rebase`: a surface with other base points.
-/

open Set HQFT
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {W : HQFT.Cobordism.{0} 2}

/-- The base points of the boundary on the incoming end. -/
theorem incl₀_mem_boundaryPoints_iff {m : W.base₀.M} :
    W.incl₀ m ∈ boundaryPoints W ↔ m ∈ W.base₀.basepoints := by
  refine ⟨?_, fun h => .inl ⟨m, h, rfl⟩⟩
  rintro (⟨p, hp, e⟩ | ⟨p, -, e⟩)
  · exact W.isClosedEmbedding₀.injective e ▸ hp
  · exact (disjoint_left.1 W.disjoint_range ⟨m, rfl⟩ ⟨p, e⟩).elim

/-- The base points of the boundary on the outgoing end. -/
theorem incl₁_mem_boundaryPoints_iff {m : W.base₁.M} :
    W.incl₁ m ∈ boundaryPoints W ↔ m ∈ W.base₁.basepoints := by
  refine ⟨?_, fun h => .inr ⟨m, h, rfl⟩⟩
  rintro (⟨p, -, e⟩ | ⟨p, hp, e⟩)
  · exact (disjoint_left.1 W.disjoint_range ⟨p, e⟩ ⟨m, rfl⟩).elim
  · exact W.isClosedEmbedding₁.injective e ▸ hp

/-- A component of the boundary lies in one of the two ends. -/
theorem connectedComponentIn_boundary_subset (w : W.W) :
    connectedComponentIn ((𝓡∂ (2 + 1)).boundary W.W) w ⊆ range W.incl₀ ∨
      connectedComponentIn ((𝓡∂ (2 + 1)).boundary W.W) w ⊆ range W.incl₁ :=
  isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    W.isClosedEmbedding₀.isClosed_range W.isClosedEmbedding₁.isClosed_range
    ((connectedComponentIn_subset _ _).trans W.range_union.ge)
    (by rw [W.disjoint_range.inter_eq, inter_empty])

end

variable {X : Type*} [TopologicalSpace X] {x : X} {V V' W : XCobordism.{0} X x 2}
  {f : V.xBase₁.XHomeomorph V'.xBase₀}

/-- The surface `M` with other base points. -/
def rebase (M : XManifold.{0} X x 2) (B : Set M.M)
    (hB : ∀ m, ∃! p, p ∈ B ∧ p ∈ connectedComponent m) (hx : ∀ p ∈ B, M.charMap p = x) :
    XManifold.{0} X x 2 :=
  { M with basepoints := B, existsUnique_basepoint := hB, charMap_basepoint := hx }

/-- A diffeomorphism of X-manifolds keeps the base points. -/
theorem apply_mem_basepoints_iff {M N : XManifold.{0} X x 2} (e : M.XHomeomorph N) {m : M.M} :
    e.toDiffeomorph m ∈ N.basepoints ↔ m ∈ M.basepoints := by
  rw [← e.image_basepoints]
  exact e.toDiffeomorph.injective.mem_set_image

/-- A point of the first part of a glued cobordism is on the boundary if and only if it lies on the
incoming end. -/
theorem mem_boundary_gluing₀_iff (g : XCobordism.Gluing V V' W f) {w : V.W} :
    g.j₀ w ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ w ∈ range V.incl₀ := by
  rw [← W.range_union]
  constructor
  · rintro (⟨m, h⟩ | ⟨m, h⟩)
    · obtain ⟨m, rfl⟩ := g.base₀.toDiffeomorph.surjective m
      exact ⟨m, g.isClosedEmbedding₀.injective ((g.incl₀_comp m).trans h)⟩
    · obtain ⟨m, rfl⟩ := g.base₁.toDiffeomorph.surjective m
      have h' := (g.incl₁_comp m).trans h
      obtain ⟨n, hn⟩ := g.range_inter.le ⟨⟨w, h'.symm⟩, ⟨_, rfl⟩⟩
      exact (disjoint_left.1 V'.disjoint_range ⟨f.toDiffeomorph n, rfl⟩
        ⟨m, g.isClosedEmbedding₁.injective (hn.symm.trans (g.glue n))⟩).elim
  · rintro ⟨m, rfl⟩
    exact .inl ⟨_, (g.incl₀_comp m).symm⟩

/-- A point of the second part of a glued cobordism is on the boundary if and only if it lies on the
outgoing end. -/
theorem mem_boundary_gluing₁_iff (g : XCobordism.Gluing V V' W f) {w : V'.W} :
    g.j₁ w ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ w ∈ range V'.incl₁ := by
  rw [← W.range_union]
  constructor
  · rintro (⟨m, h⟩ | ⟨m, h⟩)
    · obtain ⟨m, rfl⟩ := g.base₀.toDiffeomorph.surjective m
      have h' := (g.incl₀_comp m).trans h
      obtain ⟨n, hn⟩ := g.range_inter.le ⟨⟨_, rfl⟩, ⟨w, h'.symm⟩⟩
      exact (disjoint_left.1 V.disjoint_range ⟨m, rfl⟩
        ⟨n, g.isClosedEmbedding₀.injective hn⟩).elim
    · obtain ⟨m, rfl⟩ := g.base₁.toDiffeomorph.surjective m
      exact ⟨m, g.isClosedEmbedding₁.injective ((g.incl₁_comp m).trans h)⟩
  · rintro ⟨m, rfl⟩
    exact .inr ⟨_, (g.incl₁_comp m).symm⟩

/-- Every component of the boundary of the first part of a glued cobordism stays on the boundary,
with its base points, or becomes inner. -/
theorem keepsBoundary_gluing₀ (g : XCobordism.Gluing V V' W f) (w : V.W)
    (hw : g.j₀ w ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    MapsTo g.j₀ (connectedComponentIn ((𝓡∂ (2 + 1)).boundary V.W) w)
      ((𝓡∂ (2 + 1)).boundary W.W) ∧
        (g.j₀ w ∈ boundaryPoints W.toCobordism ↔ w ∈ boundaryPoints V.toCobordism) := by
  obtain ⟨m, rfl⟩ := (mem_boundary_gluing₀_iff g).1 hw
  refine ⟨fun v hv => (mem_boundary_gluing₀_iff g).2 ?_, ?_⟩
  · refine (connectedComponentIn_boundary_subset _).elim (fun h => h hv) fun h => ?_
    exact (disjoint_left.1 V.disjoint_range ⟨m, rfl⟩
      (h (mem_connectedComponentIn (V.range_union.le (.inl ⟨m, rfl⟩))))).elim
  · rw [g.incl₀_comp]
    exact incl₀_mem_boundaryPoints_iff.trans
      ((apply_mem_basepoints_iff g.base₀).trans incl₀_mem_boundaryPoints_iff.symm)

/-- Every component of the boundary of the second part of a glued cobordism stays on the boundary,
with its base points, or becomes inner. -/
theorem keepsBoundary_gluing₁ (g : XCobordism.Gluing V V' W f) (w : V'.W)
    (hw : g.j₁ w ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    MapsTo g.j₁ (connectedComponentIn ((𝓡∂ (2 + 1)).boundary V'.W) w)
      ((𝓡∂ (2 + 1)).boundary W.W) ∧
        (g.j₁ w ∈ boundaryPoints W.toCobordism ↔ w ∈ boundaryPoints V'.toCobordism) := by
  obtain ⟨m, rfl⟩ := (mem_boundary_gluing₁_iff g).1 hw
  refine ⟨fun v hv => (mem_boundary_gluing₁_iff g).2 ?_, ?_⟩
  · refine (connectedComponentIn_boundary_subset _).elim (fun h => ?_) fun h => h hv
    exact (disjoint_left.1 V'.disjoint_range
      (h (mem_connectedComponentIn (V'.range_union.le (.inr ⟨m, rfl⟩)))) ⟨m, rfl⟩).elim
  · rw [g.incl₁_comp]
    exact incl₁_mem_boundaryPoints_iff.trans
      ((apply_mem_basepoints_iff g.base₁).trans incl₁_mem_boundaryPoints_iff.symm)

end FurtherTheory.GraphHQFT

end
