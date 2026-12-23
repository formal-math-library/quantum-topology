/-
Parts off the traces in a child.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildPlace
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLink

/-!
# Parts off the traces in a child

The rim of a cut is among the traces, so a part of the lifted patterned boundary off the traces
misses every lifted surface and lifts whole to one piece, where it stays off the traces of the
child.  So an ideal vertex that a part has in the parent serves the part of the child around it.

## Main results

* `Manifold3.Pattern.Cut.mem_traces_iff`: off the surface they are the old ones.
* `Manifold3.Pattern.Cut.connectedComponentIn_subset_region`: a part off the traces is in one
  region.
* `Manifold3.Pattern.Cut.subset_connectedComponentIn_child`: it lifts into one part of the child.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.Pattern.Cut

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'} [T2Space X] [CompactSpace X'] (c : Cut m m')

omit [T2Space X] [CompactSpace X'] in
/-- Off the surface the traces after a cut are the old ones. -/
theorem mem_traces_iff {x : X'} (hx : c.q x ∉ c.C.surface) :
    x ∈ m'.traces ↔ c.q x ∈ m.traces := by
  refine ⟨fun h => (c.traces_subset h).resolve_right hx, fun h => ?_⟩
  exact c.preimage_diff_subset_traces ⟨h, hx⟩

omit [T2Space X] [CompactSpace X'] in
/-- A patterned point off the traces is off the surface. -/
theorem notMem_surface (hb : IsClosed (boundary 3 X)) {x : X}
    (hx : x ∈ m.patterned \ m.traces) : x ∉ c.C.surface := fun hS =>
  hx.2 (c.rim_subset ⟨hS, closure_minimal sdiff_subset hb hx.1⟩)

variable {W : Type} [TopologicalSpace W] {p : W → X} (hp : Canon.IsUniversalCover p) (w₀ : W)
  [LocallyPathConnectedSpace W]

omit [CompactSpace X'] in
/-- **A part off the traces is in the region of one vertex.** -/
theorem connectedComponentIn_subset_region (hb : IsClosed (boundary 3 X)) {w : W}
    (hw : w ∈ p ⁻¹' (m.patterned \ m.traces)) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hv : w ∈ c.C.region hp w₀ v) :
    connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w ⊆ c.C.region hp w₀ v := by
  have hoff : ∀ {z}, z ∈ p ⁻¹' (m.patterned \ m.traces) → p z ∈ c.C.surfaceᶜ :=
    fun hz => c.notMem_surface hb hz
  obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
    (disjoint_left.2 fun z hz => hoff (connectedComponentIn_subset _ _ hz))
    (mem_connectedComponentIn hw)
  rcases hv with hv | ⟨h, -⟩
  · obtain ⟨h₁, hrw⟩ := hr (mem_connectedComponentIn hw)
    obtain ⟨h₂, hvw⟩ := hv
    obtain rfl := hrw.symm.trans hvw
    exact fun z hz => .inl (hr hz)
  · exact absurd h (hoff hw)

variable [CompactSpace X] [T2Space X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)

include hπq in
omit [CompactSpace X] [T2Space X'] in
/-- **A part off the traces lifts into one part of the child off its traces.** -/
theorem subset_connectedComponentIn_child (hX : IsTopologicalManifold 3 X) (hK : IsOpen K)
    (hb : IsClosed (boundary 3 X)) {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : p y.1.1.2 ∈ m.patterned \ m.traces) :
    {u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) |
        u.1.1.2 ∈ connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) y.1.1.2} ⊆
      connectedComponentIn
        (π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) y := by
  set P := connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) y.1.1.2
  have hPv := c.connectedComponentIn_subset_region hp w₀ hb hy (c.mem_region hp w₀ hX y)
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v
  have heq : {u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) | u.1.1.2 ∈ P} =
      e ⁻¹' (Subtype.val ⁻¹' P) := rfl
  refine IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn
    (F := p ⁻¹' (m.patterned \ m.traces)) hy) fun u hu => ?_
  · rw [heq, e.isPreconnected_preimage, ← IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, inter_eq_right.2 hPv]
    exact isPreconnected_connectedComponentIn
  · obtain ⟨hu₁, hu₂⟩ := connectedComponentIn_subset _ _ hu
    rw [preimage_sdiff, c.preimage_restrict_patterned hX hp w₀ hπq hK]
    refine ⟨.inl hu₁, fun h => hu₂ ?_⟩
    have h' : (π u : X') ∈ m'.traces := h
    rw [hπq, c.mem_traces_iff (by rw [u.1.2]; exact c.notMem_surface hb ⟨hu₁, hu₂⟩), u.1.2] at h'
    exact h'

end Manifold3.Pattern.Cut

end
