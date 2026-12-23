/-
The lifted cusps of a child.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildPlace
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps

/-!
# Cusps of a child

A lifted surface meets a lifted component of the cusp part in a connected set, so such a component
leaves one component in the closed region of each vertex that it meets.  Hence a transformation
that preserves a lifted cusp component of a child preserves that of the parent, and a component
preserved with a vertex by a nontrivial transformation meets the region of the vertex, as there is
no accidental annulus.

## Main results

* `Manifold3.Pattern.Cut.connectedComponentIn_child_cusp`: the lifted cusps of a child.
* `Manifold3.Pattern.Cut.smul_parent_cusp`: what preserves one preserves that of the parent.
* `Manifold3.Pattern.Cut.child_malnormal`: malnormality is inherited.
* `Manifold3.Pattern.Cut.exists_child_cusp_of_fixed`: a preserved cusp is seen in the child.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold MulAction
open scoped Pointwise

namespace Manifold3.Pattern.Cut

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'} [T2Space X] (c : Cut m m') {W : Type} [TopologicalSpace W] {p : W → X}
  (hp : Canon.IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]

variable [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hX : IsTopologicalManifold 3 X) {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)

include hX hπq in
/-- **The lifted cusps of a child** are what those of the parent leave in the region of the
vertex. -/
theorem connectedComponentIn_child_cusp
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})} (hy : p y.1.1.2 ∈ m.cusp) :
    connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
      {u | u.1.1.2 ∈ connectedComponentIn (p ⁻¹' m.cusp) y.1.1.2} := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  rw [c.preimage_restrict_cusp hp w₀ hπq]
  show connectedComponentIn {u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) |
    u.1.1.2 ∈ p ⁻¹' m.cusp} y = _
  rw [c.splitting.connectedComponentIn_vertex_preimage hp w₀ c.isManifold hloc v (p ⁻¹' m.cusp) hy,
    c.connectedComponentIn_cusp_region hp w₀ hloc ⟨hy, c.mem_region hp w₀ hX y⟩]
  ext u
  exact ⟨fun h => h.1, fun h => ⟨h, c.mem_region hp w₀ hX u⟩⟩

include hX hπq in
/-- **What preserves a lifted cusp of a child preserves that of the parent.** -/
theorem smul_parent_cusp (δ : Canon.deckTransformations π) (δ₀ : Canon.deckTransformations p)
    (h : ∀ y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}), (δ • y).1.1.2 = δ₀ • y.1.1.2)
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})} (hy : y ∈ π ⁻¹' (m'.restrict K).cusp)
    (hδ : δ • connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
      connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y) :
    δ₀ • connectedComponentIn (p ⁻¹' m.cusp) y.1.1.2 =
      connectedComponentIn (p ⁻¹' m.cusp) y.1.1.2 := by
  have hyc : p y.1.1.2 ∈ m.cusp := by
    rwa [c.preimage_restrict_cusp hp w₀ hπq] at hy
  have hmem := smul_mem_smul_set (a := δ) (mem_connectedComponentIn hy)
  rw [hδ, c.connectedComponentIn_child_cusp hp w₀ hX hπq hyc, mem_ofPred_eq, h] at hmem
  rw [Canon.deckTransformations.smul_connectedComponentIn δ₀ hyc]
  exact (connectedComponentIn_eq hmem).symm

include hX hπq in
/-- **Malnormality is inherited**: in a child too a nontrivial transformation preserves at most
one lifted cusp component. -/
theorem child_malnormal {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    (st : Stage m p G D) [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)]
    (deck' : stabilizer G v ≃* Canon.deckTransformations π)
    (hdeck : ∀ (g : stabilizer G v) (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})),
      (deck' g • y).1.1.2 = st.deck (g : G) • y.1.1.2)
    {g : stabilizer G v} (hg : g ≠ 1) {y z : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : y ∈ π ⁻¹' (m'.restrict K).cusp) (hz : z ∈ π ⁻¹' (m'.restrict K).cusp)
    (hgy : deck' g • connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
      connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y)
    (hgz : deck' g • connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) z =
      connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) z) :
    connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
      connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) z := by
  have h : ∀ {u}, u ∈ π ⁻¹' (m'.restrict K).cusp → p u.1.1.2 ∈ m.cusp := fun {u} hu => by
    rwa [c.preimage_restrict_cusp hp w₀ hπq] at hu
  rw [c.connectedComponentIn_child_cusp hp w₀ hX hπq (h hy),
    c.connectedComponentIn_child_cusp hp w₀ hX hπq (h hz),
    st.malnormal g (fun e => hg (Subtype.ext e)) _ (h hy) _ (h hz)
      (c.smul_parent_cusp hp w₀ hX hπq _ _ (hdeck g) hy hgy)
      (c.smul_parent_cusp hp w₀ hX hπq _ _ (hdeck g) hz hgz)]

include hX hπq in
/-- **A preserved cusp is seen in the child**: a lifted cusp component preserved by a nontrivial
transformation that keeps the vertex leaves a component in its region, preserved with it. -/
theorem exists_child_cusp_of_fixed (δ₀ : Canon.deckTransformations p) (hne : δ₀ ≠ 1) {w : W}
    (hw : p w ∈ m.cusp) (hv : hp.deckLoop w₀ δ₀ • v = v)
    (hP : δ₀ • connectedComponentIn (p ⁻¹' m.cusp) w = connectedComponentIn (p ⁻¹' m.cusp) w) :
    ∃ y ∈ π ⁻¹' (m'.restrict K).cusp,
      connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
          {u | u.1.1.2 ∈ connectedComponentIn (p ⁻¹' m.cusp) w} ∧
        ∀ δ : Canon.deckTransformations π, (∀ u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}),
            (δ • u).1.1.2 = δ₀ • u.1.1.2) →
          δ • connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y =
            connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨a, haP, hav⟩ := c.inter_region_nonempty hp w₀ hloc hne hw hP hv
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have hy : (e.symm ⟨a, hav⟩).1.1.2 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, hav⟩)
  have hyc : p (e.symm ⟨a, hav⟩).1.1.2 ∈ m.cusp := by
    rw [hy]
    exact connectedComponentIn_subset (p ⁻¹' m.cusp) w haP
  have hcomp := c.connectedComponentIn_child_cusp hp w₀ hX hπq hyc
  rw [hy, ← connectedComponentIn_eq haP] at hcomp
  refine ⟨e.symm ⟨a, hav⟩, ?_, hcomp, fun δ hδ => ?_⟩
  · rw [c.preimage_restrict_cusp hp w₀ hπq]
    exact hyc
  · rw [hcomp, c.smul_child_place hp w₀ δ δ₀ hδ, hP]

end Manifold3.Pattern.Cut

end
