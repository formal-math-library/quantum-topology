/-
Strips between the sides of a child.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps

/-!
# Strips between the sides of a child

The closed region of a vertex is the closure of its lifted piece, and a lifted side of a child
leaves one component in it.  So, read in the regions of the tree of a cut, the condition on strips
says that a lifted cusp component with sides in a region, preserved with the vertex by a nontrivial
element, has exactly two lifted sides there and that the element preserves both.

## Main results

* `Canon.TwoSidedCut.closure_pieceSet`: the closed region is the closure of the piece.
* `Manifold3.Pattern.Cut.strips_region`: the condition on strips in a region.
* `Manifold3.Pattern.Cut.exists_strip`: the two preserved sides.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

namespace Manifold3

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {p : W → X} [T2Space X] [LocallyPathConnectedSpace W]

namespace IsSplitting

variable {q : X' → X} {C : TwoSidedCut X} {A B : Set X'} [T2Space X'] [CompactSpace X']
  [CompactSpace X] (hq : IsSplitting q C.surface A B) (hp : IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X')

omit [T2Space X'] [CompactSpace X] in
include hq hX' in
/-- **The closed region of a vertex is the closure of its piece.** -/
theorem closure_pieceSet (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    closure (hp.pieceSet w₀ v) = C.region hp w₀ v := by
  refine (closure_minimal (fun w hw => Or.inl hw) (C.isClosed_region hp w₀ v)).antisymm
    fun w hw => mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨z, hz, rfl⟩ := (hq.image_vertex_preimage hp w₀ hX' v).ge hw
  have hc : Continuous fun y : LiftedCut q p => y.1.2 := by fun_prop
  obtain ⟨y, hy, hyO, hyv⟩ := hq.exists_off_of_eventually hp hX' (z := z)
    (Filter.Eventually.and (hc.continuousAt.eventually (p := (· ∈ O)) hO)
      (hq.eventually_pieceAt_eq_vertex hp w₀ hX' z))
  exact ⟨y.1.2, hyO, hy, (hyv hy).trans hz⟩

end IsSplitting

namespace Pattern.Cut

variable {m : Marking X} {m' : Marking X'} [CompactSpace X] [T2Space X'] [CompactSpace X']
  (c : Cut m m') (hp : IsUniversalCover p) (w₀ : W)

omit [TopologicalSpace W] [LocallyPathConnectedSpace W] [T2Space X] [CompactSpace X] [T2Space X']
  [CompactSpace X'] in
/-- The sides of the cut space lie over the old and the new sides. -/
theorem preimage_image_sides :
    p ⁻¹' (c.q '' m'.sides) = p ⁻¹' (m.sides ∪ c.newSides) := by
  ext w
  refine ⟨fun ⟨x, hx, hxw⟩ => ?_, fun hw => ?_⟩
  · rw [c.sides_eq] at hx
    show p w ∈ m.sides ∪ c.newSides
    rw [← hxw]
    exact hx
  · obtain ⟨z, rfl⟩ := c.splitting.exists_lift (p := p) w
    refine ⟨z.1.1, ?_, z.2⟩
    rw [c.sides_eq, mem_preimage, z.2]
    exact hw

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hX : IsTopologicalManifold 3 X)

omit [T2Space X'] [CompactSpace X] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- A homeomorphism over the base that fixes a vertex preserves its piece, which is a component off
the lifted surface. -/
theorem exists_component_eq_pieceSet (v : Canon.Piece (p w₀) c.C.surfaceᶜ) :
    ∃ v₀, p v₀ ∉ c.C.surface ∧ connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v₀ = hp.pieceSet w₀ v ∧
      ∀ δ : deckTransformations p, hp.deckLoop w₀ δ • v = v →
        δ • hp.pieceSet w₀ v = hp.pieceSet w₀ v := by
  obtain ⟨v₀, hv₀, hv₀v⟩ := hp.exists_pieceAt_eq w₀ v
  have hR : connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v₀ = hp.pieceSet w₀ v := by
    refine Subset.antisymm (fun y hy => ?_) ((hp.isPathConnected_pieceSet w₀ v).isConnected
      |>.isPreconnected.subset_connectedComponentIn ⟨hv₀, hv₀v⟩ fun y hy => hy.1)
    obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
      (disjoint_left.2 fun x hx h => connectedComponentIn_subset (p ⁻¹' c.C.surfaceᶜ) v₀ hx h)
      (mem_connectedComponentIn (F := p ⁻¹' c.C.surfaceᶜ) hv₀)
    obtain ⟨h, h'⟩ := hr (mem_connectedComponentIn (F := p ⁻¹' c.C.surfaceᶜ) hv₀)
    obtain rfl : r = v := h'.symm.trans hv₀v
    exact hr hy
  refine ⟨v₀, hv₀, hR, fun δ hv => ?_⟩
  rw [← hR, deckTransformations.smul_connectedComponentIn (A := c.C.surfaceᶜ) _ hv₀]
  refine (connectedComponentIn_eq ?_).symm
  rw [hR]
  exact ⟨(δ.2 v₀).symm ▸ hv₀, by rw [hp.pieceAt_deck w₀ δ v₀ hv₀, hv₀v, hv]⟩

omit [CompactSpace X] [T2Space X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **The condition on strips in a region**: where a component preserved with a vertex by a
nontrivial homeomorphism has a lifted side of the child, it has two, kept by what preserves both
the piece and the component, and this is a cyclic group. -/
theorem strips_region {δ : deckTransformations p} (hδ : δ ≠ 1)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : hp.deckLoop w₀ δ • v = v) {a : W}
    (ha : a ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v)
    (hP : δ • connectedComponentIn (p ⁻¹' m.cusp) a = connectedComponentIn (p ⁻¹' m.cusp) a) :
    let s := connectedComponentIn (p ⁻¹' m.cusp) a ∩ c.C.region hp w₀ v ∩
      p ⁻¹' (m.sides ∪ c.newSides)
    let H := MulAction.stabilizer (deckTransformations p) (hp.pieceSet w₀ v) ⊓
      MulAction.stabilizer (deckTransformations p) (connectedComponentIn (p ⁻¹' m.cusp) a)
    ∃ a' ∈ s, ∃ b' ∈ s, connectedComponentIn s a' ≠ connectedComponentIn s b' ∧
      s = connectedComponentIn s a' ∪ connectedComponentIn s b' ∧
      H ≤ MulAction.stabilizer (deckTransformations p) (connectedComponentIn s a') ⊓
        MulAction.stabilizer (deckTransformations p) (connectedComponentIn s b') ∧
      IsCyclic ↥H := by
  have hcusp : a ∈ p ⁻¹' m.cusp := ha.1.elim (fun h => c.sides_subset h) fun h => h.1.2
  obtain ⟨v₀, hv₀, hR, hmove⟩ := c.exists_component_eq_pieceSet hp w₀ v
  have hs := c.strips W p hp δ hδ v₀ a hv₀ hcusp
  dsimp only at hs
  rw [hR, c.splitting.closure_pieceSet hp w₀ c.isManifold, c.preimage_image_sides] at hs
  refine (hs ha.2 (hmove δ hv) hP).resolve_left fun h => ?_
  exact (Set.eq_empty_iff_forall_notMem.1 h.1 a) ⟨⟨mem_connectedComponentIn hcusp, ha.2⟩, ha.1⟩

omit [CompactSpace X] [T2Space X'] in
include hX in
/-- **Two preserved sides.**  A lifted cusp component with a lifted side of the child in the
region of a vertex, preserved with the vertex by a nontrivial element, has two lifted sides
there, both preserved, and no third. -/
theorem exists_strip {δ : deckTransformations p} (hδ : δ ≠ 1)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : hp.deckLoop w₀ δ • v = v) {a : W}
    (ha : a ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v)
    (hP : δ • connectedComponentIn (p ⁻¹' m.cusp) a = connectedComponentIn (p ⁻¹' m.cusp) a) :
    ∃ b ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
      b ∈ connectedComponentIn (p ⁻¹' m.cusp) a ∧
      connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b ≠
        connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ∧
      δ • a ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ∧
      δ • b ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b ∧
      ∀ y ∈ connectedComponentIn (p ⁻¹' m.cusp) a ∩ c.C.region hp w₀ v ∩
          p ⁻¹' (m.sides ∪ c.newSides),
        connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y =
            connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ∨
          connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y =
            connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hcusp : a ∈ p ⁻¹' m.cusp := ha.1.elim (fun h => c.sides_subset h) fun h => h.1.2
  set P := connectedComponentIn (p ⁻¹' m.cusp) a
  set S := p ⁻¹' (m.sides ∪ c.newSides)
  have hSc : S ⊆ p ⁻¹' m.cusp := fun y hy => hy.elim (fun h => c.sides_subset h) fun h => h.1.2
  obtain ⟨a', ha', b', hb', hne, hall, hstab, -⟩ := c.strips_region hp w₀ hδ hv ha hP
  obtain ⟨-, -, -, hmove⟩ := c.exists_component_eq_pieceSet hp w₀ v
  -- in the region a lifted side is one component of the sides in the component
  have hcomp : ∀ x ∈ P ∩ c.C.region hp w₀ v ∩ S,
      connectedComponentIn (P ∩ c.C.region hp w₀ v ∩ S) x =
        connectedComponentIn S x ∩ c.C.region hp w₀ v := by
    intro x hx
    refine Subset.antisymm (subset_inter (connectedComponentIn_mono x inter_subset_right)
      ((connectedComponentIn_subset _ _).trans fun z hz => hz.1.2)) ?_
    refine (c.C.isPreconnected_inter_region hp w₀ hloc isPreconnected_connectedComponentIn
      (c.isPreconnected_inter_pieceSet hp w₀ (c.isClosed_newSides hX hp) hx.2) v
        ).subset_connectedComponentIn ⟨mem_connectedComponentIn hx.2, hx.1.2⟩ fun z hz =>
          ⟨⟨?_, hz.2⟩, connectedComponentIn_subset _ _ hz.1⟩
    show z ∈ connectedComponentIn (p ⁻¹' m.cusp) a
    rw [connectedComponentIn_eq hx.1.1]
    exact connectedComponentIn_mono x hSc hz.1
  have hmem : δ ∈ MulAction.stabilizer (deckTransformations p) (hp.pieceSet w₀ v) ⊓
      MulAction.stabilizer (deckTransformations p) P :=
    ⟨MulAction.mem_stabilizer_iff.2 (hmove δ hv), MulAction.mem_stabilizer_iff.2 hP⟩
  have hfix : ∀ x ∈ P ∩ c.C.region hp w₀ v ∩ S,
      δ • connectedComponentIn (P ∩ c.C.region hp w₀ v ∩ S) x =
          connectedComponentIn (P ∩ c.C.region hp w₀ v ∩ S) x →
        δ • x ∈ connectedComponentIn S x := fun x hx h =>
    ((hcomp x hx).le (h.le (smul_mem_smul_set (mem_connectedComponentIn hx)))).1
  obtain ⟨hfa, hfb⟩ := hstab hmem
  have hga := hfix a' ha' (MulAction.mem_stabilizer_iff.1 hfa)
  have hgb := hfix b' hb' (MulAction.mem_stabilizer_iff.1 hfb)
  have hdiff : connectedComponentIn S b' ≠ connectedComponentIn S a' := fun h =>
    hne (by rw [hcomp a' ha', hcomp b' hb', h])
  have hcase : ∀ y ∈ P ∩ c.C.region hp w₀ v ∩ S, connectedComponentIn S y =
      connectedComponentIn S a' ∨ connectedComponentIn S y = connectedComponentIn S b' :=
    fun y hy => (hall.le hy).imp
      (fun h => (connectedComponentIn_eq ((hcomp a' ha').le h).1).symm)
      fun h => (connectedComponentIn_eq ((hcomp b' hb').le h).1).symm
  have hsame : ∀ x x', connectedComponentIn S x = connectedComponentIn S x' → x ∈ S →
      δ • x' ∈ connectedComponentIn S x' → x' ∈ S →
      δ • x ∈ connectedComponentIn S x := fun x x' h hx hgx' hx' => by
    rw [h]
    have hC : δ • connectedComponentIn S x' = connectedComponentIn S x' := by
      rw [deckTransformations.smul_connectedComponentIn (A := m.sides ∪ c.newSides) _ hx']
      exact (connectedComponentIn_eq hgx').symm
    exact hC.le (smul_mem_smul_set (h.le (mem_connectedComponentIn hx)))
  have haS : a ∈ P ∩ c.C.region hp w₀ v ∩ S := ⟨⟨mem_connectedComponentIn hcusp, ha.2⟩, ha.1⟩
  rcases hcase a haS with h | h
  · exact ⟨b', ⟨hb'.2, hb'.1.2⟩, hb'.1.1, h.symm ▸ hdiff, hsame a a' h ha.1 hga ha'.2, hgb,
      fun y hy => h.symm ▸ hcase y hy⟩
  · exact ⟨a', ⟨ha'.2, ha'.1.2⟩, ha'.1.1, h.symm ▸ hdiff.symm, hsame a b' h ha.1 hgb hb'.2, hga,
      fun y hy => h.symm ▸ (hcase y hy).symm⟩

end Pattern.Cut

end Manifold3

end
