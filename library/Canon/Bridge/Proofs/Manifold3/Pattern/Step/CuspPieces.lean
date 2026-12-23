/-
Pieces of lifted cusp components beside a cut surface.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspRim
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOldRegions
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Strips

/-!
# Pieces of lifted cusps

A point of the lifted boundary off the patterned part is surrounded by one lifted cusp component.
So the part that such a component has in a lifted piece, off the patterned part, reaches each of
its points on the rim of the piece, and being connected it lies in one component of the lifted
boundary off web and surface.  An arc in which the rim crosses a region through the cusps to the
sides runs there between the places of two faces that are not adjacent, as both ends are vertices.

## Main results

* `Manifold3.Pattern.Marking.eventually_mem_cusp`: beside a point off the patterned part.
* `Manifold3.Pattern.Cut.mem_closure_cuspPiece`: the rim is reached from both sides.
* `Manifold3.Pattern.Cut.cuspPiece_subset`: a piece is in one component off web and surface.
* `Manifold3.Pattern.Cut.exists_crossing_ends`: the two ends of a crossing arc.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {m : Marking X}

/-- Off the patterned part the boundary is in the cusps. -/
theorem Marking.mem_cusp_of_notMem_patterned {x : X} (hx : x ∈ boundary 3 X)
    (hn : x ∉ m.patterned) : x ∈ m.cusp :=
  by_contra fun h => hn (subset_closure ⟨hx, h⟩)

/-- **Beside a point off the patterned part** the lifted boundary is one lifted cusp component. -/
theorem Marking.eventually_mem_cusp (hp : Canon.IsUniversalCover p)
    (hX : IsTopologicalManifold 3 X) {z : W} (hz : p z ∈ boundary 3 X) (hn : p z ∉ m.patterned) :
    ∀ᶠ y in 𝓝 z, p y ∈ boundary 3 X →
      y ∈ connectedComponentIn (p ⁻¹' m.cusp) z ∧ p y ∉ m.patterned := by
  have := hX.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph.locallyConnectedSpace
  have hcl : IsClosed (p ⁻¹' m.patterned) := isClosed_closure.preimage hp.isCoveringMap.continuous
  obtain ⟨N, hN, hsub⟩ := exists_nhds_inter_subset_connectedComponentIn_diff hcl
    (mem_connectedComponentIn (F := p ⁻¹' boundary 3 X \ p ⁻¹' m.patterned) ⟨hz, hn⟩)
  filter_upwards [hN] with y hy hyb
  have hy' := hsub ⟨hy, hyb⟩
  exact ⟨connectedComponentIn_mono z (fun w hw => m.mem_cusp_of_notMem_patterned (x := p w) hw.1 hw.2) hy',
    (connectedComponentIn_subset _ _ hy').2⟩

variable {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}

/-- The traces in the patterned part are in the web. -/
theorem Stage.mem_web_of_traces (st : Stage m p G D) {z : W}
    (hz : z ∈ p ⁻¹' (m.traces ∩ m.patterned)) : z ∈ web D st.place st.link univ := by
  rcases st.trace_cover z hz with ⟨u, hu⟩ | ⟨u, v, h, -, hl⟩
  · exact .inl (mem_biUnion (mem_univ u) hu)
  · exact .inr (mem_iUnion₂.2 ⟨u, mem_univ u, mem_iUnion₂.2 ⟨v, mem_univ v,
      mem_iUnion.2 ⟨h, hl⟩⟩⟩)

namespace Cut

variable {X' : Type} [TopologicalSpace X'] {m' : Marking X'} (c : Cut m m') (st : Stage m p G D)

/-- A point of the rim off the web is off the patterned part, in the cusps. -/
theorem notMem_patterned_of_rim {z : W} (hz : p z ∈ c.C.surface ∩ boundary 3 X)
    (hw : z ∉ web D st.place st.link univ) : p z ∉ m.patterned ∧ p z ∈ m.cusp :=
  ⟨fun h => hw (st.mem_web_of_traces ⟨c.rim_subset hz, h⟩),
    Marking.mem_cusp_of_notMem_patterned hz.2 fun h => hw (st.mem_web_of_traces ⟨c.rim_subset hz, h⟩)⟩

variable (hp : Canon.IsUniversalCover p) (w₀ : W) [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] (hX : IsTopologicalManifold 3 X)

include hX in
omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **The rim is reached from both sides**: a boundary point of the region of a vertex off the
patterned part is in the closure of the piece of its cusp component there. -/
theorem mem_closure_cuspPiece {z : W} (hz : p z ∈ boundary 3 X) (hn : p z ∉ m.patterned)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : z ∈ c.C.region hp w₀ v) :
    z ∈ closure ((connectedComponentIn (p ⁻¹' m.cusp) z ∩ hp.pieceSet w₀ v) \
      p ⁻¹' m.patterned) := by
  have hzb : z ∈ closure (hp.pieceSet w₀ v ∩ p ⁻¹' boundary 3 X) := by
    rcases (c.C.mem_region_iff hp w₀).1 hv with ⟨h, hz'⟩ | ⟨e, he, hev⟩
    · exact subset_closure ⟨⟨h, hz'⟩, hz⟩
    · exact Canon.TwoSidedCut.mem_closure_boundary_side (c.witness.1.isTopologicalManifold hX) hz
        he hev
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨y, ⟨hyO, hy⟩, hyv, hyb⟩ := mem_closure_iff_nhds.1 hzb _
    (inter_mem hO (m.eventually_mem_cusp hp hX hz hn))
  exact ⟨y, hyO, ⟨(hy hyb).1, hyv⟩, (hy hyb).2⟩

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] in
/-- A connected piece of a cusp component off the patterned part is in one component of the lifted
boundary off web and surface. -/
theorem cuspPiece_subset {w : W} {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hQ : IsPreconnected ((connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ v) \
      p ⁻¹' m.patterned))
    {y : W} (hy : y ∈ (connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ v) \
      p ⁻¹' m.patterned) :
    (connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned ⊆
      connectedComponentIn (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface))
        y :=
  hQ.subset_connectedComponentIn hy fun _ ⟨⟨hzw, hzv⟩, hzn⟩ =>
    ⟨c.cusp_subset (connectedComponentIn_subset (p ⁻¹' m.cusp) w hzw),
      fun h => h.elim (fun h => hzn (st.web_subset univ h)) hzv.1⟩

variable [T2Space W]

omit [T2Space X] [LocallyPathConnectedSpace W] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
include hp in
/-- **The ends of a crossing arc.**  An arc of the rim in the cusps that crosses a region to the
sides runs in it between the places of two faces that are not adjacent. -/
theorem exists_crossing_ends {r : Set W} (hr : r ∈ regions p D st.place st.link) {z : W}
    (hzr : z ∈ r) (hzS : p z ∈ c.C.surface)
    (harc : IsPreconnected
      (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z \ p ⁻¹' m.sides))
    (hcross : ¬ Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z)
      (p ⁻¹' m.sides)) :
    connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z \ p ⁻¹' m.sides ⊆ r ∧
      ∃ a b : F, ∃ za zb : W, a ≠ b ∧ ¬ D.Adj a b ∧
        connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ p ⁻¹' m.sides = {za, zb} ∧
        za ∈ st.place a ∩ closure r ∧ zb ∈ st.place b ∩ closure r := by
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
  obtain ⟨w, -, rfl⟩ := id hr
  have hzA := connectedComponentIn_subset _ _ hzr
  have hzb : p z ∈ boundary 3 X := hzA.1
  have hzc : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    ⟨hzS, (c.notMem_patterned_of_rim st ⟨hzS, hzb⟩ hzA.2).2⟩
  have hzZ : z ∈ Z := mem_connectedComponentIn hzc
  have hZ : Z ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := connectedComponentIn_subset _ _
  have hzs : p z ∉ m.sides := fun h => by
    obtain ⟨u, hu⟩ := st.exists_side z h
    exact hzA.2 (.inl (mem_biUnion (mem_univ u) (hu ▸ mem_connectedComponentIn h)))
  have hsub : Z \ p ⁻¹' m.sides ⊆ connectedComponentIn
      (p ⁻¹' boundary 3 X \ web D st.place st.link univ) w := by
    rw [connectedComponentIn_eq hzr]
    refine harc.subset_connectedComponentIn ⟨hzZ, hzs⟩ fun y hy => ?_
    exact ⟨c.cusp_subset (hZ hy.1).2,
      fun h => hy.2 (c.rim_frontier ⟨hZ hy.1, st.web_subset univ h⟩)⟩
  obtain ⟨za, zb, hab, hne⟩ := (c.span W p hp z hzc).resolve_left fun h =>
    hcross (h.mono_right (preimage_mono subset_union_left))
  refine ⟨hsub, ?_⟩
  have key : ∀ y ∈ Z ∩ p ⁻¹' m.sides, y ∈ closure (Z \ p ⁻¹' m.sides) := by
    intro y hy
    by_contra hyn
    obtain ⟨U, hU, hyU, hUZ⟩ : ∃ U, IsOpen U ∧ y ∈ U ∧ Disjoint U (Z \ p ⁻¹' m.sides) :=
      ⟨_, isClosed_closure.isOpen_compl, hyn,
        disjoint_left.2 fun t ht ht' => ht (subset_closure ht')⟩
    -- near an isolated end the arc would be disconnected
    have hfin : ((Z ∩ p ⁻¹' m.sides) \ {y}).Finite := by
      rw [hab]; exact (Set.toFinite _).subset sdiff_subset
    obtain ⟨t, htZ, htU, hty⟩ := isPreconnected_connectedComponentIn
      (U \ ((Z ∩ p ⁻¹' m.sides) \ {y})) {y}ᶜ (hU.sdiff hfin.isClosed) isOpen_compl_singleton
      (fun t _ => by
        by_cases ht : t = y
        · exact .inl ⟨ht ▸ hyU, fun h => h.2 ht⟩
        · exact .inr ht)
      ⟨y, hy.1, hyU, fun h => h.2 rfl⟩ ⟨z, hzZ, fun h => hzs ((mem_singleton_iff.1 h) ▸ hy.2)⟩
    exact htU.2 ⟨⟨htZ, by_contra fun h => hUZ.notMem_of_mem_left htU.1 ⟨htZ, h⟩⟩, hty⟩
  obtain ⟨hza, hzas⟩ : za ∈ Z ∩ p ⁻¹' m.sides := hab.symm ▸ mem_insert za {zb}
  obtain ⟨hzb', hzbs⟩ : zb ∈ Z ∩ p ⁻¹' m.sides := hab.symm ▸ mem_insert_of_mem za rfl
  obtain ⟨a, ha⟩ := st.exists_side za hzas
  obtain ⟨b, hb⟩ := st.exists_side zb hzbs
  have haz : za ∈ st.place a := ha ▸ mem_connectedComponentIn hzas
  have hbz : zb ∈ st.place b := hb ▸ mem_connectedComponentIn hzbs
  have hvert : ∀ {y}, y ∈ Z ∩ p ⁻¹' m.sides → y ∈ p ⁻¹' m.vertices := fun hy =>
    st.sides_traces ⟨hy.2, c.rim_subset ⟨(hZ hy.1).1, c.cusp_subset (hZ hy.1).2⟩⟩
  refine ⟨a, b, za, zb, fun h => hne (ha.symm.trans ((congrArg st.place h).trans hb)), fun h => ?_, hab,
    ⟨haz, closure_mono hsub (key za ⟨hza, hzas⟩)⟩, hbz, closure_mono hsub (key zb ⟨hzb', hzbs⟩)⟩
  exact (st.adj_vertices a b h).elim (fun h => h.notMem_of_mem_left haz (hvert ⟨hza, hzas⟩))
    fun h => h.notMem_of_mem_left hbz (hvert ⟨hzb', hzbs⟩)

end Cut

end Manifold3.Pattern

end
