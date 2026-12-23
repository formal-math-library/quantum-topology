/-
The marking of a child stage seen in the universal cover of the parent.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Deck
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Lemmas.TopManifold.Double

/-!
# Places in a child

A component of a cut manifold has the lifted piece of a vertex as universal cover and the
stabiliser of the vertex as deck group.  There its patterned part is what lies over the patterned
part and the surface, and a lifted side is what a lifted side or a lifted new side of the parent
leaves in the closed region of the vertex.  So a set of the universal cover of the parent that is
a point or such a side pulls back to a place of the child.

## Main definitions

* `Manifold3.Pattern.Cut.newSides`: the pieces of the rim in the cusps that miss the sides.

## Main results

* `Manifold3.Pattern.Cut.exists_childCover`: the cover of a component and its deck group.
* `Manifold3.Pattern.Cut.patterned_eq`: the patterned part after a cut.
* `Manifold3.Pattern.Cut.isClosed_newSides`: the new sides are closed.
* `Manifold3.Pattern.Cut.connectedComponentIn_sides`: an old lifted side is no part of a new one.
* `Manifold3.Pattern.Cut.connectedComponentIn_child_sides`: the lifted sides of a child.
* `Manifold3.Pattern.Cut.child_place_cases`, `Manifold3.Pattern.Cut.child_exists_side`: places.
-/

noncomputable section

open Set Topology Filter TopManifold MulAction
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'}

/-- The patterned part of a marking of an open set. -/
theorem Marking.patterned_restrict (m : Marking X) {U : Set X} (hU : IsOpen U) :
    (m.restrict U).patterned = Subtype.val ⁻¹' m.patterned := by
  show closure (boundary 3 U \ Subtype.val ⁻¹' m.cusp) = _
  rw [boundary_subtype_of_isOpen hU, ← preimage_sdiff]
  exact (hU.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage
    continuous_subtype_val _).symm

/-- A component of a union of two disjoint closed sets is a component of one of them. -/
theorem connectedComponentIn_union_of_disjoint {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (h : Disjoint A B) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (.inl hx)) ?_) (connectedComponentIn_mono x subset_union_left)
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    A B hA hB ?_ ?_).resolve_right ?_)
  · exact connectedComponentIn_subset _ _
  · rw [h.inter_eq, inter_empty]
  · exact fun hAB => h.notMem_of_mem_left hx (hAB (mem_connectedComponentIn (.inl hx)))

namespace Cut

variable [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] (c : Cut m m')
  (hX : IsTopologicalManifold 3 X)

omit [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] in
/-- Each component of the surface has boundary of its own. -/
theorem exists_mem_boundary_component (s : c.C.surface) :
    (connectedComponent s ∩ boundary 2 c.C.surface).Nonempty := by
  obtain ⟨y, hy, hyb⟩ := c.meets_boundary s s.2
  rw [connectedComponentIn_eq_image s.2] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, ht, (c.witness.1.mem_boundary_subtype_iff t).2 hyb⟩

include hX

omit [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] in
/-- The interior of the surface is dense in it. -/
theorem surface_subset_closure : c.C.surface ⊆ closure (c.C.surface \ boundary 3 X) :=
  fun x hx => by
    have hS := c.witness.1.isTopologicalManifold hX
    have hd : (⟨x, hx⟩ : c.C.surface) ∈ closure (boundary 2 c.C.surface)ᶜ :=
      TopManifold.dense_compl_boundary_of_forall_exists_chart (fun y => hS.exists_halfSpace_chart y) _
    refine closure_mono ?_ (mem_closure_image continuous_subtype_val.continuousAt hd)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t.2, fun hb => ht ((c.witness.1.mem_boundary_subtype_iff t).2 hb)⟩

omit [CompactSpace X] [T2Space X'] in
/-- **The patterned part after a cut** is what lies over the patterned part and the surface. -/
theorem patterned_eq : m'.patterned = c.q ⁻¹' (m.patterned ∪ c.C.surface) := by
  show closure (boundary 3 X' \ m'.cusp) = _
  rw [c.cusp_eq]
  exact c.splitting.closure_boundary_diff_preimage c.C.isCompact.isClosed c.cusp_subset
    (c.surface_subset_closure hX)

omit hX

variable {W : Type} [TopologicalSpace W] {p : W → X} (hp : Canon.IsUniversalCover p) (w₀ : W)
  [LocallyPathConnectedSpace W] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

include hX in
omit [CompactSpace X] [T2Space X'] in
/-- **The cover of a component.**  The lifted piece of a vertex covers its component universally,
and the stabiliser of the vertex is its deck group and moves it as the parent's deck group
does. -/
theorem exists_childCover {G : Type} [Group G] [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)]
    (deck : G ≃* Canon.deckTransformations p)
    (hsmul : ∀ g (v : Canon.Piece (p w₀) c.C.surfaceᶜ), g • v = hp.deckLoop w₀ (deck g) • v)
    (z : LiftedCut c.q p) :
    ∃ (π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹'
          {c.splitting.vertex hp w₀ c.isManifold z}) → ↥(connectedComponent z.1.1))
      (deck' : stabilizer G (c.splitting.vertex hp w₀ c.isManifold z) ≃*
        Canon.deckTransformations π),
      Canon.IsUniversalCover π ∧ (∀ y, (π y : X') = y.1.1.1) ∧
        ∀ (g : stabilizer G (c.splitting.vertex hp w₀ c.isManifold z))
          (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹'
            {c.splitting.vertex hp w₀ c.isManifold z})),
          (deck' g • y).1.1.2 = deck (g : G) • y.1.1.2 := by
  have hS := c.witness.1.isTopologicalManifold hX
  obtain ⟨π, hπ, hπq⟩ := c.splitting.isUniversalCover_vertex_preimage hp w₀ c.isManifold hX hS
    c.exists_mem_boundary_component c.injective z
  obtain ⟨f, hf⟩ := c.splitting.exists_mulEquiv_deck hp w₀ c.isManifold z hπ hπq
  let Φ := deck.trans (TorusTheorem.deckLoopEquiv hp w₀)
  have hΦ : ∀ g, g ∈ stabilizer G (c.splitting.vertex hp w₀ c.isManifold z) ↔
      Φ g ∈ stabilizer (FundamentalGroup X (p w₀)) (c.splitting.vertex hp w₀ c.isManifold z) :=
    fun g => by
      rw [mem_stabilizer_iff, mem_stabilizer_iff, hsmul]
      show _ ↔ TorusTheorem.deckLoopEquiv hp w₀ (deck g) • _ = _
      rw [TorusTheorem.deckLoopEquiv_apply]
  let e : stabilizer G (c.splitting.vertex hp w₀ c.isManifold z) ≃*
      stabilizer (FundamentalGroup X (p w₀)) (c.splitting.vertex hp w₀ c.isManifold z) :=
    { toFun := fun g => ⟨Φ g, (hΦ g).1 g.2⟩
      invFun := fun g => ⟨Φ.symm g, (hΦ _).2 (by rw [Φ.apply_symm_apply]; exact g.2)⟩
      left_inv := fun g => Subtype.ext (Φ.symm_apply_apply _)
      right_inv := fun g => Subtype.ext (Φ.apply_symm_apply _)
      map_mul' := fun g h => Subtype.ext (map_mul Φ _ _) }
  refine ⟨π, e.trans f, hπ, hπq, fun g y => ?_⟩
  rw [show (e.trans f g • y).1.1.2 =
    (TorusTheorem.deckLoopEquiv hp w₀).symm (e g).1 • y.1.1.2 from (hf (e g) y).2]
  exact congrArg (· • y.1.1.2) ((TorusTheorem.deckLoopEquiv hp w₀).symm_apply_apply (deck g))

variable {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)

omit [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- Places move with the group. -/
theorem smul_child_place (δ : Canon.deckTransformations π) (δ₀ : Canon.deckTransformations p)
    (h : ∀ y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}), (δ • y).1.1.2 = δ₀ • y.1.1.2) (P : Set W) :
    δ • {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) | y.1.1.2 ∈ P} =
      {y | y.1.1.2 ∈ δ₀ • P} := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem]
  have e : δ₀⁻¹ • y.1.1.2 = (δ⁻¹ • y).1.1.2 := by
    rw [inv_smul_eq_iff, ← h, smul_inv_smul]
  rw [e]

include hπq hX in
omit [CompactSpace X] [T2Space X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The patterned part of a component, from the parent's cover. -/
theorem preimage_restrict_patterned (hK : IsOpen K) :
    π ⁻¹' (m'.restrict K).patterned = {y | p y.1.1.2 ∈ m.patterned ∪ c.C.surface} := by
  ext y
  rw [mem_preimage, m'.patterned_restrict hK, mem_preimage, hπq, c.patterned_eq hX,
    mem_preimage, y.1.2]
  rfl

include hπq in
omit [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- The cusp part of a component, from the parent's cover. -/
theorem preimage_restrict_cusp :
    π ⁻¹' (m'.restrict K).cusp = {y | p y.1.1.2 ∈ m.cusp} := by
  ext y
  show ((π y : X') ∈ m'.cusp) ↔ _
  rw [hπq, c.cusp_eq, mem_preimage, y.1.2]
  rfl

/-- The curves that become new sides. -/
def newSides (c : Cut m m') : Set X :=
  {x ∈ c.C.surface ∩ m.cusp | Disjoint (connectedComponentIn (c.C.surface ∩ m.cusp) x) m.sides}

include hπq in
omit [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- The sides of a component, from the parent's cover. -/
theorem preimage_restrict_sides :
    π ⁻¹' (m'.restrict K).sides = {y | p y.1.1.2 ∈ m.sides ∪ c.newSides} := by
  ext y
  show ((π y : X') ∈ m'.sides) ↔ _
  rw [hπq, c.sides_eq, mem_preimage, y.1.2]
  rfl

include hX hp in
omit [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] in
/-- **The new sides are closed.**  A piece of the rim in the cusps that misses the sides misses
the patterned part, so it is a whole component of the rim, and the rim has finitely many. -/
theorem isClosed_newSides : IsClosed c.newSides := by
  set R := c.C.surface ∩ boundary 3 X
  set K := c.C.surface ∩ m.cusp
  have hS := c.witness.1.isTopologicalManifold hX
  have himg : Subtype.val '' boundary 2 c.C.surface = R := by
    ext x
    exact ⟨fun ⟨t, ht, htx⟩ => htx ▸ ⟨t.2, (c.witness.1.mem_boundary_subtype_iff t).1 ht⟩,
      fun hx => ⟨⟨x, hx.1⟩, (c.witness.1.mem_boundary_subtype_iff ⟨x, hx.1⟩).2 hx.2, rfl⟩⟩
  have := hS.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have : LocallyConnectedSpace R :=
    ((IsEmbedding.subtypeVal.homeomorphImage (boundary 2 c.C.surface)).trans
      (Homeomorph.setCongr himg)).symm.isOpenEmbedding.locallyConnectedSpace
  have hKR : K ⊆ R := inter_subset_inter_right _ c.cusp_subset
  have hK : IsClosed K := c.C.isCompact.isClosed.inter c.isClosed_cusp
  have hR : IsClosed R := by
    exact c.C.isCompact.isClosed.inter
      (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x)
  have hmiss : ∀ y ∈ c.newSides, ∀ z ∈ connectedComponentIn K y, z ∉ m.patterned := by
    intro y hy z hz hzP
    obtain ⟨w, rfl⟩ := hp.surjective z
    have hw : w ∈ p ⁻¹' K := connectedComponentIn_subset K y hz
    have hsub : connectedComponentIn (p ⁻¹' K) w ⊆ p ⁻¹' connectedComponentIn K y := by
      rw [connectedComponentIn_eq hz]
      exact image_subset_iff.1 ((isPreconnected_connectedComponentIn.image p
        hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
          ⟨w, mem_connectedComponentIn hw, rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _)))
    rcases c.span W p hp w hw with h | ⟨a, b, hab, -⟩
    · exact h.notMem_of_mem_left (mem_connectedComponentIn hw) (Or.inr hzP)
    · obtain ⟨ha, has⟩ := hab.ge (mem_insert a _)
      exact hy.2.notMem_of_mem_left (hsub ha) has
  have hwhole : ∀ y (hy : y ∈ c.newSides),
      connectedComponent (⟨y, hKR hy.1⟩ : R) ⊆ Subtype.val ⁻¹' connectedComponentIn K y := by
    intro y hy
    refine IsClopen.connectedComponent_subset ⟨?_, isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
      (mem_connectedComponentIn (F := K) hy.1)
    · rw [connectedComponentIn_eq_image hy.1]
      exact (hK.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent).preimage
        continuous_subtype_val
    · have hzK : (z : X) ∈ K := connectedComponentIn_subset _ _ hz
      have hnear : Subtype.val ⁻¹' K ∈ 𝓝 z :=
        Filter.mem_of_superset ((isClosed_closure.isOpen_compl.preimage
          continuous_subtype_val).mem_nhds (hmiss y hy _ hz))
          fun t ht => ⟨t.2.1, by_contra fun h => ht (subset_closure ⟨t.2.2, h⟩)⟩
      refine Filter.mem_of_superset (connectedComponentIn_mem_nhds hnear) fun t ht => ?_
      rw [mem_preimage, connectedComponentIn_eq hz]
      exact (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨z, mem_connectedComponentIn (F := Subtype.val ⁻¹' K) hzK, rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨t, ht, rfl⟩
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxR : x ∈ R := closure_minimal (fun y hy => hKR hy.1) hR hx
  obtain ⟨U, hU, hUc⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨x, hxR⟩ : R)))
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU
    ((Set.ext_iff.1 hUc ⟨x, hxR⟩).2 mem_connectedComponent)
  have hxy : x ∈ connectedComponentIn K y := hwhole y hy <| by
    rw [← connectedComponent_eq ((Set.ext_iff.1 hUc ⟨y, hKR hy.1⟩).1 hyU)]
    exact mem_connectedComponent
  exact ⟨connectedComponentIn_subset _ _ hxy, by rw [← connectedComponentIn_eq hxy]; exact hy.2⟩

omit [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] in
include hp in
/-- **An old lifted side is no part of a new one.** -/
theorem connectedComponentIn_sides (hn : IsClosed c.newSides) {w : W}
    (hw : p w ∈ m.sides) :
    connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w =
      connectedComponentIn (p ⁻¹' m.sides) w := by
  rw [preimage_union]
  refine connectedComponentIn_union_of_disjoint (c.isClosed_sides.preimage hp.isCoveringMap.continuous)
    (hn.preimage hp.isCoveringMap.continuous) (Disjoint.preimage p ?_) hw
  exact disjoint_right.2 fun x hx =>
    hx.2.notMem_of_mem_left (mem_connectedComponentIn hx.1)

include hp in
omit [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- A lifted side crosses each lifted surface in a connected set. -/
theorem isPreconnected_inter_pieceSet (hn : IsClosed c.newSides) {w : W} (hw : p w ∈ m.sides ∪ c.newSides)
    (e : Canon.Piece (p w₀) c.C.surface) :
    IsPreconnected (connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w ∩ hp.pieceSet w₀ e) := by
  rcases hw with hw | hw
  · rw [c.connectedComponentIn_sides hp hn hw]
    refine (c.C.subsingleton_inter_pieceSet hp w₀ c.sides_subset (c.once W p hp)
      (fun z hz => (c.span W p hp z hz).imp_left fun h => ?_) w e).isPreconnected
    exact h.mono_right (preimage_mono subset_union_left)
  · set T := connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w
    have hT : T ⊆ p ⁻¹' c.C.surface := by
      have h : T = connectedComponentIn (p ⁻¹' c.newSides) w := by
        show connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w = _
        rw [preimage_union, union_comm]
        refine connectedComponentIn_union_of_disjoint (hn.preimage hp.isCoveringMap.continuous)
          (c.isClosed_sides.preimage hp.isCoveringMap.continuous) (Disjoint.preimage p ?_) hw
        exact disjoint_left.2 fun x hx =>
          hx.2.notMem_of_mem_left (mem_connectedComponentIn hx.1)
      rw [h]
      exact (connectedComponentIn_subset _ _).trans fun y hy => hy.1.1
    by_cases hne : (T ∩ hp.pieceSet w₀ e).Nonempty
    · rw [inter_eq_left.2 (c.C.subset_pieceSet_of_isPreconnected hp w₀
        isPreconnected_connectedComponentIn hT hne)]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty.1 hne]
      exact isPreconnected_empty

omit [CompactSpace X] [T2Space X'] in
/-- What the points of a lifted piece lie over is its closed region. -/
theorem mem_region (hX : IsTopologicalManifold 3 X)
    (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})) :
    y.1.1.2 ∈ c.C.region hp w₀ v :=
  (c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v y).2

include hπq hX in
omit [CompactSpace X] [T2Space X'] in
/-- **The lifted sides of a child** are what the lifted sides of the parent, old and new, leave in
the region of the vertex. -/
theorem connectedComponentIn_child_sides {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : y ∈ π ⁻¹' (m'.restrict K).sides) :
    connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y =
      {u | u.1.1.2 ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y.1.1.2} := by
  rw [c.preimage_restrict_sides hp w₀ hπq] at hy ⊢
  have hloc := IsSplitting.exists_nhds_loops_null hX
  show connectedComponentIn {u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) |
    u.1.1.2 ∈ p ⁻¹' (m.sides ∪ c.newSides)} y = _
  rw [c.splitting.connectedComponentIn_vertex_preimage hp w₀ c.isManifold hloc v
    (p ⁻¹' (m.sides ∪ c.newSides)) hy,
    c.C.connectedComponentIn_inter_region hp w₀ hloc ⟨hy, c.mem_region hp w₀ hX y⟩
      (c.isPreconnected_inter_pieceSet hp w₀ (c.isClosed_newSides hX hp) hy)]
  ext u
  exact ⟨fun h => h.1, fun h => ⟨h, c.mem_region hp w₀ hX u⟩⟩

include hπq hX in
omit [CompactSpace X] [T2Space X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A place of the child is in its patterned part. -/
theorem child_place_subset (hK : IsOpen K) {P : Set W}
    (hP : P ⊆ p ⁻¹' (m.patterned ∪ c.C.surface)) :
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) | y.1.1.2 ∈ P} ⊆
      π ⁻¹' (m'.restrict K).patterned := by
  rw [c.preimage_restrict_patterned hX hp w₀ hπq hK]
  exact fun y hy => hP hy

include hπq hX in
omit [CompactSpace X] [T2Space X'] in
/-- **Places of a child.**  A point or a lifted side of the parent, old or new, that meets the
closed region of a vertex leaves a point or a lifted side in the child. -/
theorem child_place_cases {P : Set W} (hmeet : v ∈ c.C.vertexSet hp w₀ P)
    (hP : (∃ a, P = {a}) ∨ ∃ a ∈ p ⁻¹' (m.sides ∪ c.newSides),
      P = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a) :
    (∃ y, {u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) | u.1.1.2 ∈ P} = {y}) ∨
      ∃ y ∈ π ⁻¹' (m'.restrict K).sides,
        {u : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) | u.1.1.2 ∈ P} =
          connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨w, hwP, hwv⟩ := hmeet
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have he : ∀ u, (e u : W) = u.1.1.2 := fun _ => rfl
  have hy : (e.symm ⟨w, hwv⟩).1.1.2 = w := congrArg Subtype.val (e.apply_symm_apply ⟨w, hwv⟩)
  rcases hP with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩
  · refine .inl ⟨e.symm ⟨w, hwv⟩, ext fun u => ⟨fun hu => e.injective (Subtype.ext ?_), ?_⟩⟩
    · rw [he, he, hy]
      exact hu.trans hwP.symm
    · rintro rfl
      rw [mem_ofPred_eq, hy]
      exact hwP
  · have hyS : e.symm ⟨w, hwv⟩ ∈ π ⁻¹' (m'.restrict K).sides := by
      rw [c.preimage_restrict_sides hp w₀ hπq]
      show p (e.symm ⟨w, hwv⟩).1.1.2 ∈ m.sides ∪ c.newSides
      rw [hy]
      exact connectedComponentIn_subset (p ⁻¹' (m.sides ∪ c.newSides)) a hwP
    refine .inr ⟨e.symm ⟨w, hwv⟩, hyS, ?_⟩
    rw [c.connectedComponentIn_child_sides hX hp w₀ hπq hyS, hy,
      connectedComponentIn_eq hwP]

include hπq hX in
omit [CompactSpace X] [T2Space X'] in
/-- **Every lifted side of a child** is left by the place of a parent face at the vertex or by a
new side. -/
theorem child_exists_side {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
    (st : Stage m p G D) {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : y ∈ π ⁻¹' (m'.restrict K).sides) :
    (∃ u, v ∈ c.C.vertexSet hp w₀ (st.place u) ∧
      connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y = {z | z.1.1.2 ∈ st.place u}) ∨
      p y.1.1.2 ∈ c.newSides ∧ connectedComponentIn (π ⁻¹' (m'.restrict K).sides) y =
        {z | z.1.1.2 ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y.1.1.2} := by
  rw [c.connectedComponentIn_child_sides hX hp w₀ hπq hy]
  rw [c.preimage_restrict_sides hp w₀ hπq] at hy
  rcases hy with hy | hy
  · obtain ⟨u, hu⟩ := st.exists_side _ hy
    refine .inl ⟨u, ⟨_, hu ▸ mem_connectedComponentIn hy, c.mem_region hp w₀ hX y⟩, ?_⟩
    rw [c.connectedComponentIn_sides hp (c.isClosed_newSides hX hp) hy, hu]
  · exact .inr ⟨hy, rfl⟩

end Cut

end Manifold3.Pattern

end
