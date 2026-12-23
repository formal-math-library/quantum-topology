/-
The step along one cut, from drawn cut regions.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildStage
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Hyperbolic
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NoAccidental
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NoProduct
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Manifold3.Hyperbolisation.Proofs.CutAssembly

/-!
# The step along one cut

A stage can be cut as soon as its skeleton under the cut has a cut region, oriented as the left
sides of the cut, whose new faces are drawn on the lifted surfaces and which shows the crossed cusps: the children of the tree
of pieces are then stages on the components of the cut space, and with them the tree is atoroidal.

## Main results

* `Manifold3.Pattern.Cut.exists_childStages`: all children of a drawn cut region are stages.
* `Manifold3.Pattern.cutStep_of_drawings`: the step from drawn cut regions.
-/

noncomputable section

open Set Topology TopManifold MulAction
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

section

variable [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] (c : Cut m m')
  (hX : IsTopologicalManifold 3 X) (hp : Canon.IsUniversalCover p) (w₀ : W)
  [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] (st : Stage m p G D) {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}
  (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  (hσT : σ.T = c.C.graph (p w₀))
  (hsmul : ∀ g (x : Canon.Piece (p w₀) c.C.surfaceᶜ), g • x = hp.deckLoop w₀ (st.deck g) • x)
  {S : CutRegion σ L} (hS : S.IsCellular) (P : c.Placing hp w₀ st S)
  (hor : ∀ v, ∃ τ, IsCornerSign (S.graphAt v) (fun a b d => S.childSign st.sign a.1 b.1 d.1) τ ∧
    IsLeftSign m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v)
      (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
      (fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1}) τ)

include hσS hσT hsmul hor in
/-- **Every child of a drawn cut region is a stage** on the component of the cut space below it,
covered by the lifted piece, with the deck group moving it as the parent's does and every face
placed as drawn. -/
theorem Cut.exists_childStages (v : Canon.Piece (p w₀) c.C.surfaceᶜ) :
    ∃ (x : X') (π : c.LiftedPiece hp w₀ v → connectedComponent x), Canon.IsUniversalCover π ∧
      (∀ y, (π y : X') = y.1.1.1) ∧
      ∃ st' : Stage (m'.restrict (connectedComponent x)) π (stabilizer G v)
          ((S.pieces st hS (P.free_pair hX)).childGraph v),
        (∀ (g : stabilizer G v) (y : c.LiftedPiece hp w₀ v),
          (st'.deck g • y).1.1.2 = st.deck (g : G) • y.1.1.2) ∧
        st'.sign = (S.pieces st hS (P.free_pair hX)).childSign v ∧
        ∀ a : (S.pieces st hS (P.free_pair hX)).Child v,
          st'.place a = {y | y.1.1.2 ∈ st.childPlace P.place a.1} := by
  obtain ⟨z, rfl⟩ := c.splitting.surjective_vertex hp w₀ c.isManifold v
  obtain ⟨π, deck', hπ, hπq, hdeck⟩ := c.exists_childCover hX hp w₀ st.deck hsmul z
  have := c.isManifold.locallyPathConnectedSpace
  obtain ⟨st', rfl, hsign, hplace⟩ := Cut.exists_childStage hX hσS P hσT hsmul hS (hor _)
    isOpen_connectedComponent hπq deck' hdeck
  exact ⟨z.1.1, π, hπ, hπq, st', hdeck, hsign, hplace⟩

include hσS hσT hsmul hor in
/-- **The tree of pieces of a drawn cut region is atoroidal** when two kept faces at one new face
that are not adjacent are sides of one cusp, two sides of one cusp crossing one edge are at one
new face of it, and two sides of one cusp at a vertex are kept by one element or have two common
neighbours there. -/
theorem Cut.isAtoroidal_pieces (hD : CoxeterExtension.IsInvariant G D)
    (htouch : ∀ (n : S.New) (k k' : σ.Kept), S.newFaces.childAdj.Adj (.inl k) (.inr n) →
      S.newFaces.childAdj.Adj (.inl k') (.inr n) → k.1.2 ≠ k'.1.2 → ¬ D.Adj k.1.2 k'.1.2 →
      ∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    (hstrip : ∀ k k' : σ.Kept, k.1.1 = k'.1.1 → k.1.2 ≠ k'.1.2 → ∀ y, σ.T.Adj k.1.1 y →
      k.1.2 ∈ σ.S y → k'.1.2 ∈ σ.S y →
      (∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) →
      ∃ n : S.New, S.newFaces.edge n = (k.1.1, y) ∧ S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
        S.newFaces.childAdj.Adj (.inl k') (.inr n))
    (hcrossed : ∀ k k' : σ.Kept, k.1.1 = k'.1.1 →
      TreeOfPieces.HasCuspPair G D k.1.2 k'.1.2 →
      (∃ g : G, g ≠ 1 ∧ g • k.1.1 = k.1.1 ∧ g • k.1.2 = k.1.2 ∧ g • k'.1.2 = k'.1.2) ∨
        ∃ a b : S.FaceAt k.1.1, a ≠ b ∧ ¬ S.newFaces.childAdj.Adj a.1 b.1 ∧
          S.newFaces.childAdj.Adj (.inl k) a.1 ∧ S.newFaces.childAdj.Adj (.inl k) b.1 ∧
          S.newFaces.childAdj.Adj (.inl k') a.1 ∧ S.newFaces.childAdj.Adj (.inl k') b.1) :
    (S.pieces st hS (P.free_pair hX)).IsAtoroidal hD := by
  set 𝒯 := S.pieces st hS (P.free_pair hX)
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have : LocallyPathConnectedSpace W := hp.isCoveringMap.locallyPathConnectedSpace
  have hT : 𝒯.T = c.C.graph (p w₀) := hσT
  have hfaces : ∀ x u, u ∈ 𝒯.parentFaces x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u) := fun x u => by
    rw [← hσS]
    refine ⟨fun ⟨k, hk, hku⟩ => ?_, fun h => ⟨⟨(x, u), h⟩, rfl, rfl⟩⟩
    exact hk ▸ hku ▸ k.2
  have hch := c.exists_childStages hX hp w₀ st hσS hσT hsmul hS P hor
  refine ⟨fun f hf x h h1 hmem hx => ?_, fun e he => ?_, fun e he A _ hA => ?_,
    fun e h he hh hinf hcusp => ?_⟩
  · refine c.cuspidal hX hp w₀ st hsmul 𝒯 hD (fun v => ?_) (fun x k k' hk hk' hpair => ?_)
      f hf x h h1 hmem hx
    · obtain ⟨x, π, hπ, hπq, st', hdeck, -, -⟩ := hch v
      exact ⟨connectedComponent x, π, hπ, hπq, st', hdeck⟩
    · subst hk
      refine (hcrossed k k' hk'.symm hpair).imp id fun ⟨a, b, hab, hnab, h₁, h₂, h₃, h₄⟩ => ?_
      exact ⟨rfl, hk', a, b, hab, hnab, h₁, h₂, h₃, h₄⟩
  · refine c.relIndex_edgeGroup_eq_zero hX hp st 𝒯 hD (hp.pieceSet w₀) (fun x => ?_) ?_
      (fun g x => ?_) (fun x u => ?_) (fun x y hxy => ?_) e he
    · obtain ⟨v₀, hv₀, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ x
      exact ⟨v₀, hv₀, hR.symm⟩
    · intro x y hxy
      obtain ⟨v₀, hv₀, hv₀x⟩ := hp.exists_pieceAt_eq w₀ x
      obtain ⟨_, h⟩ : v₀ ∈ hp.pieceSet w₀ y := hxy ▸ ⟨hv₀, hv₀x⟩
      exact hv₀x.symm.trans h
    · obtain ⟨v₀, hv₀, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ x
      obtain ⟨v₁, hv₁, hR₁, -⟩ := c.exists_component_eq_pieceSet hp w₀ (g • x)
      rw [← hR, ← hR₁, Canon.deckTransformations.smul_connectedComponentIn (A := c.C.surfaceᶜ) _ hv₀]
      refine connectedComponentIn_eq ?_
      rw [hR₁]
      obtain ⟨h, h'⟩ : v₀ ∈ hp.pieceSet w₀ x := hR ▸ mem_connectedComponentIn hv₀
      exact ⟨((st.deck g).2 v₀).symm ▸ hv₀,
        by rw [hp.pieceAt_deck w₀ (st.deck g) v₀ h, h', ← hsmul]⟩
    · rw [hfaces, c.C.closure_pieceSet_compl hp w₀ x]
      exact Iff.rfl
    · rw [hT] at hxy
      obtain ⟨ε, hε⟩ : ∃ ε, (c.C.minus ε = x ∧ c.C.plus ε = y) ∨
          (c.C.minus ε = y ∧ c.C.plus ε = x) := by
        rcases (c.C.graph_adj_iff hloc).1 hxy with ⟨ε, h₁, h₂⟩ | ⟨ε, h₁, h₂⟩
        exacts [⟨ε, .inl ⟨h₁, h₂⟩⟩, ⟨ε, .inr ⟨h₁, h₂⟩⟩]
      obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ ε
      refine ⟨z, hz, ⟨z, ?_, mem_connectedComponentIn (F := p ⁻¹' c.C.surface) hz⟩,
        fun g hgx hgy => (c.C.smul_ends_eq_iff hp w₀ hloc _ hz).1 ?_⟩
      · rw [c.C.closure_pieceSet_compl hp w₀ x]
        exact c.C.pieceSet_subset_region hp w₀ (hε.imp And.left And.right) ⟨hz, rfl⟩
      · rw [← hsmul, ← hsmul]
        rcases hε with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
        exacts [⟨hgx, hgy⟩, ⟨hgy, hgx⟩]
  · exact c.edgeGroup_not_virtually_commutative hX hp w₀ st hsmul 𝒯 hT hfaces hD he hA
  · refine c.noAccidental hX hp w₀ st hsmul 𝒯 hT hfaces hD (fun v => ?_) htouch
      (fun k k' hkk hne y hy hk hk' hw => ?_) he hh hinf hcusp
    · obtain ⟨x, π, hπ, hπq, st', hdeck, -, hplace⟩ := hch v
      refine ⟨connectedComponent x, π, hπ, hπq, st', hdeck, fun k y hy => ?_,
        fun n hn y hy => ?_⟩
      · exact (hplace (𝒯.keptFace v k)).le hy
      · replace hy := (hplace ⟨.inr n, hn⟩).le hy
        obtain ⟨ε, hε, hne⟩ := P.place_subset n
        exact ⟨ε, hε hy, hne⟩
    · exact hstrip k k' hkk hne y hy ((hσS _ _).2 ((hfaces _ _).1 hk))
        ((hσS _ _).2 ((hfaces _ _).1 hk')) hw

end

/-- **The step along one cut** from a drawn cut region over each cut of a stage, oriented and with
the crossed cusps in it. -/
theorem cutStep_of_drawings
    (h : ∀ (X X' W : Type) [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
      [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space X'] [CompactSpace X']
      [PathConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
      [LocallyCompactSpace W] (m : Marking X) (m' : Marking X') (hX : IsTopologicalManifold 3 X),
      Canon.IsOrientableManifold 3 X → IsIrreducible X →
      ∀ (c : Cut m m') (p : W → X) (hp : Canon.IsUniversalCover p) (w₀ : W) (G : Type) [Group G]
        (F : Type) [MulAction G F] (D : SimpleGraph F) (st : Stage m p G D),
        letI := vertexAction c.C hp w₀ st.deck
        ∃ (L : Type) (_ : MulAction G L) (S : CutRegion (st.skeleton c hp w₀ hX) L)
          (_ : S.IsCellular) (P : c.Placing hp w₀ st S),
          (∀ v, ∃ τ,
            IsCornerSign (S.graphAt v) (fun a b d => S.childSign st.sign a.1 b.1 d.1) τ ∧
            IsLeftSign m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v)
              (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
              (fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1}) τ) ∧
          (∀ (n : S.New) (k k' : (st.skeleton c hp w₀ hX).Kept),
            S.newFaces.childAdj.Adj (.inl k) (.inr n) →
            S.newFaces.childAdj.Adj (.inl k') (.inr n) → k.1.2 ≠ k'.1.2 →
            ¬ D.Adj k.1.2 k'.1.2 →
            ∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
              p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) ∧
          (∀ k k' : (st.skeleton c hp w₀ hX).Kept, k.1.1 = k'.1.1 → k.1.2 ≠ k'.1.2 →
            ∀ y, (st.skeleton c hp w₀ hX).T.Adj k.1.1 y →
            k.1.2 ∈ (st.skeleton c hp w₀ hX).S y → k'.1.2 ∈ (st.skeleton c hp w₀ hX).S y →
            (∃ w, st.place k.1.2 ∪ st.place k'.1.2 ⊆
              p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w) →
            ∃ n : S.New, S.newFaces.edge n = (k.1.1, y) ∧
              S.newFaces.childAdj.Adj (.inl k) (.inr n) ∧
              S.newFaces.childAdj.Adj (.inl k') (.inr n)) ∧
          ∀ k k' : (st.skeleton c hp w₀ hX).Kept, k.1.1 = k'.1.1 →
            TreeOfPieces.HasCuspPair G D k.1.2 k'.1.2 →
            (∃ g : G, g ≠ 1 ∧ g • k.1.1 = k.1.1 ∧ g • k.1.2 = k.1.2 ∧ g • k'.1.2 = k'.1.2) ∨
              ∃ a b : S.FaceAt k.1.1, a ≠ b ∧ ¬ S.newFaces.childAdj.Adj a.1 b.1 ∧
                S.newFaces.childAdj.Adj (.inl k) a.1 ∧ S.newFaces.childAdj.Adj (.inl k) b.1 ∧
                S.newFaces.childAdj.Adj (.inl k') a.1 ∧ S.newFaces.childAdj.Adj (.inl k') b.1) :
    CutStep := by
  intro X X' _ _ _ _ _ _ _ m m' hX hor hi c W _ p hp G _ F _ D st
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := hp.simplyConnectedSpace
  have : LocallyPathConnectedSpace W := hp.isCoveringMap.locallyPathConnectedSpace
  have hWm := hX.toOther.of_isCoveringMap hp.isCoveringMap
  have : LocallyCompactSpace W := hWm.locallyCompactSpace
  obtain ⟨w₀⟩ : Nonempty W := inferInstance
  let := vertexAction c.C hp w₀ st.deck
  obtain ⟨L, _, S, hS, P, hO, htouch, hstrip, hcrossed⟩ :=
    h X X' W m m' hX hor hi c p hp w₀ G F D st
  have hσS : ∀ u x, u ∈ (st.skeleton c hp w₀ hX).S x ↔
      x ∈ c.C.vertexSet hp w₀ (st.place u) := fun _ _ => Iff.rfl
  have hσT : (st.skeleton c hp w₀ hX).T = c.C.graph (p w₀) := rfl
  have hsmul : ∀ g (x : Canon.Piece (p w₀) c.C.surfaceᶜ),
      g • x = hp.deckLoop w₀ (st.deck g) • x := fun g x => by
    show TorusTheorem.deckLoopEquiv hp w₀ (st.deck g) • x = _
    rw [TorusTheorem.deckLoopEquiv_apply]
  refine ⟨st.isSurfacePattern.invariant, _, _, _, inferInstance, inferInstance, inferInstance,
    S.pieces st hS (P.free_pair hX),
    c.isAtoroidal_pieces hX hp w₀ st hσS hσT hsmul hS P hO _ htouch hstrip hcrossed, fun v => ?_⟩
  obtain ⟨x, π, hπ, -, st', -, hsign, -⟩ :=
    c.exists_childStages hX hp w₀ st hσS hσT hsmul hS P hO v
  exact ⟨x, _, inferInstance, π, hπ, st', hsign⟩

end Manifold3.Pattern

end
