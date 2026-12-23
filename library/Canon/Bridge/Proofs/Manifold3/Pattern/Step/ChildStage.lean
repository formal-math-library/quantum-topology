/-
The child stages of a cut stage with drawn new faces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildPeripheral
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspFacts
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildReachable
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildSquares
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Lemmas.Manifold3.Pattern.CutRegionSurface

/-!
# Child stages

The tree of pieces of a cut region over a cut stage, with the new faces drawn on the lifted
surfaces, has a stage as its child at each vertex: on the component of the cut space below, whose
universal cover is the lifted piece and whose deck group is the stabiliser of the vertex, a face is
placed where it is drawn.  The conditions at kept faces are inherited from the parent, those at new
faces are those of a good drawing.

## Main results

* `Manifold3.Pattern.CutRegion.pieces`: the tree of pieces of a cut region over a stage.
* `Manifold3.Pattern.Cut.exists_childStage`: its children are stages.
-/

noncomputable section

open Set Topology TopManifold MulAction
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

/-- The tree of pieces of a cut region over a stage. -/
@[reducible] def CutRegion.pieces {V L : Type} [MulAction G V] [MulAction G L] {σ : Skeleton G D V}
    (S : CutRegion σ L) (st : Stage m p G D) (hS : S.IsCellular)
    (hpair : ∀ (n n' : S.New) (g : G), S.newFaces.edge n = S.newFaces.edge n' → n ≠ n' →
      g • n = n → g • n' = n' → g = 1) :
    TreeOfPieces G D st.sign V σ.Kept S.New :=
  S.treeOfPieces st.sign S.stabiliser_comm hS.connected_link S.eq_one_of_childAdj hpair
    (S.childSign_smul st.sign_smul) hS.isCrossed

variable [T2Space X] [CompactSpace X] [T2Space X'] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] {c : Cut m m'}
  (hX : IsTopologicalManifold 3 X) {hp : Canon.IsUniversalCover p} {w₀ : W}
  [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] {st : Stage m p G D} {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}
  (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  {S : CutRegion σ L}

namespace Cut.Placing

variable (P : c.Placing hp w₀ st S) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

omit [CompactSpace X] [T2Space X'] in
include hσS in
/-- A child face at a vertex is drawn in its closed region. -/
theorem mem_vertexSet (a : S.FaceAt v) :
    v ∈ c.C.vertexSet hp w₀ (st.childPlace P.place a.1) := by
  obtain ⟨k | n, rfl⟩ := a
  · exact (hσS _ _).1 k.2
  · obtain ⟨e, he, hn⟩ := P.place_subset n
    obtain ⟨w, hw⟩ : (P.place n).Nonempty := by
      rcases P.place_cases n with ⟨w, hw⟩ | ⟨w, hw, hn⟩
      · exact ⟨w, hw ▸ mem_singleton w⟩
      · exact ⟨w, hn ▸ mem_connectedComponentIn (F := p ⁻¹' (m.sides ∪ c.newSides)) (Or.inr hw)⟩
    refine ⟨w, hw, c.C.pieceSet_subset_region hp w₀ ?_ (he hw)⟩
    rcases hn with hn | hn
    exacts [.inl (congrArg Prod.fst hn).symm, .inr (congrArg Prod.fst hn).symm]

include hX in
omit [CompactSpace X] [T2Space X'] in
/-- A child face is drawn at a point or along a lifted side of the parent, old or new. -/
theorem childPlace_cases (a : σ.Kept ⊕ S.New) :
    (∃ w, st.childPlace P.place a = {w}) ∨ ∃ w ∈ p ⁻¹' (m.sides ∪ c.newSides),
      st.childPlace P.place a = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w := by
  rcases a with k | n
  · refine (st.place_cases k.1.2).imp_right fun ⟨w, hw, hu⟩ => ⟨w, .inl hw, ?_⟩
    exact hu.trans (c.connectedComponentIn_sides hp (c.isClosed_newSides hX hp) hw).symm
  · exact (P.place_cases n).imp_right fun ⟨w, hw, hn⟩ => ⟨w, .inr hw, hn⟩

omit [CompactSpace X] [T2Space X'] in
/-- A child face is drawn over the patterned part and the surface. -/
theorem childPlace_subset (a : σ.Kept ⊕ S.New) :
    st.childPlace P.place a ⊆ p ⁻¹' (m.patterned ∪ c.C.surface) := by
  rcases a with k | n
  · exact fun z hz => .inl (st.place_subset _ hz)
  · obtain ⟨e, he, -⟩ := P.place_subset n
    exact fun z hz => .inr (he hz).1

omit [CompactSpace X] [T2Space X'] in
/-- The drawing moves with the group. -/
theorem childPlace_smul (g : G) (a : σ.Kept ⊕ S.New) :
    st.childPlace P.place (Sum.map (g • ·) (g • ·) a) =
      st.deck g • st.childPlace P.place a := by
  rcases a with k | n
  · exact st.place_smul g k.1.2
  · exact P.place_smul g n

omit [CompactSpace X] [T2Space X'] in
/-- The links of the drawing move with the group. -/
theorem childLink_smul (g : G) (a b : σ.Kept ⊕ S.New) :
    st.childLink P.link (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) b) =
      st.deck g • st.childLink P.link a b := by
  rcases a with k | n
  · rcases b with k' | n
    · exact st.link_smul g k.1.2 k'.1.2
    · exact P.link_smul g (.inl k) (.inr n)
  · exact P.link_smul g (.inr n) b

omit [CompactSpace X] [T2Space X'] in
/-- The links of the drawing have no direction. -/
theorem childLink_comm (a b : σ.Kept ⊕ S.New) :
    st.childLink P.link a b = st.childLink P.link b a := by
  rcases a with k | n <;> rcases b with k' | n'
  exacts [st.link_comm _ _, P.link_comm _ _, P.link_comm _ _, P.link_comm _ _]

include hX P in
omit [CompactSpace X] [T2Space X'] in
/-- **Two new faces of one edge share no stabiliser**: an element that fixes both keeps the two
cusp components of their lines, which are one, and its trace on the surface is one line. -/
theorem free_pair (n n' : S.New) (g : G) (he : S.newEdge n = S.newEdge n') (hne : n ≠ n')
    (hn : g • n = n) (hn' : g • n' = n') : g = 1 := by
  by_contra hg
  have line : ∀ n, g • n = n → ∃ w ∈ p ⁻¹' c.newSides, w ∈ P.place n ∧
      P.place n = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w ∧
      st.deck g • connectedComponentIn (p ⁻¹' m.cusp) w =
        connectedComponentIn (p ⁻¹' m.cusp) w := by
    intro n hn
    have hfix : st.deck g • P.place n = P.place n := by rw [← P.place_smul, hn]
    rcases P.place_cases n with ⟨w, hw⟩ | ⟨w, hw, hpl⟩
    · rw [hw, smul_set_singleton, singleton_eq_singleton_iff] at hfix
      exact absurd (st.deck.injective
        ((TorusTheorem.eq_one_of_smul_eq hp hfix).trans (map_one _).symm)) hg
    have hwP : w ∈ P.place n :=
      hpl ▸ mem_connectedComponentIn (F := p ⁻¹' (m.sides ∪ c.newSides)) (Or.inr hw)
    refine ⟨w, hw, hwP, hpl, ?_⟩
    have hgw := hfix.le (smul_mem_smul_set hwP)
    rw [hpl] at hgw
    rw [Canon.deckTransformations.smul_connectedComponentIn _ hw.1.2]
    exact (connectedComponentIn_eq (connectedComponentIn_mono w
      (preimage_mono c.sides_union_newSides_subset) hgw)).symm
  obtain ⟨w, hw, hwP, hpl, hkeep⟩ := line n hn
  obtain ⟨w', hw', hwP', hpl', hkeep'⟩ := line n' hn'
  have hcusp := st.malnormal g hg w hw.1.2 w' hw'.1.2 hkeep hkeep'
  obtain ⟨e, hsub, hends⟩ := P.place_subset n
  obtain ⟨e', hsub', hends'⟩ := P.place_subset n'
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain rfl : e = e' := by
    rcases hends with h | h <;> rcases hends' with h' | h' <;>
      rw [he, h'] at h <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    · exact c.C.ends_injective hloc h₁.symm h₂.symm
    · exact absurd ⟨h₁.symm, h₂.symm⟩ (c.C.minus_ne_plus hloc e e')
    · exact absurd ⟨h₁, h₂⟩ (c.C.minus_ne_plus hloc e' e)
    · exact c.C.ends_injective hloc h₂.symm h₁.symm
  refine disjoint_left.1 (P.disjoint_place (.inr n) n' (congrArg Prod.fst he)
    (fun h => hne (Sum.inr_injective h))) (?_ : w' ∈ P.place n) hwP'
  obtain ⟨z, hz, he'⟩ := hp.exists_pieceAt_eq w₀ e
  have hpre := c.isPreconnected_cusp_inter_pieceSet hp w₀ w e
  have hsubset : connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ e ⊆
      p ⁻¹' (c.C.surface ∩ m.cusp) := fun y hy =>
    ⟨hy.2.1, connectedComponentIn_subset (p ⁻¹' m.cusp) w hy.1⟩
  have hww' : w' ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w :=
    hpre.subset_connectedComponentIn ⟨mem_connectedComponentIn hw.1.2, hsub hwP⟩ hsubset
      ⟨hcusp ▸ mem_connectedComponentIn hw'.1.2, hsub' hwP'⟩
  rw [hpl]
  refine (isPreconnected_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp))
    (x := w)).subset_connectedComponentIn (mem_connectedComponentIn hw.1) (fun y hy => ?_) hww'
  refine Or.inr ⟨connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) w hy, ?_⟩
  rw [connectedComponentIn_eq (show p w ∈ connectedComponentIn (c.C.surface ∩ m.cusp) (p y) from ?_)]
  · exact hw.2
  · exact (isPreconnected_connectedComponentIn.image p
      hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
        ⟨y, mem_connectedComponentIn
          (connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) w hy), rfl⟩
        (image_subset_iff.2 (connectedComponentIn_subset _ _))
        ⟨w, connectedComponentIn_eq hy ▸ mem_connectedComponentIn hw.1, rfl⟩

end Cut.Placing

namespace Cut

variable (P : c.Placing hp w₀ st S) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
  (hσT : σ.T = c.C.graph (p w₀))
  (hsmul : ∀ g (x : Canon.Piece (p w₀) c.C.surfaceᶜ), g • x = hp.deckLoop w₀ (st.deck g) • x)
  (hS : S.IsCellular)
  (hor : ∃ τ, IsCornerSign (S.graphAt v) (fun a b d => S.childSign st.sign a.1 b.1 d.1) τ ∧
    IsLeftSign m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v)
      (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
      (fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1}) τ)

include hX hσS hσT hsmul hS hor in
omit [CompactSpace X] [T2Space X'] in
/-- **The child at a vertex is a stage** on the component of the cut space below it, with every
face placed as drawn. -/
theorem exists_childStage {U : Set X'} (hU : IsOpen U)
    {π : c.LiftedPiece hp w₀ v → ↥U} (hπq : ∀ y, (π y : X') = y.1.1.1)
    (deck' : stabilizer G v ≃* Canon.deckTransformations π)
    (hdeck : ∀ (g : stabilizer G v) (y : c.LiftedPiece hp w₀ v),
      (deck' g • y).1.1.2 = st.deck (g : G) • y.1.1.2) :
    ∃ st' : Stage (m'.restrict U) π (stabilizer G v) ((S.pieces st hS (P.free_pair hX)).childGraph v),
      st'.deck = deck' ∧ st'.sign = (S.pieces st hS (P.free_pair hX)).childSign v ∧
      ∀ a : (S.pieces st hS (P.free_pair hX)).Child v,
        st'.place a = {y | y.1.1.2 ∈ st.childPlace P.place a.1} := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have := c.locallyConnectedSpace_patterned
  have hsv := st.sides_traces
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have he : ∀ y, (e y : W) = y.1.1.2 := fun _ => rfl
  have hsym : ∀ w (hw : w ∈ c.C.region hp w₀ v), (e.symm ⟨w, hw⟩).1.1.2 = w :=
    fun w hw => congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
  have hinj : ∀ {y z : c.LiftedPiece hp w₀ v}, y.1.1.2 = z.1.1.2 → y = z :=
    fun h => e.injective (Subtype.ext h)
  have hpre : ∀ s : Set X', π ⁻¹' (Subtype.val ⁻¹' s) =
      {y : c.LiftedPiece hp w₀ v | y.1.1.1 ∈ s} := fun s => by
    ext y
    show (π y : X') ∈ s ↔ _
    rw [hπq]
    rfl
  have hpt : π ⁻¹' ((m'.restrict U).patterned \ (m'.restrict U).traces) =
      {y : c.LiftedPiece hp w₀ v |
        p y.1.1.2 ∈ m.patterned ∪ c.C.surface ∧ y.1.1.1 ∉ m'.traces} := by
    rw [preimage_sdiff, c.preimage_restrict_patterned hX hp w₀ hπq hU]
    show _ \ π ⁻¹' (Subtype.val ⁻¹' m'.traces) = _
    rw [hpre]
    rfl
  let 𝒯 := S.pieces st hS (P.free_pair hX)
  let pl : 𝒯.Child v → Set (c.LiftedPiece hp w₀ v) :=
    fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1}
  let ln : 𝒯.Child v → 𝒯.Child v → Set (c.LiftedPiece hp w₀ v) :=
    fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1}
  have hkept : ∀ {k : σ.Kept}, k.1.1 = v → v ∈ c.C.vertexSet hp w₀ (st.place k.1.2) :=
    fun {k} h => h ▸ (hσS _ _).1 k.2
  have hsmulset : ∀ (g : stabilizer G v) (s : Set W),
      {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.deck (g : G) • s} = deck' g • {y | y.1.1.2 ∈ s} :=
    fun g s => (c.smul_child_place hp w₀ _ _ (hdeck g) s).symm
  have hplace : ∀ (g : stabilizer G v) a, pl (g • a) = deck' g • pl a := fun g a => by
    show {y : c.LiftedPiece hp w₀ v |
      y.1.1.2 ∈ st.childPlace P.place (Sum.map ((g : G) • ·) ((g : G) • ·) a.1)} = _
    rw [P.childPlace_smul, hsmulset]
  have hcases : ∀ a, (∃ y, pl a = {y}) ∨ ∃ y ∈ π ⁻¹' (m'.restrict U).sides,
      pl a = connectedComponentIn (π ⁻¹' (m'.restrict U).sides) y := fun a =>
    c.child_place_cases hX hp w₀ hπq (P.mem_vertexSet hσS (v := v) a) (P.childPlace_cases hX a.1)
  have hdisjW : ∀ a b : 𝒯.Child v, a ≠ b →
      Disjoint (st.childPlace P.place a.1) (st.childPlace P.place b.1) := by
    intro a b hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · refine st.disjoint_place _ _ fun h => hne' (congrArg Sum.inl ?_)
      exact Subtype.ext (Prod.ext (ha.trans hb'.symm) h)
    · exact P.disjoint_place (.inl k) n' (ha.trans hb'.symm) hne'
    · exact (P.disjoint_place (.inl k') n (hb'.trans ha.symm) hne'.symm).symm
    · exact P.disjoint_place (.inr n) n' (ha.trans hb'.symm) hne'
  have hdisj : ∀ a b, a ≠ b → Disjoint (pl a) (pl b) := fun a b h =>
    (hdisjW a b h).preimage fun y : c.LiftedPiece hp w₀ v => y.1.1.2
  have hpoint : ∀ a : 𝒯.Child v, (∃ w, st.childPlace P.place a.1 = {w}) → ∃ y, pl a = {y} := by
    rintro a ⟨w, hw⟩
    obtain ⟨z, hz, hzv⟩ := P.mem_vertexSet hσS a
    obtain rfl : z = w := hw.subset hz
    refine ⟨e.symm ⟨z, hzv⟩, ext fun y => ⟨fun hy => hinj ((hw.subset hy).trans (hsym z hzv).symm),
      ?_⟩⟩
    rintro rfl
    show (e.symm ⟨z, hzv⟩).1.1.2 ∈ st.childPlace P.place a.1
    rwa [hsym z hzv]
  -- arcs
  have hlift : ∀ (L A B : Set W), L ⊆ c.C.region hp w₀ v →
      (∃ f : unitInterval → W, Continuous f ∧ Function.Injective f ∧ range f = L ∧
        f ⁻¹' A = {0} ∧ f ⁻¹' B = {1}) →
      ∃ f : unitInterval → c.LiftedPiece hp w₀ v, Continuous f ∧ Function.Injective f ∧
        range f = {y | y.1.1.2 ∈ L} ∧ f ⁻¹' {y | y.1.1.2 ∈ A} = {0} ∧
          f ⁻¹' {y | y.1.1.2 ∈ B} = {1} := by
    rintro L A B hL ⟨f, hf, hi, hr, h0, h1⟩
    have hfr : ∀ t, f t ∈ c.C.region hp w₀ v := fun t => hL (hr ▸ mem_range_self t)
    have hg : ∀ t, (e.symm ⟨f t, hfr t⟩).1.1.2 = f t := fun t => hsym _ _
    refine ⟨fun t => e.symm ⟨f t, hfr t⟩, e.symm.continuous.comp (hf.subtype_mk hfr),
      fun s t hst => hi ?_, ext fun y => ⟨?_, fun hy => ?_⟩, ?_, ?_⟩
    · exact (hg s).symm.trans
        ((congrArg (fun y : c.LiftedPiece hp w₀ v => y.1.1.2) hst).trans (hg t))
    · rintro ⟨t, rfl⟩
      show (e.symm ⟨f t, hfr t⟩).1.1.2 ∈ L
      rw [hg, ← hr]
      exact mem_range_self t
    · obtain ⟨t, ht⟩ : y.1.1.2 ∈ range f := hr.symm ▸ hy
      exact ⟨t, hinj ((hg t).trans ht)⟩
    · ext t
      rw [mem_preimage, mem_ofPred_eq, hg, ← h0, mem_preimage]
    · ext t
      rw [mem_preimage, mem_ofPred_eq, hg, ← h1, mem_preimage]
  have harc : ∀ a b : 𝒯.Child v, (𝒯.childGraph v).Adj a b →
      ∃ f : unitInterval → c.LiftedPiece hp w₀ v, Continuous f ∧ Function.Injective f ∧
        range f = ln a b ∧ f ⁻¹' pl a = {0} ∧ f ⁻¹' pl b = {1} := by
    intro a b h
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · obtain ⟨-, hD⟩ := S.newFaces.childAdj_inl_inl.1 h
      exact hlift _ _ _ (st.link_subset_region hsv c hp hb w₀ hloc hD (hkept ha) (hkept hb'))
        (st.link_arc _ _ hD)
    · refine hlift _ _ _ ?_ (P.link_arc (.inl k) n' h)
      exact fun z hz => (congrArg (c.C.region hp w₀) hb').subset ((P.link_subset _ _ h hz).2)
    · have hreg : P.link (.inl k') (.inr n) ⊆ c.C.region hp w₀ v := fun z hz =>
        (congrArg (c.C.region hp w₀) ha).subset ((P.link_subset _ _ h.symm hz).2)
      obtain ⟨f, hf, hi, hr, h0, h1⟩ := hlift _ _ _ hreg (P.link_arc (.inl k') n h.symm)
      refine ⟨f ∘ unitInterval.symm, hf.comp unitInterval.continuous_symm,
        hi.comp unitInterval.symm_bijective.injective, ?_, ?_, ?_⟩
      · rw [range_comp, unitInterval.symm_bijective.surjective.range_eq, image_univ, hr]
        show _ = {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ P.link (.inr n) (.inl k')}
        rw [P.link_comm]
      · rw [preimage_comp, show f ⁻¹' pl ⟨.inr n, ha⟩ = {1} from h1]
        ext t
        simp
      · rw [preimage_comp, show f ⁻¹' pl ⟨.inl k', hb'⟩ = {0} from h0]
        ext t
        simp
    · refine hlift _ _ _ ?_ (P.link_arc (.inr n) n' h)
      exact fun z hz => (congrArg (c.C.region hp w₀) hb').subset ((P.link_subset _ _ h hz).2)
  have hlnsub : ∀ a b : 𝒯.Child v, (𝒯.childGraph v).Adj a b →
      ln a b ⊆ π ⁻¹' (m'.restrict U).patterned := by
    intro a b h
    rw [c.preimage_restrict_patterned hX hp w₀ hπq hU]
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · obtain ⟨-, hD⟩ := S.newFaces.childAdj_inl_inl.1 h
      exact fun y hy => .inl (st.link_subset _ _ hD hy)
    · exact fun y hy => .inr (P.link_subset (.inl k) n' h hy).1
    · refine fun y hy => .inr (P.link_subset (.inl k') n h.symm ?_).1
      rw [P.link_comm]
      exact hy
    · exact fun y hy => .inr (P.link_subset (.inr n) n' h hy).1
  have hltr : ∀ a b : 𝒯.Child v, (𝒯.childGraph v).Adj a b →
      (ln a b ⊆ {y | y.1.1.1 ∈ m'.traces} ∨
        ln a b ∩ {y | y.1.1.1 ∈ m'.traces} ⊆ pl a ∪ pl b) ∧
      ((∃ y ∈ pl a, y.1.1.1 ∈ m'.traces) → (∃ y ∈ pl b, y.1.1.1 ∈ m'.traces) →
        ln a b ⊆ {y | y.1.1.1 ∈ m'.traces}) ∧
      ln a b ∩ {y | y.1.1.1 ∈ m'.traces ∧ y.1.1.1 ∈ m'.vertices} ⊆ pl a ∪ pl b := by
    intro a b h
    have new : ∀ (a : σ.Kept ⊕ S.New) (n : S.New) (ha : S.vertexAt a = v)
        (hn : (S.newEdge n).1 = v), S.newFaces.childAdj.Adj a (.inr n) →
        let la : Set (c.LiftedPiece hp w₀ v) := {y | y.1.1.2 ∈ P.link a (.inr n)}
        let A := pl ⟨a, ha⟩
        let B := pl ⟨.inr n, hn⟩
        (la ⊆ {y | y.1.1.1 ∈ m'.traces} ∨ la ∩ {y | y.1.1.1 ∈ m'.traces} ⊆ A ∪ B) ∧
        ((∃ y ∈ A, y.1.1.1 ∈ m'.traces) → (∃ y ∈ B, y.1.1.1 ∈ m'.traces) →
          la ⊆ {y | y.1.1.1 ∈ m'.traces}) ∧
        la ∩ {y | y.1.1.1 ∈ m'.traces ∧ y.1.1.1 ∈ m'.vertices} ⊆ A ∪ B :=
      fun a n _ hn h => ⟨P.link_trace a n h v hn,
        fun ⟨y, hy⟩ ⟨z, hz⟩ => P.link_trace_full a n h v hn ⟨y, hy⟩ ⟨z, hz⟩,
        P.link_vertices a n h v hn⟩
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · obtain ⟨-, hD⟩ := S.newFaces.childAdj_inl_inl.1 h
      exact ⟨c.child_link_trace hb hsv hp w₀ hX st hD (hkept ha) (hkept hb'),
        fun ⟨y, hy⟩ ⟨z, hz⟩ =>
          c.child_link_trace_full hb hsv hp w₀ hX st hD (hkept ha) (hkept hb') ⟨y, hy⟩ ⟨z, hz⟩,
        c.child_link_vertices hb hsv hp w₀ st hD⟩
    · exact new (.inl k) n' ha hb' h
    · obtain ⟨h₁, h₂, h₃⟩ := new (.inl k') n hb' ha h.symm
      have hcomm : ln ⟨.inr n, ha⟩ ⟨.inl k', hb'⟩ =
          {y | y.1.1.2 ∈ P.link (.inl k') (.inr n)} := by
        show {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ P.link (.inr n) (.inl k')} = _
        rw [P.link_comm]
      rw [hcomm, union_comm]
      exact ⟨h₁, fun hA hB => h₂ hB hA, h₃⟩
    · exact new (.inr n) n' ha hb' h
  -- lifted new sides
  have hnewside : ∀ y : c.LiftedPiece hp w₀ v, p y.1.1.2 ∈ c.newSides →
      ∃ a : 𝒯.Child v, pl a =
        {z | z.1.1.2 ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) y.1.1.2} := by
    intro y hy
    obtain ⟨n, hn, hpn⟩ := P.exists_side v _ ⟨hy, c.mem_region hp w₀ hX y⟩
    refine ⟨⟨.inr n, hn⟩, ?_⟩
    show {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ P.place n} = _
    rw [hpn]
  have hkeptface : ∀ {u}, v ∈ c.C.vertexSet hp w₀ (st.place u) →
      ∃ a : 𝒯.Child v, pl a = {y | y.1.1.2 ∈ st.place u} :=
    fun {u} hu => ⟨⟨.inl ⟨(v, u), (hσS u v).2 hu⟩, rfl⟩, rfl⟩
  -- the kept faces among the child faces
  let f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g 𝒯.childGraph v :=
    { toFun := fun u => ⟨.inl ⟨(v, u.1), (hσS u.1 v).2 u.2⟩, rfl⟩
      inj' := fun u u' h => Subtype.ext (congrArg (fun k : σ.Kept => k.1.2)
        (Sum.inl_injective (congrArg Subtype.val h)))
      map_rel_iff' := S.newFaces.childAdj_inl_inl.trans (and_iff_right rfl) }
  have hf : ∀ a : 𝒯.Child v, ¬ a.1.isRight → ∃ u, f u = a := by
    rintro ⟨k | n, ha⟩ h
    · exact ⟨⟨k.1.2, hkept ha⟩,
        Subtype.ext (congrArg Sum.inl (Subtype.ext (Prod.ext ha.symm rfl)))⟩
    · exact absurd rfl h
  have hside : ∀ a b : 𝒯.Child v, ∀ w,
      st.childPlace P.place a.1 ∪ st.childPlace P.place b.1 ⊆
        p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w →
      ∃ y, pl a ∪ pl b ⊆ π ⁻¹' (m'.restrict U).sides ∩
        connectedComponentIn (π ⁻¹' (m'.restrict U).cusp) y := by
    intro a b w h
    obtain ⟨z, hz, hzv⟩ := P.mem_vertexSet hσS a
    have hzw := (h (.inl hz)).2
    refine ⟨e.symm ⟨z, hzv⟩, fun y hy => ?_⟩
    have hy' : y.1.1.2 ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ connectedComponentIn (p ⁻¹' m.cusp) w :=
      h (hy.elim Or.inl Or.inr)
    rw [c.preimage_restrict_sides hp w₀ hπq, c.connectedComponentIn_child_cusp hp w₀ hX hπq
      (y := e.symm ⟨z, hzv⟩) (by rw [hsym]; exact connectedComponentIn_subset (p ⁻¹' m.cusp) w hzw), hsym,
      ← connectedComponentIn_eq hzw]
    exact hy'
  have hreg : regions π (𝒯.childGraph v) pl ln =
      regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v) pl ln := by
    unfold regions
    rw [boundary_subtype_of_isOpen hU, hpre]
    rfl
  refine ⟨
    { deck := deck'
      place := pl
      link := ln
      sign := 𝒯.childSign v
      isSurfacePattern := hS.isSurfacePattern 𝒯 rfl v
      sign_oriented := ?_
      sign_smul := fun g a b d hab hbd hda => 𝒯.sign_smul (g : G) hab hbd hda
      sides_traces := fun x hx => c.sides_inter_traces_subset hsv hx
      torsionFree := fun g k hk h => Subtype.ext (st.torsionFree g k hk
        (by simpa using congrArg Subtype.val h))
      peripheral := c.child_peripheral hX hp w₀ st hsmul hπq deck' hdeck
      place_smul := hplace
      place_cases := hcases
      place_subset := fun a => c.child_place_subset hX hp w₀ hπq hU (P.childPlace_subset a.1)
      disjoint_place := hdisj
      adj_point := ?_
      adj_vertices := ?_
      malnormal := fun g hg y hy z hz => c.child_malnormal hp w₀ hX hπq st deck' hdeck hg hy hz
      fixed_le_two := fun g hg a b d => c.child_fixed_le_two hX hp w₀ st hsmul hπq deck' hdeck pl
        hplace hcases hdisj hg a b d
      exists_side := ?_
      link_smul := fun g a b => ?_
      link_comm := fun a b => ?_
      link_arc := harc
      disjoint_link_place := ?_
      disjoint_link := ?_
      link_subset := hlnsub
      link_trace := fun a b h => ?_
      link_trace_full := fun a b h => ?_
      link_vertices := fun a b h => ?_
      vertices_cover := ?_
      trace_cover := ?_
      reachable := ?_
      spare := ?_
      square_cases := ?_
      region_cases := ?_
      cell_region := ?_ }, rfl, rfl, fun _ => rfl⟩
  · -- sign_oriented
    obtain ⟨τ, hτ, hleft⟩ := hor
    refine ⟨τ, hτ, fun u u' b s r hc hs hu hu' hb₁ hr hcell htr => ?_⟩
    obtain ⟨g, γ, hg, hgi, hgr, hg0, hg1, hγ, hγ0, hγr, hiff⟩ := hleft u u' b s r hc hs hu hu'
      hb₁ (hreg.le hr) hcell (htr.trans (hpre m'.traces).le)
    refine ⟨g, γ, hg, hgi, hgr, hg0, hg1, hγ, hγ0, fun t ht => ⟨(hγr t ht).1, fun h =>
      (hγr t ht).2 ((hpre m'.traces).le h)⟩, hiff.trans ?_⟩
    show _ ↔ ((Subtype.val ∘ π ∘ g, Subtype.val ∘ π ∘ γ)) ∈ m'.left
    simp only [Function.comp_def, hπq]
  · -- adj_point
    intro a b h
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · exact (st.adj_point _ _ (S.newFaces.childAdj_inl_inl.1 h).2).imp
        (fun hw => hpoint ⟨.inl k, ha⟩ hw) fun hw => hpoint ⟨.inl k', hb'⟩ hw
    · exact (P.adj_point (.inl k) n' h).imp (hpoint ⟨.inl k, ha⟩) (hpoint ⟨.inr n', hb'⟩)
    · exact (P.adj_point (.inl k') n h.symm).symm.imp (hpoint ⟨.inr n, ha⟩) (hpoint ⟨.inl k', hb'⟩)
    · exact (P.adj_point (.inr n) n' h).imp (hpoint ⟨.inr n, ha⟩) (hpoint ⟨.inr n', hb'⟩)
  · -- adj_vertices
    intro a b h
    show Disjoint (pl a) (π ⁻¹' (Subtype.val ⁻¹' m'.vertices)) ∨
      Disjoint (pl b) (π ⁻¹' (Subtype.val ⁻¹' m'.vertices))
    rw [hpre]
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · exact c.child_adj_vertices hb hsv hp w₀ st (S.newFaces.childAdj_inl_inl.1 h).2
    · exact P.adj_vertices (.inl k) n' h v hb'
    · exact (P.adj_vertices (.inl k') n h.symm v ha).symm
    · exact P.adj_vertices (.inr n) n' h v hb'
  · -- exists_side
    intro y hy
    rcases c.child_exists_side hX hp w₀ hπq st hy with ⟨u, hu, hcc⟩ | ⟨hn, hcc⟩
    · obtain ⟨a, ha⟩ := hkeptface hu
      exact ⟨a, ha.trans hcc.symm⟩
    · obtain ⟨a, ha⟩ := hnewside y hn
      exact ⟨a, ha.trans hcc.symm⟩
  · -- link_smul
    show {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink P.link
      (Sum.map ((g : G) • ·) ((g : G) • ·) a.1) (Sum.map ((g : G) • ·) ((g : G) • ·) b.1)} = _
    rw [P.childLink_smul, hsmulset]
  · -- link_comm
    show {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink P.link a.1 b.1} = _
    rw [P.childLink_comm]
  · -- disjoint_link_place
    intro a b d h
    suffices key : Disjoint (st.childLink P.link a.1 b.1 \
        (st.childPlace P.place a.1 ∪ st.childPlace P.place b.1)) (st.childPlace P.place d.1) from
      key.preimage fun y : c.LiftedPiece hp w₀ v => y.1.1.2
    by_cases hr : a.1.isRight ∨ b.1.isRight ∨ d.1.isRight
    · exact P.disjoint_link_place a.1 b.1 d.1 h (d.2.trans a.2.symm) hr
    · simp only [not_or] at hr
      obtain ⟨u, rfl⟩ := hf a hr.1
      obtain ⟨u', rfl⟩ := hf b hr.2.1
      obtain ⟨u'', rfl⟩ := hf d hr.2.2
      exact st.disjoint_link_place _ _ _ (f.map_adj_iff.1 h)
  · -- disjoint_link
    intro a b a' b' h h' hne
    have hne' : s(a.1, b.1) ≠ s(a'.1, b'.1) := fun e =>
      hne (Sym2.map.injective Subtype.val_injective e)
    suffices key : Disjoint (st.childLink P.link a.1 b.1 \
          (st.childPlace P.place a.1 ∪ st.childPlace P.place b.1))
        (st.childLink P.link a'.1 b'.1 \
          (st.childPlace P.place a'.1 ∪ st.childPlace P.place b'.1)) from
      key.preimage fun y : c.LiftedPiece hp w₀ v => y.1.1.2
    by_cases hr : a.1.isRight ∨ b.1.isRight ∨ a'.1.isRight ∨ b'.1.isRight
    · exact P.disjoint_link a.1 b.1 a'.1 b'.1 h h' (a.2.trans a'.2.symm) hne' hr
    · simp only [not_or] at hr
      obtain ⟨u, rfl⟩ := hf a hr.1
      obtain ⟨u', rfl⟩ := hf b hr.2.1
      obtain ⟨w, rfl⟩ := hf a' hr.2.2.1
      obtain ⟨w', rfl⟩ := hf b' hr.2.2.2
      refine st.disjoint_link _ _ _ _ (f.map_adj_iff.1 h) (f.map_adj_iff.1 h') fun e => hne ?_
      have e' : s(u, u') = s(w, w') := Sym2.map.injective Subtype.val_injective e
      simpa using congrArg (Sym2.map f) e'
  · exact (hpre m'.traces).symm ▸ (hltr a b h).1
  · intro hA hB
    refine (hpre m'.traces).symm ▸ (hltr a b h).2.1 ?_ ?_
    · obtain ⟨y, hy, hyt⟩ := hA
      exact ⟨y, hy, (hpre m'.traces).le hyt⟩
    · obtain ⟨y, hy, hyt⟩ := hB
      exact ⟨y, hy, (hpre m'.traces).le hyt⟩
  · rintro hsub y ⟨hy, hyv⟩
    exact (hltr a b h).2.2 ⟨hy, (hpre m'.traces).le (hsub hy), (hpre m'.vertices).le hyv⟩
  · -- vertices_cover
    intro y hy
    rcases c.child_vertices_cases hp w₀ st hπq hX hU hy with ⟨u, hyu, hu⟩ | hn | hs
    · obtain ⟨a, ha⟩ := hkeptface hu
      exact mem_iUnion.2 ⟨a, ha.symm ▸ hyu⟩
    · obtain ⟨a, ha⟩ := hnewside y hn
      exact mem_iUnion.2 ⟨a, ha.symm ▸ mem_connectedComponentIn (F := p ⁻¹' _) (Or.inr hn)⟩
    · obtain ⟨n, hn, hyn⟩ := P.vertices_cover v y ((hpre m'.vertices).le hy.1) hs
      exact mem_iUnion.2 ⟨⟨.inr n, hn⟩, hyn⟩
  · -- trace_cover
    intro y hy
    have hyt : y.1.1.1 ∈ m'.traces := (hpre m'.traces).le hy.1
    rcases c.child_traces_cases hp w₀ st hπq hX hU hy with
      ⟨u, hyu, hu⟩ | ⟨u, u', hD, htr, hyl, -, hu, hu'⟩ | hn | hs
    · obtain ⟨a, ha⟩ := hkeptface hu
      exact .inl ⟨a, ha.symm ▸ hyu⟩
    · by_cases hyp : y.1.1.2 ∈ st.place u ∪ st.place u'
      · rcases hyp with hyp | hyp
        · obtain ⟨a, ha⟩ := hkeptface hu
          exact .inl ⟨a, ha.symm ▸ hyp⟩
        · obtain ⟨a, ha⟩ := hkeptface hu'
          exact .inl ⟨a, ha.symm ▸ hyp⟩
      have hS' := (st.link_side c hp hb hD).resolve_left fun hS' =>
        hyp (c.child_link_inter_traces hb hsv hp w₀ st hD hS' htr ⟨hyl, hyt⟩)
      refine .inr ⟨f ⟨u, hu⟩, f ⟨u', hu'⟩, f.map_adj_iff.2 hD, ?_, hyl⟩
      exact (hpre m'.traces).symm ▸ c.child_link_subset_traces hb hsv hp w₀ hX st hD hu hu' htr hS'
    · obtain ⟨a, ha⟩ := hnewside y hn
      exact .inl ⟨a, ha.symm ▸ mem_connectedComponentIn (F := p ⁻¹' _) (Or.inr hn)⟩
    · rcases P.trace_cover v y hyt hs with ⟨n, hn, hyn⟩ | ⟨a, n, h, hn, hsub, hyl⟩
      · exact .inl ⟨⟨.inr n, hn⟩, hyn⟩
      have ha : S.vertexAt a = v := (𝒯.adj'_vertex h).trans hn
      have heq : st.childLink P.link a (.inr n) = P.link a (.inr n) := by cases a <;> rfl
      refine .inr ⟨⟨a, ha⟩, ⟨.inr n, hn⟩, h, ?_, ?_⟩
      · show {z : c.LiftedPiece hp w₀ v | z.1.1.2 ∈ st.childLink P.link a (.inr n)} ⊆
          π ⁻¹' (Subtype.val ⁻¹' m'.traces)
        rw [hpre, heq]
        exact hsub
      · show y.1.1.2 ∈ st.childLink P.link a (.inr n)
        rwa [heq]
  · -- reachable
    intro a b y hy y' hy' h
    refine 𝒯.reachable_childGraph (c.child_reachable hp w₀ st hσS hσT S.newFaces hπq hX hU
      (fun d => {z | z.1.1.2 ∈ st.childPlace P.place d}) (fun k _ z hz => hz)
      (fun n _ z hz => ?_) a.2 b.2 hy hy' h)
    obtain ⟨e', he', hn⟩ := P.place_subset n
    exact ⟨e', he' hz, hn⟩
  · -- spare
    intro y hy
    refine c.child_spare hp w₀ hb st hX hπq f (fun u => rfl) hU (fun y' hy' hsub => ?_) hy
    rw [hpt] at hy' hsub ⊢
    exact P.spare v y' hy'.1 hy'.2 hsub
  · -- square_cases
    intro a b d d' hsq
    by_cases hr : a.1.isRight ∨ b.1.isRight ∨ d.1.isRight ∨ d'.1.isRight
    · rcases P.square_cases v a b d d' hsq hr with ⟨y, hy⟩ | ⟨w, hw⟩
      · rw [hpt]
        exact .inl ⟨y, hy⟩
      · have off : ∀ a b : 𝒯.Child v, Disjoint {z : c.LiftedPiece hp w₀ v |
              z.1.1.2 ∈ st.childPlace P.place a.1 ∪ st.childPlace P.place b.1}
              {z | z.1.1.1 ∈ m'.traces} →
            Disjoint (pl a ∪ pl b) (π ⁻¹' (m'.restrict U).traces) := fun a b h => by
          show Disjoint _ (π ⁻¹' (Subtype.val ⁻¹' m'.traces))
          rw [hpre]
          exact h
        rcases hw with ⟨hw, ho⟩ | ⟨hw, ho⟩
        · obtain ⟨y, hy⟩ := hside a d w hw
          exact .inr ⟨y, .inl ⟨hy, off b d' ho⟩⟩
        · obtain ⟨y, hy⟩ := hside b d' w hw
          exact .inr ⟨y, .inr ⟨hy, off a d ho⟩⟩
    · simp only [not_or] at hr
      obtain ⟨u, rfl⟩ := hf a hr.1
      obtain ⟨u₁, rfl⟩ := hf b hr.2.1
      obtain ⟨u₂, rfl⟩ := hf d hr.2.2.1
      obtain ⟨u₃, rfl⟩ := hf d' hr.2.2.2
      exact c.child_square_cases hp w₀ hb st hX hπq f (fun u => rfl) hU u u₁ u₂ u₃ hsq
  · -- region_cases
    intro R hR
    rw [hreg] at hR
    refine (P.region_cases v R hR).imp id fun ⟨y, hy, hyc, hRy⟩ => ?_
    show ∃ y ∈ π ⁻¹' (Subtype.val ⁻¹' m'.cusp),
      ¬ IsCompact (connectedComponentIn (π ⁻¹' (Subtype.val ⁻¹' m'.cusp)) y) ∧
        R = connectedComponentIn (π ⁻¹' (Subtype.val ⁻¹' m'.cusp)) y \
          web (𝒯.childGraph v) pl ln univ
    rw [hpre]
    exact ⟨y, hy, hyc, hRy⟩
  · -- cell_region
    intro s hs
    rw [hreg]
    exact P.cell_region v s hs

end Cut

end Manifold3.Pattern

end
