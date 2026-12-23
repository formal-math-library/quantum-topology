/-
The cusps of the children of a cut stage.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Strips
import Canon.Lemmas.Manifold3.Pattern.Step.Cuspidal

/-!
# Cusps of the children of a cut stage

A nontrivial element that fixes a vertex and preserves a lifted cusp component either preserves
two sides of the child at the vertex, which bound the component there, or the component lies in
the piece, without sides, and its whole stabiliser fixes the vertex.  So
tori and the elements that fix faces of the parent fix two faces of the child, or lie in it, and a
nontrivial element preserves at most two sides of a child.  Together with the ideal vertices this
says that the tori of the parent come from cusps of the children.

## Main results

* `Manifold3.Pattern.Cut.two_sides_or_untouched`: the alternative.
* `Manifold3.Pattern.Cut.two_sides_of_fixed_face`: fixed faces give two sides.
* `Manifold3.Pattern.Cut.eq_or_eq_of_preserved_sides`: at most two preserved sides.
* `Manifold3.Pattern.Cut.fixesPair_of_two_sides`: two sides give two fixed faces of the child.
* `Manifold3.Pattern.Cut.cuspidal`: the condition on tori for a cut stage.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Cut

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] (c : Cut m m') (hX : IsTopologicalManifold 3 X)
  (hp : IsUniversalCover p) (w₀ : W) (st : Stage m p G D)
  [MulAction G (Piece (p w₀) c.C.surfaceᶜ)]
  (hsmul : ∀ g (v : Piece (p w₀) c.C.surfaceᶜ), g • v = hp.deckLoop w₀ (st.deck g) • v)

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] in
/-- The new sides lie in the cusp part. -/
theorem sides_union_newSides_subset : m.sides ∪ c.newSides ⊆ m.cusp :=
  union_subset c.sides_subset fun _ h => h.1.2

include hX hsmul in
/-- **Two sides or untouched.**  If a nontrivial element fixes a vertex and preserves a lifted
cusp component, it preserves two lifted sides of the child there, or the component lies in the
region without sides and its stabiliser fixes the vertex. -/
theorem two_sides_or_untouched [CompactSpace X'] {g : G} (hg : g ≠ 1) {v : Piece (p w₀) c.C.surfaceᶜ}
    (hv : g • v = v) {w : W} (hw : w ∈ p ⁻¹' m.cusp)
    (hP : st.deck g • connectedComponentIn (p ⁻¹' m.cusp) w =
      connectedComponentIn (p ⁻¹' m.cusp) w) :
    (∃ a ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
      ∃ b ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
        connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ≠
          connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b ∧
        st.deck g • a ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ∧
        st.deck g • b ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b) ∨
      connectedComponentIn (p ⁻¹' m.cusp) w ⊆ c.C.region hp w₀ v ∧
        Disjoint (connectedComponentIn (p ⁻¹' m.cusp) w) (p ⁻¹' (m.sides ∪ c.newSides)) ∧
        ∀ g' : G, st.deck g' • connectedComponentIn (p ⁻¹' m.cusp) w =
          connectedComponentIn (p ⁻¹' m.cusp) w → g' • v = v := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  set P := connectedComponentIn (p ⁻¹' m.cusp) w with hPdef
  by_cases hne : (P ∩ c.C.region hp w₀ v ∩ p ⁻¹' (m.sides ∪ c.newSides)).Nonempty
  · obtain ⟨a, ⟨haP, haR⟩, haS⟩ := hne
    have hPa : connectedComponentIn (p ⁻¹' m.cusp) a = P := (connectedComponentIn_eq haP).symm
    obtain ⟨b, hb, -, hne, ha', hb', -⟩ := c.exists_strip hp w₀ hX
      (δ := st.deck g) (fun e => hg (st.deck.map_eq_one_iff.1 e)) (hsmul g v ▸ hv) ⟨haS, haR⟩
      (by rw [hPa, hP])
    exact .inl ⟨a, ⟨haS, haR⟩, b, hb, hne.symm, ha', hb'⟩
  · have hreach := c.inter_region_nonempty hp w₀ hloc
      (δ := st.deck g) (fun e => hg (st.deck.map_eq_one_iff.1 e)) hw hP (hsmul g v ▸ hv)
    obtain ⟨hsub, hstab⟩ :=
      (c.side_or_subset_region hp w₀ hloc hX hreach).resolve_left hne
    refine .inr ⟨hsub, disjoint_left.2 fun y hy hyS => hne ⟨y, ⟨hy, hsub hy⟩, hyS⟩,
      fun g' hg' => ?_⟩
    rw [hsmul]
    exact hstab _ hg'

include hX hsmul in
/-- **A fixed face gives two sides**: a nontrivial element that fixes a vertex and a face of the
parent preserves two lifted sides of the child there. -/
theorem two_sides_of_fixed_face [CompactSpace X'] {g : G} (hg : g ≠ 1) {v : Piece (p w₀) c.C.surfaceᶜ}
    (hv : g • v = v) {u : F} (hu : g • u = u) :
    ∃ a ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
      ∃ b ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
        connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ≠
          connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b ∧
        st.deck g • a ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ∧
        st.deck g • b ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b := by
  obtain ⟨w, hw, -, hwP⟩ := st.exists_side_of_smul_face hp c.sides_subset hg hu
  refine (c.two_sides_or_untouched hX hp w₀ st hsmul hg hv
    (c.sides_subset hw) hwP).resolve_right fun h => ?_
  exact disjoint_left.1 h.2.1
    (mem_connectedComponentIn (F := p ⁻¹' m.cusp) (c.sides_subset hw)) (Or.inl hw)

include hX hsmul in
/-- **At most two sides.**  Of three lifted sides of a child preserved by one nontrivial element
two are equal. -/
theorem eq_or_eq_of_preserved_sides [CompactSpace X'] {g : G} (hg : g ≠ 1) {v : Piece (p w₀) c.C.surfaceᶜ}
    (hv : g • v = v) (x : Fin 3 → W)
    (hx : ∀ i, x i ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v)
    (hgx : ∀ i, st.deck g • x i ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) (x i)) :
    ∃ i j, i ≠ j ∧ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) (x i) =
      connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) (x j) := by
  have hsub : ∀ i, connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) (x i) ⊆
      connectedComponentIn (p ⁻¹' m.cusp) (x i) :=
    fun i => connectedComponentIn_mono _ (preimage_mono c.sides_union_newSides_subset)
  have hc : ∀ i, x i ∈ p ⁻¹' m.cusp := fun i => c.sides_union_newSides_subset (hx i).1
  have hpres : ∀ i, st.deck g • connectedComponentIn (p ⁻¹' m.cusp) (x i) =
      connectedComponentIn (p ⁻¹' m.cusp) (x i) := fun i => by
    rw [deckTransformations.smul_connectedComponentIn (A := m.cusp) _ (hc i)]
    exact (connectedComponentIn_eq (hsub i (hgx i))).symm
  have hsame : ∀ i, x i ∈ connectedComponentIn (p ⁻¹' m.cusp) (x 0) := fun i => by
    rw [st.malnormal g hg _ (hc 0) _ (hc i) (hpres 0) (hpres i)]
    exact mem_connectedComponentIn (hc i)
  obtain ⟨b, -, -, -, -, -, hall⟩ := c.exists_strip hp w₀ hX (δ := st.deck g)
    (fun e => hg (st.deck.map_eq_one_iff.1 e)) (hsmul g v ▸ hv) (hx 0) (hpres 0)
  rcases hall (x 1) ⟨⟨hsame 1, (hx 1).2⟩, (hx 1).1⟩ with h₁ | h₁
  · exact ⟨1, 0, by decide, h₁⟩
  rcases hall (x 2) ⟨⟨hsame 2, (hx 2).2⟩, (hx 2).1⟩ with h₂ | h₂
  · exact ⟨2, 0, by decide, h₂⟩
  · exact ⟨1, 2, by decide, h₁.trans h₂.symm⟩

variable {K N : Type} [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D st.sign (Piece (p w₀) c.C.surfaceᶜ) K N)

include hX in
/-- **Two sides give two fixed faces** of a child stage over the lifted piece. -/
theorem fixesPair_of_two_sides [CompactSpace X] [T2Space X'] [CompactSpace X']
    {v : Piece (p w₀) c.C.surfaceᶜ} {U : Set X'}
    {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥U} (hπ : IsUniversalCover π)
    (hπq : ∀ y, (π y : X') = y.1.1.1)
    (st' : Stage (m'.restrict U) π (MulAction.stabilizer G v) (𝒯.childGraph v))
    (hdeck : ∀ (g : MulAction.stabilizer G v)
      (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})),
      (st'.deck g • y).1.1.2 = st.deck (g : G) • y.1.1.2)
    {g : G} (hg : g ≠ 1) (hv : g • v = v) {a b : W}
    (ha : a ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v)
    (hb : b ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v)
    (hab : connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ≠
      connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b)
    (hga : st.deck g • a ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a)
    (hgb : st.deck g • b ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b) :
    𝒯.FixesPair v g := by
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold
    (IsSplitting.exists_nhds_loops_null hX) v with he
  have hval : ∀ w (hw : w ∈ c.C.region hp w₀ v), (e.symm ⟨w, hw⟩).1.1.2 = w :=
    fun w hw => congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
  have hmem : ∀ w (hw : w ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v),
      e.symm ⟨w, hw.2⟩ ∈ π ⁻¹' (m'.restrict U).sides := fun w hw => by
    rw [c.preimage_restrict_sides hp w₀ hπq]
    show p (e.symm ⟨w, hw.2⟩).1.1.2 ∈ m.sides ∪ c.newSides
    rw [hval]
    exact hw.1
  have hcomp : ∀ w (hw : w ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v),
      connectedComponentIn (π ⁻¹' (m'.restrict U).sides) (e.symm ⟨w, hw.2⟩) =
        {u | u.1.1.2 ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w} := fun w hw => by
    rw [c.connectedComponentIn_child_sides hX hp w₀ hπq (hmem w hw), hval]
  set g' : MulAction.stabilizer G v := ⟨g, hv⟩
  have hfix : ∀ w (hw : w ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v),
      st.deck g • w ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w →
      st'.deck g' • e.symm ⟨w, hw.2⟩ ∈
        connectedComponentIn (π ⁻¹' (m'.restrict U).sides) (e.symm ⟨w, hw.2⟩) := fun w hw hgw => by
    rw [hcomp w hw]
    show (st'.deck g' • e.symm ⟨w, hw.2⟩).1.1.2 ∈
      connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w
    rw [hdeck, hval]
    exact hgw
  have hne : connectedComponentIn (π ⁻¹' (m'.restrict U).sides) (e.symm ⟨a, ha.2⟩) ≠
      connectedComponentIn (π ⁻¹' (m'.restrict U).sides) (e.symm ⟨b, hb.2⟩) := fun h => hab <| by
    have : e.symm ⟨b, hb.2⟩ ∈ connectedComponentIn (π ⁻¹' (m'.restrict U).sides)
        (e.symm ⟨a, ha.2⟩) := h ▸ mem_connectedComponentIn (hmem b hb)
    rw [hcomp a ha, mem_ofPred_eq, hval] at this
    exact connectedComponentIn_eq this
  obtain ⟨u, u', -, -, hne', hadj, hu, hu'⟩ := st'.exists_fixed_pair hπ
    (g := g') (fun h => hg (congrArg Subtype.val h)) (hmem a ha) (hmem b hb)
    hne (hfix a ha hga) (hfix b hb hgb)
  exact ⟨u, u', hne', hadj, congrArg Subtype.val hu, congrArg Subtype.val hu'⟩

include hX hp hsmul in
/-- **The tori of a cut stage come from cusps of the children**, when the children are stages over
the lifted pieces and the cusps at ideal vertices and crossed strips are seen in them. -/
theorem cuspidal [CompactSpace X] [T2Space X'] [CompactSpace X']
    (hD : CoxeterExtension.IsInvariant G D)
    (hchild : ∀ v : Piece (p w₀) c.C.surfaceᶜ, ∃ (U : Set X')
      (π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥U),
      IsUniversalCover π ∧ (∀ y, (π y : X') = y.1.1.1) ∧
        ∃ st' : Stage (m'.restrict U) π (MulAction.stabilizer G v) (𝒯.childGraph v),
          ∀ (g : MulAction.stabilizer G v)
            (y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})),
            (st'.deck g • y).1.1.2 = st.deck (g : G) • y.1.1.2)
    (hpair : ∀ (x : Piece (p w₀) c.C.surfaceᶜ) k k', 𝒯.kv k = x → 𝒯.kv k' = x →
      TreeOfPieces.HasCuspPair G D (𝒯.old k) (𝒯.old k') →
      (∃ g : G, g ≠ 1 ∧ g • x = x ∧ g • 𝒯.old k = 𝒯.old k ∧ g • 𝒯.old k' = 𝒯.old k') ∨
        ∃ (hk : 𝒯.kv k = x) (hk' : 𝒯.kv k' = x) (a b : 𝒯.Child x), a ≠ b ∧
          ¬(𝒯.childGraph x).Adj a b ∧ (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) a ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) b ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) a ∧
          (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) b)
    (f : Multiplicative (ℤ × ℤ) →* CoxeterExtension.Ext hD) (hf : Function.Injective f)
    (x : Piece (p w₀) c.C.surfaceᶜ) (h : CoxeterExtension.Ext hD) (h1 : h ≠ 1)
    (hmem : h ∈ f.range) (hx : h ∈ 𝒯.vertexGroup hD x) : 𝒯.IsCuspidal hD x h := by
  have hfix : ∀ (g : G) v, g ≠ 1 → g • v = v →
      (∃ a ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
        ∃ b ∈ p ⁻¹' (m.sides ∪ c.newSides) ∩ c.C.region hp w₀ v,
          connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ≠
            connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b ∧
          st.deck g • a ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) a ∧
          st.deck g • b ∈ connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) b) →
      𝒯.FixesPair v g := fun g v hg hv ⟨a, ha, b, hb, hab, hga, hgb⟩ => by
    obtain ⟨U, π, hπ, hπq, st', hdeck⟩ := hchild v
    exact c.fixesPair_of_two_sides hX hp w₀ st 𝒯 hπ hπq st' hdeck hg hv ha hb hab hga hgb
  refine 𝒯.cuspidal_of_cusps hD st.isSurfacePattern
    (fun φ hφ q u hu => st.eq_one_of_smul_face hp c.sides_subset φ hφ q u hu) st.fixed_le_two
    ?_ ?_ hpair f hf x h h1 hmem hx
  · intro φ hφ v q hq hqv
    have hg : φ q ≠ 1 := fun e => hq ((injective_iff_map_eq_one φ).1 hφ q e)
    obtain ⟨w, hw, -, hH⟩ := st.peripheral φ.range ⟨(MonoidHom.ofInjective hφ).symm⟩
    refine (c.two_sides_or_untouched hX hp w₀ st hsmul hg hqv hw (hH _ ⟨q, rfl⟩)).symm.imp
      (fun h r => h.2.2 _ (hH _ ⟨r, rfl⟩)) (hfix _ v hg hqv)
  · intro g v hg hv u u' _ _ hu _
    exact hfix g v hg hv (c.two_sides_of_fixed_face hX hp w₀ st hsmul hg hv hu)

end Manifold3.Pattern.Cut

end
