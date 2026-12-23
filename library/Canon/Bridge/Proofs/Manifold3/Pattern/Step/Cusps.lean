/-
The cusps of a stage under a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspPieces
import Canon.Bridge.Proofs.Manifold3.Lifted.StageSkeleton
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildPlace
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck
import Canon.Lemmas.Manifold3.CutAlongCover

/-!
# Cusps of a stage under a cut

In a stage a nontrivial element fixes a face only if the place of the face is a side, and then it
preserves the component of the cusp part about that side, so a free abelian subgroup of rank two
acts freely on the faces.  Two sides preserved by one element carry two faces that are not adjacent
and are fixed by it.

Under a cut, a lifted cusp component meets each closed region in one component, a nontrivial
element preserves at most one of these, and if it preserves a component and a vertex then the
component reaches the region.  A component that reaches a region either lies in it, and is then
preserved only by elements that fix the vertex, or has sides of the child there.

## Main results

* `Manifold3.Pattern.Stage.eq_one_of_smul_face`: tori act freely on the faces.
* `Manifold3.Pattern.Stage.exists_fixed_pair`: two preserved sides give two fixed faces.
* `Manifold3.Pattern.Cut.inter_region_nonempty`: a preserved component reaches the region.
* `Manifold3.Pattern.Cut.eq_of_preserved`: malnormality in a region.
* `Manifold3.Pattern.Cut.component_rim_subset`, `Manifold3.Pattern.Cut.mem_newSides_of_disjoint`: a rim piece missing sides and patterned part is
  a new side.
* `Manifold3.Pattern.Cut.side_or_subset_region`: sides in the region, or the component is in it.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

universe u v

/-- A deck transformation carries components over a set to components over it. -/
theorem Canon.deckTransformations.smul_connectedComponentIn {W : Type u} {X : Type v}
    [TopologicalSpace W] [TopologicalSpace X] {p : W → X} (δ : Canon.deckTransformations p)
    {A : Set X} {w : W} (hw : p w ∈ A) :
    δ • connectedComponentIn (p ⁻¹' A) w = connectedComponentIn (p ⁻¹' A) (δ • w) := by
  have hpre : δ.1 '' (p ⁻¹' A) = p ⁻¹' A := by
    rw [δ.1.image_eq_preimage_symm]
    ext y
    simp only [mem_preimage]
    rw [← δ.2, δ.1.apply_symm_apply]
  have h := δ.1.image_connectedComponentIn (show w ∈ p ⁻¹' A from hw)
  rw [hpre] at h
  exact h

namespace Manifold3.Pattern

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

/-- A nontrivial element that fixes a face preserves a component of the lifted sides, and with it
the component of the lifted cusp part about it. -/
theorem Stage.exists_side_of_smul_face (st : Stage m p G D) (hp : IsUniversalCover p)
    (hsides : m.sides ⊆ m.cusp) {g : G} (hg : g ≠ 1) {u : F} (hu : g • u = u) :
    ∃ w ∈ p ⁻¹' m.sides, st.place u = connectedComponentIn (p ⁻¹' m.sides) w ∧
      st.deck g • connectedComponentIn (p ⁻¹' m.cusp) w =
        connectedComponentIn (p ⁻¹' m.cusp) w := by
  have hfix : st.deck g • st.place u = st.place u := by rw [← st.place_smul, hu]
  rcases st.place_cases u with ⟨w, hw⟩ | ⟨w, hw, hu'⟩
  · rw [hw, smul_set_singleton, singleton_eq_singleton_iff] at hfix
    exact absurd
      (st.deck.injective ((TorusTheorem.eq_one_of_smul_eq hp hfix).trans (map_one _).symm)) hg
  refine ⟨w, hw, hu', ?_⟩
  rw [deckTransformations.smul_connectedComponentIn _ (hsides hw)]
  refine (connectedComponentIn_eq (connectedComponentIn_mono w (preimage_mono hsides) ?_)).symm
  rw [← hu', ← hfix, hu']
  exact smul_mem_smul_set (mem_connectedComponentIn hw)

/-- **Tori act freely on the faces.** -/
theorem Stage.eq_one_of_smul_face (st : Stage m p G D) (hp : IsUniversalCover p)
    (hsides : m.sides ⊆ m.cusp) (f : Multiplicative (ℤ × ℤ) →* G) (hf : Function.Injective f)
    (q : Multiplicative (ℤ × ℤ)) (u : F) (hq : f q • u = u) : q = 1 := by
  by_contra hne
  have hg : f q ≠ 1 := fun e => hne ((injective_iff_map_eq_one f).1 hf q e)
  obtain ⟨w, hw, -, hwP⟩ := st.exists_side_of_smul_face hp hsides hg hq
  obtain ⟨w', hw', hdisj, hH⟩ := st.peripheral f.range ⟨(MonoidHom.ofInjective hf).symm⟩
  have h := st.malnormal _ hg w (hsides hw) w' hw' hwP (hH _ ⟨q, rfl⟩)
  exact disjoint_left.1 hdisj
    (h ▸ mem_connectedComponentIn (F := p ⁻¹' m.cusp) (hsides hw)) hw

/-- **Two sides preserved by one element** carry two fixed faces that are not adjacent. -/
theorem Stage.exists_fixed_pair (st : Stage m p G D) (hp : IsUniversalCover p) {g : G}
    (hg : g ≠ 1) {a b : W} (ha : a ∈ p ⁻¹' m.sides) (hb : b ∈ p ⁻¹' m.sides)
    (hab : connectedComponentIn (p ⁻¹' m.sides) a ≠ connectedComponentIn (p ⁻¹' m.sides) b)
    (hga : st.deck g • a ∈ connectedComponentIn (p ⁻¹' m.sides) a)
    (hgb : st.deck g • b ∈ connectedComponentIn (p ⁻¹' m.sides) b) :
    ∃ u v, st.place u = connectedComponentIn (p ⁻¹' m.sides) a ∧
      st.place v = connectedComponentIn (p ⁻¹' m.sides) b ∧ u ≠ v ∧ ¬ D.Adj u v ∧
      g • u = u ∧ g • v = v := by
  obtain ⟨u, hu⟩ := st.exists_side a ha
  obtain ⟨v, hv⟩ := st.exists_side b hb
  have hfix : ∀ {x w}, w ∈ p ⁻¹' m.sides → st.place x = connectedComponentIn (p ⁻¹' m.sides) w →
      st.deck g • w ∈ connectedComponentIn (p ⁻¹' m.sides) w → g • x = x := fun {x w} hw hx hgw => by
    by_contra hne
    refine disjoint_left.1 (st.disjoint_place _ _ hne)
      (show st.deck g • w ∈ st.place (g • x) from ?_) (hx ▸ hgw)
    rw [st.place_smul, hx]
    exact smul_mem_smul_set (mem_connectedComponentIn hw)
  have hpoint : ∀ {x w}, w ∈ p ⁻¹' m.sides →
      st.place x = connectedComponentIn (p ⁻¹' m.sides) w →
      st.deck g • w ∈ connectedComponentIn (p ⁻¹' m.sides) w → ∀ z, st.place x ≠ {z} :=
    fun {x w} hw hx hgw z hz => by
      rw [← hx, hz, mem_singleton_iff] at hgw
      have hwz : w = z := by
        have := hx ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) hw
        rwa [hz, mem_singleton_iff] at this
      exact hg (st.deck.injective ((TorusTheorem.eq_one_of_smul_eq hp
        (hgw.trans hwz.symm)).trans (map_one _).symm))
  refine ⟨u, v, hu, hv, fun e => hab (by rw [← hu, e, hv]), fun hadj => ?_, hfix ha hu hga,
    hfix hb hv hgb⟩
  rcases st.adj_point u v hadj with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact hpoint ha hu hga z hz
  · exact hpoint hb hv hgb z hz

namespace Cut

variable (c : Cut m m') (hp : IsUniversalCover p)

omit [TopologicalSpace W] in
/-- The rim is locally path connected. -/
theorem locallyPathConnectedSpace_rim [T2Space X] (hX : IsTopologicalManifold 3 X) :
    LocallyPathConnectedSpace ↥(c.C.surface ∩ boundary 3 X) := by
  have hS := c.witness.1.isTopologicalManifold hX
  have himg : Subtype.val '' boundary 2 c.C.surface = c.C.surface ∩ boundary 3 X := by
    ext x
    exact ⟨fun ⟨t, ht, htx⟩ => htx ▸ ⟨t.2, (c.witness.1.mem_boundary_subtype_iff t).1 ht⟩,
      fun hx => ⟨⟨x, hx.1⟩, (c.witness.1.mem_boundary_subtype_iff ⟨x, hx.1⟩).2 hx.2, rfl⟩⟩
  have := hS.isTopologicalManifold_boundary.locallyPathConnectedSpace
  exact ((IsEmbedding.subtypeVal.homeomorphImage (boundary 2 c.C.surface)).trans
    (Homeomorph.setCongr himg)).symm.isOpenEmbedding.locallyPathConnectedSpace

include hp in
/-- A lifted piece of the rim in the cusps that misses the sides and the patterned part is a whole
component of the lifted rim. -/
theorem component_rim_subset [T2Space X] (hX : IsTopologicalManifold 3 X) {z : W}
    (hz : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp))
    (hd : Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z)
      (p ⁻¹' (m.sides ∪ m.patterned))) :
    connectedComponentIn (p ⁻¹' (c.C.surface ∩ boundary 3 X)) z ⊆
      connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z := by
  set R := c.C.surface ∩ boundary 3 X
  set K := c.C.surface ∩ m.cusp
  have : LocallyPathConnectedSpace R := c.locallyPathConnectedSpace_rim hX
  have := (hp.isCoveringMap.restrictPreimage R).isLocalHomeomorph.locallyConnectedSpace
  have hKR : p ⁻¹' K ⊆ p ⁻¹' R := preimage_mono (inter_subset_inter_right _ c.cusp_subset)
  set A := connectedComponentIn (p ⁻¹' K) z
  have hclopen : IsClopen (Subtype.val ⁻¹' A : Set ↥(p ⁻¹' R)) := by
    refine ⟨?_, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · refine IsClosed.preimage continuous_subtype_val ?_
      rw [show A = connectedComponentIn (p ⁻¹' K) z from rfl, connectedComponentIn_eq_image hz]
      exact ((c.C.isCompact.isClosed.inter c.isClosed_cusp).preimage
        hp.isCoveringMap.continuous).isClosedEmbedding_subtypeVal.isClosedMap _
          isClosed_connectedComponent
    · have hnear : Subtype.val ⁻¹' (p ⁻¹' K) ∈ 𝓝 y :=
        Filter.mem_of_superset ((isClosed_closure.isOpen_compl.preimage
          (hp.isCoveringMap.continuous.comp continuous_subtype_val)).mem_nhds
            fun h => disjoint_left.1 hd hy (Or.inr h))
          fun t ht => ⟨t.2.1, by_contra fun h => ht (subset_closure ⟨t.2.2, h⟩)⟩
      refine Filter.mem_of_superset (connectedComponentIn_mem_nhds hnear) fun t ht => ?_
      rw [mem_preimage, show A = connectedComponentIn (p ⁻¹' K) (y : W) from
        connectedComponentIn_eq hy]
      exact (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨y, mem_connectedComponentIn (F := Subtype.val ⁻¹' (p ⁻¹' K))
            (connectedComponentIn_subset (p ⁻¹' K) z hy), rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨t, ht, rfl⟩
  rw [connectedComponentIn_eq_image (hKR hz)]
  exact image_subset_iff.2 (hclopen.connectedComponent_subset
    (show (⟨z, hKR hz⟩ : ↥(p ⁻¹' R)) ∈ Subtype.val ⁻¹' A from mem_connectedComponentIn hz))

include hp in
/-- A lifted piece of the rim in the cusps that misses the sides and the patterned part lies over
a new side: it is a whole component of the lifted rim. -/
theorem mem_newSides_of_disjoint [T2Space X] (hX : IsTopologicalManifold 3 X) {z : W}
    (hz : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp))
    (hd : Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z)
      (p ⁻¹' (m.sides ∪ m.patterned))) : p z ∈ c.newSides := by
  have hzR : p z ∈ c.C.surface ∩ boundary 3 X := ⟨hz.1, c.cusp_subset hz.2⟩
  refine ⟨hz, disjoint_left.2 fun y hy hyD => ?_⟩
  replace hy := connectedComponentIn_mono (p z) (inter_subset_inter_right _ c.cusp_subset) hy
  have := c.locallyPathConnectedSpace_rim hX
  rw [← hp.isCoveringMap.image_connectedComponentIn_preimage hzR] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  exact disjoint_left.1 hd (c.component_rim_subset hp hX hz hd hy') (Or.inl hyD)

variable (w₀ : W) [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A lifted cusp component meets each lifted piece of the surface in a connected set. -/
theorem isPreconnected_cusp_inter_pieceSet (w : W) (e : Piece (p w₀) c.C.surface) :
    IsPreconnected (connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ e) := by
  obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ e
  rw [← c.C.connectedComponentIn_preimage_surface hp w₀ hz, inter_comm]
  exact c.once W p hp z w

include hloc in
/-- In a closed region a lifted cusp component leaves one component. -/
theorem connectedComponentIn_cusp_region {w : W} {v : Piece (p w₀) c.C.surfaceᶜ}
    (hw : w ∈ p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) :
    connectedComponentIn (p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) w =
      connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v :=
  c.C.connectedComponentIn_inter_region hp w₀ hloc hw fun e =>
    c.isPreconnected_cusp_inter_pieceSet hp w₀ w e

include hloc in
/-- **A preserved component reaches the region of a fixed vertex**: there is no accidental
annulus. -/
theorem inter_region_nonempty {δ : deckTransformations p} (hδ : δ ≠ 1) {w : W}
    (hw : w ∈ p ⁻¹' m.cusp)
    (hP : δ • connectedComponentIn (p ⁻¹' m.cusp) w = connectedComponentIn (p ⁻¹' m.cusp) w)
    {v : Piece (p w₀) c.C.surfaceᶜ} (hv : hp.deckLoop w₀ δ • v = v) :
    (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v).Nonempty :=
  c.C.inter_region_nonempty_of_fixed hp w₀ hloc isPreconnected_connectedComponentIn
    ⟨w, mem_connectedComponentIn hw⟩ δ hP hv fun z hz hzS =>
      c.noAnnulus W p hp δ hδ z w hz hw hzS hP

include hloc in
/-- **Malnormality in a region**: a nontrivial element preserves at most one component of the
cusp part in the closed region of a vertex it fixes. -/
theorem eq_of_preserved (st : Stage m p G D) {g : G} (hg : g ≠ 1)
    {v : Piece (p w₀) c.C.surfaceᶜ} {y z : W} (hy : y ∈ p ⁻¹' m.cusp ∩ c.C.region hp w₀ v)
    (hz : z ∈ p ⁻¹' m.cusp ∩ c.C.region hp w₀ v)
    (hgy : st.deck g • y ∈ connectedComponentIn (p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) y)
    (hgz : st.deck g • z ∈ connectedComponentIn (p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) z) :
    connectedComponentIn (p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) y =
      connectedComponentIn (p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) z := by
  have hpres : ∀ {x}, x ∈ p ⁻¹' m.cusp ∩ c.C.region hp w₀ v →
      st.deck g • x ∈ connectedComponentIn (p ⁻¹' m.cusp ∩ c.C.region hp w₀ v) x →
      st.deck g • connectedComponentIn (p ⁻¹' m.cusp) x = connectedComponentIn (p ⁻¹' m.cusp) x :=
    fun {x} hx hgx => by
      rw [deckTransformations.smul_connectedComponentIn (A := m.cusp) _ hx.1]
      exact (connectedComponentIn_eq (connectedComponentIn_mono x inter_subset_left hgx)).symm
  rw [c.connectedComponentIn_cusp_region hp w₀ hloc hy,
    c.connectedComponentIn_cusp_region hp w₀ hloc hz,
    st.malnormal g hg y hy.1 z hz.1 (hpres hy hgy) (hpres hz hgz)]

include hloc in
/-- **Sides in the region, or the component is in it.**  A lifted cusp component that reaches the
closed region of a vertex has lifted sides of the child there, or it lies in the region and every
element that preserves it fixes the vertex. -/
theorem side_or_subset_region (hX : IsTopologicalManifold 3 X) {w : W}
    {v : Piece (p w₀) c.C.surfaceᶜ}
    (hv : (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v).Nonempty) :
    (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v ∩ p ⁻¹' (m.sides ∪ c.newSides)).Nonempty ∨
      connectedComponentIn (p ⁻¹' m.cusp) w ⊆ c.C.region hp w₀ v ∧
        ∀ δ : deckTransformations p,
          δ • connectedComponentIn (p ⁻¹' m.cusp) w = connectedComponentIn (p ⁻¹' m.cusp) w →
            hp.deckLoop w₀ δ • v = v := by
  set P := connectedComponentIn (p ⁻¹' m.cusp) w with hPdef
  have hPc : P ⊆ p ⁻¹' m.cusp := connectedComponentIn_subset _ _
  refine or_iff_not_imp_left.2 fun hno => ?_
  -- the component meets no lifted surface at the vertex
  have hoff : ∀ z ∈ P, p z ∈ c.C.surface → z ∉ c.C.region hp w₀ v := fun z hzP hzS hzv => by
    set A := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z
    have hz : z ∈ A := mem_connectedComponentIn (F := p ⁻¹' (c.C.surface ∩ m.cusp)) ⟨hzS, hPc hzP⟩
    have hA : IsPreconnected A := isPreconnected_connectedComponentIn
    have hAS : A ⊆ p ⁻¹' c.C.surface :=
      (connectedComponentIn_subset _ _).trans (preimage_mono inter_subset_left)
    have hAc : A ⊆ p ⁻¹' m.cusp :=
      (connectedComponentIn_subset _ _).trans (preimage_mono inter_subset_right)
    have hAP : A ⊆ P := by
      rw [hPdef, connectedComponentIn_eq hzP]
      exact hA.subset_connectedComponentIn hz hAc
    obtain ⟨e, hze, hev⟩ : ∃ e, z ∈ hp.pieceSet w₀ e ∧ (c.C.minus e = v ∨ c.C.plus e = v) :=
      ((c.C.mem_region_iff hp w₀).1 hzv).resolve_left fun ⟨h, _⟩ => h hzS
    have hAR : A ⊆ c.C.region hp w₀ v :=
      (c.C.subset_pieceSet_of_isPreconnected hp w₀ hA hAS ⟨z, hz, hze⟩).trans
        (c.C.pieceSet_subset_region hp w₀ hev)
    rcases c.span W p hp z ⟨hzS, hPc hzP⟩ with hd | ⟨a, b, hab, -⟩
    · exact hno ⟨z, ⟨hzP, hzv⟩, .inr (c.mem_newSides_of_disjoint hp hX ⟨hzS, hPc hzP⟩ hd)⟩
    · have ha : a ∈ A ∩ p ⁻¹' m.sides := hab.ge (mem_insert a {b})
      exact hno ⟨a, ⟨hAP ha.1, hAR ha.1⟩, .inl ha.2⟩
  obtain ⟨y, hyP, hyv⟩ := hv
  have honly : ∀ x, x ∈ c.C.vertexSet hp w₀ P → x = v := by
    intro x hx
    by_contra hne
    obtain ⟨q⟩ := c.C.preconnected_induce_vertexSet hp w₀ hloc
      isPreconnected_connectedComponentIn ⟨v, y, hyP, hyv⟩ ⟨x, hx⟩
    cases q with
    | nil => exact hne rfl
    | @cons _ a _ hadj _ =>
      obtain ⟨e, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ : ∃ e, (c.C.minus e = v ∧ c.C.plus e = a.1) ∨
          (c.C.minus e = a.1 ∧ c.C.plus e = v) := by
        rcases (c.C.graph_adj_iff hloc).1 hadj with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
        exacts [⟨e, .inl ⟨h₁, h₂⟩⟩, ⟨e, .inr ⟨h₁, h₂⟩⟩]
      · obtain ⟨z, hzP, hze⟩ := (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc
          isPreconnected_connectedComponentIn e).2 ⟨h₁ ▸ ⟨y, hyP, hyv⟩, h₂ ▸ a.2⟩
        exact hoff z hzP hze.1 (c.C.pieceSet_subset_region hp w₀ (.inl h₁) hze)
      · obtain ⟨z, hzP, hze⟩ := (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc
          isPreconnected_connectedComponentIn e).2 ⟨h₁ ▸ a.2, h₂ ▸ ⟨y, hyP, hyv⟩⟩
        exact hoff z hzP hze.1 (c.C.pieceSet_subset_region hp w₀ (.inr h₂) hze)
  refine ⟨fun z hz => ?_, fun δ hδ => honly _ ?_⟩
  · obtain ⟨x, hx⟩ := c.C.exists_mem_region hp w₀ z
    exact honly x ⟨z, hz, hx⟩ ▸ hx
  · have := c.C.vertexSet_smul hp w₀ δ P
    rw [show (δ • ·) '' P = δ • P from rfl, hδ] at this
    rw [this]
    exact mem_image_of_mem _ ⟨y, hyP, hyv⟩

end Cut

end Manifold3.Pattern

end
