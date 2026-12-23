/-
The left signs of the children of a drawn cut region.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLeftKept
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.NewWebFacts
import Canon.Lemmas.Manifold3.Pattern.CutRegionSign

/-!
# Left signs of the children

The corner sign of a drawn cut region, which extends that of the parent, is the left side of the
cut on a child at the links of kept faces.  So it is the left side everywhere as soon as it is so at
the rungs between a kept and a new face and at the links inside the surface.

## Main results

* `Manifold3.Pattern.Cut.Placing.isLeftSign_of_new`: the links of kept faces need nothing.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set TopManifold

namespace Manifold3.Pattern.Cut

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

variable [T2Space X] [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W] {c : Cut m m'}
  {st : Stage m p G D} {hp : Canon.IsUniversalCover p} {w₀ : W}
  [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)] {L : Type} [MulAction G L]
  {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)} {S : CutRegion σ L}

/-- **The sign of the children is the left side if it is so at the links with a new face**: at a
rung between a kept and a new face and at a link of two new faces. -/
theorem Placing.isLeftSign_of_new (hX : IsTopologicalManifold 3 X)
    (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u)) (hS : S.IsCellular)
    (P : c.Placing hp w₀ st S) {τ : F → F → F → SignType} (hτ : IsCornerSign D st.sign τ)
    (hleft : IsLeftSign m p D st.place st.link τ) (v : Canon.Piece (p w₀) c.C.surfaceᶜ)
    (hrung : ∀ a a' : S.FaceAt v, a.1.isRight ≠ a'.1.isRight →
      IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v)
        (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1})
        (fun a b d => S.cornerSign τ st.sign a.1 b.1 d.1) a a')
    (hinner : ∀ a a' : S.FaceAt v, a.1.isRight → a'.1.isRight →
      IsLeftSignAt m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v)
        (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
        (fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1})
        (fun a b d => S.cornerSign τ st.sign a.1 b.1 d.1) a a') :
    IsLeftSign m' (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) (S.graphAt v)
      (fun a => {y | y.1.1.2 ∈ st.childPlace P.place a.1})
      (fun a b => {y | y.1.1.2 ∈ st.childLink P.link a.1 b.1})
      fun a b d => S.cornerSign τ st.sign a.1 b.1 d.1 := by
  intro a a'
  by_cases hne : a.1.isRight ≠ a'.1.isRight
  · exact hrung a a' hne
  rw [not_not] at hne
  by_cases hr : a.1.isRight
  · exact hinner a a' hr (hne ▸ hr)
  intro b s C hc hs has ha's hbs hC hcell htr
  have := c.locallyConnectedSpace_sides
  obtain ⟨k | n, ha⟩ := a
  swap
  · exact absurd rfl hr
  obtain ⟨k' | n', ha'⟩ := a'
  swap
  · exact absurd hne Bool.false_ne_true
  obtain ⟨⟨x, u⟩, hk⟩ := k
  obtain ⟨⟨x', u'⟩, hk'⟩ := k'
  obtain rfl : x = v := ha
  obtain rfl : x' = x := ha'
  have hu := (hσS u x').1 hk
  have hu' := (hσS u' x').1 hk'
  have hD : D.Adj u u' := (S.newFaces.childAdj_inl_inl.1 hc.1).2
  let f := c.keptAt st hp w₀ S hσS x'
  obtain ⟨b₀, hb₀, hb, hclose, g, γ, hg, hgi, hgr, hg0, hg1, hγ, hγ0, hγr, hiff⟩ :=
    c.exists_child_left_of_kept st hp w₀ hX hD hu hu' htr f (fun _ => rfl) (fun _ _ _ => rfl)
      (fun y hy hyS => c.web_child_subset st hp w₀ S x' P.place_subset P.link_comm P.link_subset
        hy hyS)
      (fun a s y hy hys => c.mem_of_mem_web_child st hp w₀ S x' P.disjoint_place
        P.disjoint_link_place a s y hy hys)
      hleft hc has ha's hbs hC hcell
  subst hb
  refine ⟨g, γ, hg, hgi, hgr, hg0, hg1, hγ, hγ0, hγr, Iff.trans ?_ hiff⟩
  show S.cornerSign τ st.sign (.inl ⟨(x', u), hk⟩) (.inl ⟨(x', u'), hk'⟩)
    (.inl ⟨(x', b₀), _⟩) = 1 ↔ _
  rw [hS.cornerSign_of_kept hτ (k := ⟨(x', u), hk⟩) (a := ⟨(x', u'), hk'⟩)
    (b := ⟨(x', b₀), (hσS b₀ x').2 hb₀⟩) rfl rfl hD (S.newFaces.childAdj_inl_inl.1 hc.2.1).2
    (hclose.imp_right fun ⟨z, hz, hsq⟩ => ⟨⟨(x', z), (hσS z x').2 hz⟩, rfl, hsq⟩)]

end Manifold3.Pattern.Cut

end
