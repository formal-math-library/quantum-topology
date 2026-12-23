/-
Crossings and common neighbours at a piece of a crossed cusp.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedEnds
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspSides

/-!
# Crossings of a cusp at a piece

At a vertex of the tree of a cut where two sides of a crossed cusp component meet, the lifted
surfaces that they cross there and their common neighbours there are two in all.  When the
component is not compact there are no common neighbours and, as its piece has no end in the
patterned part, two surfaces; when it is compact it is the inside of a square, whose pieces have
two arcs, or one arc and one of the other two faces.

## Main results

* `Manifold3.Pattern.Stage.exists_crossing_point`: a point of a crossing arc off the pattern.
* `Manifold3.Pattern.Stage.encard_crossed_add_common`: two in all.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Pointwise

namespace Manifold3.Pattern.Stage

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {p : W → X} {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} {m : Marking X}
  {m' : Marking X'} (st : Stage m p G D) (c : Cut m m') (hp : IsUniversalCover p)
  [LocallyPathConnectedSpace W] [T2Space X] (hX : IsTopologicalManifold 3 X) (w₀ : W) {w : W}
  {u : F} (hu : st.place u ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)

omit [T2Space X] in
include hX hu in
/-- A side that crosses a lifted surface is at an end of an arc through the cusp component along
the surface, with a point off the patterned part. -/
theorem exists_crossing_point {e : Piece (p w₀) c.C.surface}
    (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty) :
    ∃ t ∈ connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ e,
      p t ∈ boundary 3 X ∧ p t ∉ m.patterned := by
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  obtain ⟨z, hz, hze⟩ := hue
  have hzC : z ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := ⟨hze.1, c.sides_subset (hu hz).1⟩
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z with hZ
  have hzZ : z ∈ Z := mem_connectedComponentIn hzC
  have hZC : Z ⊆ p ⁻¹' (c.C.surface ∩ m.cusp) := connectedComponentIn_subset _ _
  obtain ⟨a, b, hab, hne⟩ := (c.span W p hp z hzC).resolve_left fun h =>
    disjoint_left.1 h hzZ (Or.inl (hu hz).1)
  obtain ⟨t, htZ, hts⟩ : ∃ t ∈ Z, p t ∉ m.sides := by
    by_contra hall
    push Not at hall
    have hsub : Z ⊆ {a, b} := fun y hy => hab.le ⟨hy, hall y hy⟩
    obtain ⟨y, hyZ, hya, hyb⟩ := isPreconnected_connectedComponentIn {a}ᶜ {b}ᶜ
      isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
      (fun y _ => (em (y = a)).symm.imp id fun h h' => hne (by rw [← h, show y = b from h']))
      ⟨b, (hab.ge (mem_insert_of_mem a (mem_singleton b))).1,
        fun h => hne (by rw [show b = a from h])⟩
      ⟨a, (hab.ge (mem_insert a {b})).1, fun h => hne (by rw [show a = b from h])⟩
    exact (hsub hyZ).elim hya hyb
  refine ⟨t, ⟨?_, ?_⟩, c.cusp_subset (hZC htZ).2, fun h => hts (c.rim_frontier ⟨hZC htZ, h⟩)⟩
  · rw [connectedComponentIn_eq (hu hz).2]
    exact connectedComponentIn_mono z (preimage_mono inter_subset_right) htZ
  · exact c.C.subset_pieceSet_of_isPreconnected hp w₀ isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (preimage_mono inter_subset_left))
      ⟨z, hzZ, hze⟩ htZ

variable [CompactSpace X] [ConnectedSpace X] [LocallyCompactSpace W] {v : F}

include hX hu in
/-- **Crossed surfaces and common neighbours at a vertex are two in all**, for two sides of one
cusp component one of which crosses some lifted surface. -/
theorem encard_crossed_add_common (hne : u ≠ v)
    (hv : st.place v ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w)
    {e : Piece (p w₀) c.C.surface} (hue : (st.place u ∩ hp.pieceSet w₀ e).Nonempty)
    {x : Piece (p w₀) c.C.surfaceᶜ} (hx : x ∈ c.C.vertexSet hp w₀ (st.place u)) :
    {d : Piece (p w₀) c.C.surface | (c.C.minus d = x ∨ c.C.plus d = x) ∧
        (st.place u ∩ hp.pieceSet w₀ d).Nonempty}.encard +
      {q : F | (D.Adj u q ∧ D.Adj v q) ∧ x ∈ c.C.vertexSet hp w₀ (st.place q)}.encard = 2 := by
  classical
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have := c.locallyConnectedSpace_sides
  have := hp.simplyConnectedSpace
  have : T2Space W := (hX.toOther.of_isCoveringMap hp.isCoveringMap).t2Space
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨hnadj, -, honly, hmeet⟩ := st.crossed_cusp c hp hX w₀ hne hu hv hue
  set P := connectedComponentIn (p ⁻¹' m.cusp) w with hPdef
  set Ex := {d : Piece (p w₀) c.C.surface | (c.C.minus d = x ∨ c.C.plus d = x) ∧
    (st.place u ∩ hp.pieceSet w₀ d).Nonempty}
  set M := {q : F | (D.Adj u q ∧ D.Adj v q) ∧ x ∈ c.C.vertexSet hp w₀ (st.place q)}
  have hxP : x ∈ c.C.vertexSet hp w₀ P := by
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨y, (hu hy).2, hyx⟩
  obtain ⟨z, ⟨⟨hzP, hzx⟩, hzS⟩, hzu⟩ := hmeet x hxP u (.inl rfl)
  have hwc : p w ∈ m.cusp := (connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨z, hzP⟩
  obtain ⟨v₀, hv₀, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ x
  have hcr := (c.crossing W p hp v₀ w hv₀ hwc).2
  rw [hR, c.C.closure_pieceSet_compl hp w₀ x] at hcr
  obtain ⟨-, -, hthree, hend, -⟩ := hcr ⟨z, ⟨⟨hzP, hzx⟩, (hu hzu).1⟩, hzS⟩
  -- the surfaces crossed at the vertex are those of the points of the component there
  have hpiece : ∀ {t : W} {d : Piece (p w₀) c.C.surface}, t ∈ hp.pieceSet w₀ d →
      connectedComponentIn (p ⁻¹' c.C.surface) t = hp.pieceSet w₀ d := fun {t d} ⟨h, h'⟩ => by
    rw [c.C.connectedComponentIn_preimage_surface hp w₀ h, h']
  have heq : ∀ {t : W} {d d' : Piece (p w₀) c.C.surface}, t ∈ hp.pieceSet w₀ d →
      t ∈ hp.pieceSet w₀ d' → d = d' := fun ⟨_, h⟩ ⟨_, h'⟩ => h.symm.trans h'
  have hto : ∀ t ∈ P ∩ c.C.region hp w₀ x ∩ p ⁻¹' c.C.surface,
      ∃ d ∈ Ex, t ∈ hp.pieceSet w₀ d := by
    rintro t ⟨⟨htP, htx⟩, htS⟩
    obtain ⟨d, htd⟩ : ∃ d, t ∈ hp.pieceSet w₀ d := ⟨_, htS, rfl⟩
    refine ⟨d, ⟨c.C.eq_end_of_mem_region hp w₀ htd htx, ?_⟩, htd⟩
    have hends : ∀ y, c.C.minus d = y ∨ c.C.plus d = y →
        y ∈ c.C.vertexSet hp w₀ (st.place u) := fun y hy => by
      obtain ⟨t', ⟨⟨-, hty⟩, -⟩, htu⟩ := hmeet y
        ⟨t, htP, c.C.pieceSet_subset_region hp w₀ hy htd⟩ u (.inl rfl)
      exact ⟨t', htu, hty⟩
    exact (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc (st.isPreconnected_place u) d).2
      ⟨hends _ (.inl rfl), hends _ (.inr rfl)⟩
  have hfrom : ∀ d ∈ Ex, ∃ t ∈ P ∩ c.C.region hp w₀ x ∩ p ⁻¹' c.C.surface,
      t ∈ hp.pieceSet w₀ d ∧ p t ∈ boundary 3 X ∧ p t ∉ m.patterned := by
    rintro d ⟨hd, hud⟩
    obtain ⟨t, ⟨htP, htd⟩, htb, htp⟩ := st.exists_crossing_point c hp hX w₀ hu hud
    exact ⟨t, ⟨⟨htP, c.C.pieceSet_subset_region hp w₀ hd htd⟩, htd.1⟩, htd, htb, htp⟩
  have htwo : ∀ {d₁ d₂}, d₁ ∈ Ex → d₂ ∈ Ex → d₁ ≠ d₂ → Ex = {d₁, d₂} := by
    intro d₁ d₂ h₁ h₂ h12
    refine subset_antisymm (fun d hd => ?_) (insert_subset h₁ (singleton_subset_iff.2 h₂))
    obtain ⟨t₁, ht₁, ht₁', -⟩ := hfrom d₁ h₁
    obtain ⟨t₂, ht₂, ht₂', -⟩ := hfrom d₂ h₂
    obtain ⟨t, ht, ht', -⟩ := hfrom d hd
    rcases hthree t₁ ht₁ t₂ ht₂ t ht with h | h | h
    · exact absurd (heq (hpiece ht₁' ▸ h) ht₂') h12
    · exact .inl (heq ht' (hpiece ht₁' ▸ h))
    · exact .inr (heq ht' (hpiece ht₂' ▸ h))
  obtain ⟨d₀, hd₀, hzd₀⟩ := hto z ⟨⟨hzP, hzx⟩, hzS⟩
  have hPclosed : IsClosed P := Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    (c.isClosed_cusp.preimage hp.isCoveringMap.continuous) w
  by_cases hcpt : IsCompact P
  swap
  · -- without an end in the patterned part there are two crossed surfaces
    obtain ⟨d, hd, hdne⟩ : ∃ d ∈ Ex, d ≠ d₀ := by
      by_contra hall
      push Not at hall
      obtain ⟨y, hy, hyp, hyn⟩ := hend z ⟨⟨hzP, hzx⟩, hzS⟩ fun t ht => by
        obtain ⟨d, hd, htd⟩ := hto t ht
        rw [hall d hd] at htd
        rw [hpiece hzd₀]
        exact htd
      exact hyn (.inl (c.cusp_sides W p hp w hwc hcpt
        ⟨hPclosed.closure_subset (closure_mono (fun t ht => ht.1.1) hy), hyp⟩))
    rw [htwo hd₀ hd hdne.symm, encard_pair hdne.symm, show M = ∅ from
      eq_empty_iff_forall_notMem.2 fun q hq =>
        st.not_adj_of_not_isCompact c hp hX w₀ hne hu hv hue hcpt hq.1.1 hq.1.2, encard_empty,
      add_zero]
  -- a compact component is the inside of a square
  obtain ⟨t, ⟨⟨htP, htx⟩, htS⟩, htd, htb, htpat⟩ := hfrom d₀ hd₀
  have htU : t ∈ p ⁻¹' boundary 3 X \ web D st.place st.link univ :=
    ⟨htb, fun h => htpat (st.web_subset univ h)⟩
  set r := connectedComponentIn (p ⁻¹' boundary 3 X \ web D st.place st.link univ) t
  have hr : r ∈ regions p D st.place st.link := ⟨t, htU, rfl⟩
  have htr : t ∈ r := mem_connectedComponentIn htU
  rcases st.region_cases r hr with ⟨s, hs, hcell⟩ | ⟨y, hy, hnc, hry⟩
  swap
  · refine absurd ?_ hnc
    rwa [connectedComponentIn_eq (hry.le htr).1, ← connectedComponentIn_eq htP]
  obtain ⟨a, b, q, q', hsq, rfl, hab, hoff, hgates⟩ :=
    c.exists_crossed_square st hp hr hs hcell htr htS
  have htw : connectedComponentIn (p ⁻¹' m.cusp) t = P := (connectedComponentIn_eq htP).symm
  obtain ⟨hau, hbu⟩ := union_subset_iff.1 hab
  rw [htw] at hau hbu
  have huv : ∀ q₁, D.Adj u q₁ ∧ D.Adj v q₁ ↔ q₁ = q ∨ q₁ = q' := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, -, -, -⟩ := id hsq
    rcases honly a hau with rfl | rfl <;> rcases honly b hbu with rfl | rfl
    · exact absurd rfl h₅
    · exact fun q₁ => ⟨fun h => st.isSurfacePattern.eq_or_eq_of_adj _ q _ q' hsq q₁ h.1 h.2,
        by rintro (rfl | rfl); exacts [⟨h₁, h₂.symm⟩, ⟨h₄.symm, h₃⟩]⟩
    · exact fun q₁ => ⟨fun h => st.isSurfacePattern.eq_or_eq_of_adj _ q _ q' hsq q₁ h.2 h.1,
        by rintro (rfl | rfl); exacts [⟨h₂.symm, h₁⟩, ⟨h₃, h₄.symm⟩]⟩
    · exact absurd rfl h₅
  have hxr : (r ∩ hp.pieceSet w₀ x).Nonempty := by
    obtain ⟨y, -, hy⟩ := mem_closure_iff_nhds.1
      (c.mem_closure_region_piece st hp hX hr w₀ c.isClosed_sides htr htx) _ univ_mem
    exact ⟨y, hy⟩
  have hin : ∀ d ∈ Ex, ∃ t' ∈ r, p t' ∈ c.C.surface ∧ t' ∈ c.C.region hp w₀ x ∧
      t' ∈ hp.pieceSet w₀ d := by
    intro d hd
    obtain ⟨t', ⟨⟨htP', htx'⟩, htS'⟩, htd', htb', htpat'⟩ := hfrom d hd
    refine ⟨t', by_contra fun hn => htpat' ?_, htS', htx', htd'⟩
    obtain ⟨y, hy⟩ := hxr
    have hsub := (c.piece_eq_component st hp hX hr w₀ htr htS
      (fun z' h h' => (hgates z' h h').1) hy).2.2
    have hcl := c.mem_closure_cuspPiece hp w₀ hX htb' htpat' htx'
    rw [← connectedComponentIn_eq htP'] at hcl
    rw [htw] at hsub
    exact st.web_subset univ ((st.regions_frontier hp hX hr).2 ⟨closure_mono hsub hcl, hn⟩)
  have hout : ∀ {t'}, t' ∈ r → p t' ∈ c.C.surface → t' ∈ c.C.region hp w₀ x →
      ∃ d ∈ Ex, t' ∈ hp.pieceSet w₀ d := fun {t'} h h' h'' =>
    hto t' ⟨⟨htw ▸ (hgates t' h h').1, h''⟩, h'⟩
  have hqq : q ≠ q' := hsq.2.2.2.2.2.1
  obtain ⟨z₁, hz₁, hz₁S, hz₁x, hcase⟩ := c.crossed_piece_cases st hp w₀ hX hr hcell hsq hab
    hoff htr htS
    (fun z' h h' => ⟨(hgates z' h h').1, (hgates z' h h').2.1, (hgates z' h h').2.2.1⟩) hxr
  obtain ⟨d₁, hd₁, hzd₁⟩ := hout hz₁ hz₁S hz₁x
  rcases hcase with ⟨hone, hiff⟩ | ⟨z₂, hz₂, hz₂S, hz₂x, hne₂, -, hnq, hnq'⟩
  · have hEx : Ex = {d₁} := eq_singleton_iff_unique_mem.2 ⟨hd₁, fun d hd => by
      obtain ⟨t', h, h', h'', htd'⟩ := hin d hd
      exact heq htd' (hpiece hzd₁ ▸ hone t' h h' h'')⟩
    have hM : M = {q} ∨ M = {q'} := by
      by_cases hq : x ∈ c.C.vertexSet hp w₀ (st.place q)
      · refine .inl (eq_singleton_iff_unique_mem.2 ⟨⟨(huv q).2 (.inl rfl), hq⟩, fun q₁ h => ?_⟩)
        exact ((huv q₁).1 h.1).resolve_right fun e => hiff.1 hq (e ▸ h.2)
      · refine .inr (eq_singleton_iff_unique_mem.2 ⟨⟨(huv q').2 (.inr rfl),
          by_contra fun h => hq (hiff.2 h)⟩, fun q₁ h => ?_⟩)
        exact ((huv q₁).1 h.1).resolve_left fun e => hq (e ▸ h.2)
    rcases hM with hM | hM <;> rw [hEx, hM, encard_singleton, encard_singleton] <;> rfl
  · obtain ⟨d₂, hd₂, hzd₂⟩ := hout hz₂ hz₂S hz₂x
    have h12 : d₁ ≠ d₂ := fun e' => hne₂ (hpiece hzd₁ ▸ e' ▸ hzd₂)
    rw [htwo hd₁ hd₂ h12, encard_pair h12, show M = ∅ from
      eq_empty_iff_forall_notMem.2 fun q₁ h => ((huv q₁).1 h.1).elim
        (fun e' => hnq (e' ▸ h.2)) fun e' => hnq' (e' ▸ h.2), encard_empty, add_zero]

end Manifold3.Pattern.Stage

end
