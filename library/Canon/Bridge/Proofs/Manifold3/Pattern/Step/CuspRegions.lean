/-
Regions of non-compact cusps beside a cut surface.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedCells
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCrossing

/-!
# Regions of non-compact cusps

The region of a non-compact lifted cusp component is what the component has off its sides, and in
a lifted piece it is one component of the lifted boundary off web and surface.  There the
component either reaches no crossing arc, and then it is not compact and the surface in it lies
over new sides, or it is crossed, and then it is a rectangle between two sides with two arcs, as
it has no end in the patterned part.

## Main results

* `Manifold3.Pattern.Cut.cuspRegion_piece_eq`: one component in each lifted piece.
* `Manifold3.Pattern.Cut.not_isCompact_of_not_crossed`: an uncrossed piece.
* `Manifold3.Pattern.Cut.exists_rectangle_of_crossed`: a crossed piece.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p) (w₀ : W)
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [LocallyConnectedSpace m.sides]
  {w : W} (hr : connectedComponentIn (p ⁻¹' m.cusp) w \ web D st.place st.link univ ∈
    regions p D st.place st.link)
  (hnc : ¬ IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w))

omit [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [LocallyConnectedSpace m.sides] in
/-- The web meets such a component where the patterned part does. -/
theorem _root_.Manifold3.Pattern.Stage.mem_web_iff_of_mem_cusp
    (hcs : connectedComponentIn (p ⁻¹' m.cusp) w ∩ p ⁻¹' m.patterned ⊆ p ⁻¹' m.sides) {y : W} (hy : y ∈ connectedComponentIn (p ⁻¹' m.cusp) w) :
    y ∈ web D st.place st.link univ ↔ p y ∈ m.patterned := by
  refine ⟨fun h => st.web_subset univ h, fun h => ?_⟩
  obtain ⟨u, hu⟩ := st.exists_side y (hcs ⟨hy, h⟩)
  exact .inl (mem_biUnion (mem_univ u) (hu ▸ mem_connectedComponentIn (hcs ⟨hy, h⟩)))

include hp hr hnc in
omit [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] [T2Space W] in
/-- **One component in each lifted piece.** -/
theorem cuspRegion_piece_eq {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {y : W}
    (hy : y ∈ (connectedComponentIn (p ⁻¹' m.cusp) w \ web D st.place st.link univ) ∩
      hp.pieceSet w₀ v) :
    connectedComponentIn (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface))
        y = (connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned := by
  have hcs := c.cusp_sides W p hp w
    ((connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨y, hy.1.1⟩) hnc
  set P := connectedComponentIn (p ⁻¹' m.cusp) w
  have hQ : y ∈ (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned :=
    ⟨⟨hy.1.1, hy.2⟩, fun h => hy.1.2 ((st.mem_web_iff_of_mem_cusp hcs hy.1.1).2 h)⟩
  refine Subset.antisymm (fun t ht => ?_) (c.cuspPiece_subset st hp w₀
    (c.isPreconnected_cuspPiece hp w₀
      ((connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨y, hy.1.1⟩) v) hQ)
  obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
    (disjoint_left.2 fun s hs h => (connectedComponentIn_subset _ _ hs).2 (.inr h))
    (mem_connectedComponentIn (show y ∈ p ⁻¹' boundary 3 X \
      (web D st.place st.link univ ∪ p ⁻¹' c.C.surface) from
      ⟨c.cusp_subset (connectedComponentIn_subset (p ⁻¹' m.cusp) w hy.1.1),
        fun h => h.elim hy.1.2 hy.2.1⟩))
  obtain ⟨w', -, hw'⟩ := hr
  have htr : t ∈ P \ web D st.place st.link univ := by
    rw [← hw', connectedComponentIn_eq (hw'.ge hy.1)]
    exact connectedComponentIn_mono y (sdiff_subset_sdiff_right subset_union_left) ht
  obtain ⟨h, h'⟩ := hk (mem_connectedComponentIn (F := p ⁻¹' boundary 3 X \
    (web D st.place st.link univ ∪ p ⁻¹' c.C.surface)) (x := y)
      ⟨c.cusp_subset (connectedComponentIn_subset (p ⁻¹' m.cusp) w hy.1.1),
        fun h => h.elim hy.1.2 hy.2.1⟩)
  obtain rfl : k = v := h'.symm.trans hy.2.2
  exact ⟨⟨htr.1, hk ht⟩, fun hn => htr.2 ((st.mem_web_iff_of_mem_cusp hcs htr.1).2 hn)⟩

variable {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

include hp hnc in
omit [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] [T2Space W] in
/-- **An uncrossed piece** is not compact, and the surface in it lies over new sides. -/
theorem not_isCompact_of_not_crossed
    (hne : (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v).Nonempty)
    (hun : ∀ t ∈ connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v,
      p t ∈ c.C.surface → p t ∉ m.sides) :
    ¬ IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v) ∧
      ∀ t ∈ connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v,
        p t ∈ c.C.surface → p t ∈ c.newSides := by
  set P := connectedComponentIn (p ⁻¹' m.cusp) w
  have hline : ∀ t ∈ P ∩ c.C.region hp w₀ v, p t ∈ c.C.surface →
      connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t ⊆ P ∩ c.C.region hp w₀ v ∧
        Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t) (p ⁻¹' m.sides) := by
    intro t ⟨htP, htv⟩ htS
    have hZ : connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t ⊆
        P ∩ c.C.region hp w₀ v := by
      refine subset_inter ?_ ?_
      · show _ ⊆ connectedComponentIn (p ⁻¹' m.cusp) w
        rw [connectedComponentIn_eq htP]
        exact connectedComponentIn_mono t (preimage_mono inter_subset_right)
      · obtain ⟨h, -⟩ | ⟨e, he, hev⟩ := (c.C.mem_region_iff hp w₀).1 htv
        · exact absurd htS h
        refine (connectedComponentIn_mono t (preimage_mono inter_subset_left)).trans ?_
        rw [c.C.connectedComponentIn_preimage_surface hp w₀ htS, he.2]
        exact c.C.pieceSet_subset_region hp w₀ hev
    exact ⟨hZ, disjoint_left.2 fun s hs => hun s (hZ hs)
      (connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) t hs).1⟩
  have hcusp : ∀ {t}, t ∈ P → p t ∈ m.cusp :=
    fun ht => connectedComponentIn_subset (p ⁻¹' m.cusp) w ht
  refine ⟨fun hc => ?_, fun t ht htS => ⟨⟨htS, hcusp ht.1⟩,
    ((c.rim_arc W p hp t ⟨htS, hcusp ht.1⟩).2 (hline t ht htS).2).1⟩⟩
  by_cases hS : ∃ t ∈ P ∩ c.C.region hp w₀ v, p t ∈ c.C.surface
  · obtain ⟨t, ht, htS⟩ := hS
    refine ((c.rim_arc W p hp t ⟨htS, hcusp ht.1⟩).2 (hline t ht htS).2).2 (hc.of_isClosed_subset ?_
      (hline t ht htS).1)
    exact Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      ((c.C.isCompact.isClosed.inter c.isClosed_cusp).preimage hp.isCoveringMap.continuous) t
  push Not at hS
  -- a component that misses the surface in the region lies in it
  have hsub : P ⊆ c.C.region hp w₀ v := fun t ht => by_contra fun htv => by
    obtain ⟨s, hsP, hsU, hsV⟩ := (isPreconnected_connectedComponentIn : IsPreconnected P)
      (hp.pieceSet w₀ v) (c.C.region hp w₀ v)ᶜ (c.C.isOpen_pieceSet_compl hp w₀ v)
      (c.C.isClosed_region hp w₀ v).isOpen_compl
      (fun s hs => by
        by_cases h : s ∈ c.C.region hp w₀ v
        · rcases (c.C.mem_region_iff hp w₀).1 h with ⟨h', h''⟩ | ⟨e, he, -⟩
          · exact .inl ⟨h', h''⟩
          · exact absurd he.1 (hS s ⟨hs, h⟩)
        · exact .inr h)
      (hne.imp fun s ⟨hs, hsv⟩ => ⟨hs, ((c.C.mem_region_iff hp w₀).1 hsv).resolve_right
        (fun ⟨e, he, _⟩ => hS s ⟨hs, hsv⟩ he.1) |>.elim fun h h' => ⟨h, h'⟩⟩)
      ⟨t, ht, htv⟩
    exact hsV (.inl hsU)
  exact hnc ((inter_eq_left.2 hsub) ▸ hc)

variable (hX : IsTopologicalManifold 3 X)

include hp hr hnc in
omit [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] in
/-- **A crossed piece** is a rectangle between the places of two faces that are not adjacent, with
two arcs. -/
theorem exists_rectangle_of_crossed {t : W}
    (ht : t ∈ connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v)
    (htS : p t ∈ c.C.surface) (hts : p t ∈ m.sides) :
    IsCompact (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v) ∧
    ∃ a b : F, a ≠ b ∧ ¬ D.Adj a b ∧
      st.place a ∪ st.place b ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w ∧
      connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v ∩
        web D st.place st.link univ ⊆ st.place a ∪ st.place b ∧
      (∀ z ∈ (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v) \
            web D st.place st.link univ, p z ∈ c.C.surface →
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a).Nonempty ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b).Nonempty) ∧
      ∃ z ∈ (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v) \
          web D st.place st.link univ,
        ∃ z' ∈ (connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v) \
          web D st.place st.link univ,
        p z ∈ c.C.surface ∧ p z' ∈ c.C.surface ∧
        z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z ∧
        ∀ s ∈ connectedComponentIn (p ⁻¹' m.cusp) w ∩ c.C.region hp w₀ v, p s ∈ c.C.surface →
          s ∈ connectedComponentIn (p ⁻¹' c.C.surface) z ∨
            s ∈ connectedComponentIn (p ⁻¹' c.C.surface) z' := by
  have hcs := c.cusp_sides W p hp w
    ((connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨t, ht.1⟩) hnc
  set P := connectedComponentIn (p ⁻¹' m.cusp) w
  set K := P ∩ c.C.region hp w₀ v
  have hcusp : ∀ {s}, s ∈ P → p s ∈ m.cusp :=
    fun hs => connectedComponentIn_subset (p ⁻¹' m.cusp) w hs
  obtain ⟨u, hu, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ v
  have hcross := (c.crossing W p hp u w hu ((connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1
    ⟨t, ht.1⟩)).2
  rw [hR, c.C.closure_pieceSet_compl hp w₀ v] at hcross
  obtain ⟨hcomp, hlines, htwo, hend, hsides⟩ := hcross ⟨t, ⟨ht, hts⟩, htS⟩
  -- an arc of the surface in the piece is an arc of the region between two sides
  have harc : ∀ {s}, s ∈ K → p s ∈ c.C.surface →
      connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s ⊆ K ∧
      ∃ z ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s,
        z ∉ web D st.place st.link univ := by
    intro s hs hsS
    set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s
    have hZK : Z ⊆ K := by
      refine subset_inter ?_ ?_
      · show _ ⊆ connectedComponentIn (p ⁻¹' m.cusp) w
        rw [connectedComponentIn_eq hs.1]
        exact connectedComponentIn_mono s (preimage_mono inter_subset_right)
      · obtain ⟨h, -⟩ | ⟨e, he, hev⟩ := (c.C.mem_region_iff hp w₀).1 hs.2
        · exact absurd hsS h
        refine (connectedComponentIn_mono s (preimage_mono inter_subset_left)).trans ?_
        rw [c.C.connectedComponentIn_preimage_surface hp w₀ hsS, he.2]
        exact c.C.pieceSet_subset_region hp w₀ hev
    obtain ⟨e₁, e₂, heq, hdist⟩ := (c.span W p hp s ⟨hsS, hcusp hs.1⟩).resolve_left fun h =>
      hlines s ⟨hs, hsS⟩ (h.mono_right (preimage_mono subset_union_left))
    have h₁ : e₁ ∈ Z ∩ p ⁻¹' m.sides := heq.symm ▸ mem_insert e₁ {e₂}
    have h₂ : e₂ ∈ Z ∩ p ⁻¹' m.sides := heq.symm ▸ mem_insert_of_mem e₁ rfl
    have h12 : e₁ ≠ e₂ := fun h => hdist (congrArg _ h)
    obtain ⟨z, hz, hz₂, hz₁⟩ := isPreconnected_connectedComponentIn {e₂}ᶜ {e₁}ᶜ
      isOpen_compl_singleton isOpen_compl_singleton
      (fun x _ => (em (x = e₂)).symm.imp id fun h => fun h' => h12 (h'.symm.trans h))
      ⟨e₁, h₁.1, h12⟩ ⟨e₂, h₂.1, Ne.symm h12⟩
    refine ⟨hZK, z, hz, fun h => ?_⟩
    have : z ∈ Z ∩ p ⁻¹' m.sides := ⟨hz, hcs ⟨(hZK hz).1, st.web_subset univ h⟩⟩
    rw [heq] at this
    exact this.elim hz₁ hz₂
  -- the faces at the ends of an arc
  have hends : ∀ {s}, s ∈ K \ web D st.place st.link univ → p s ∈ c.C.surface →
      ∃ a b za zb, a ≠ b ∧ ¬ D.Adj a b ∧
        za ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s ∩ p ⁻¹' m.sides ∧
        zb ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) s ∩ p ⁻¹' m.sides ∧
        za ∈ st.place a ∧ zb ∈ st.place b := by
    intro s hs hsS
    obtain ⟨-, a, b, za, zb, hab, hnadj, heq, ha, hb⟩ := c.exists_crossing_ends st hp hr
      ⟨hs.1.1, hs.2⟩ hsS (c.rim_arc W p hp s ⟨hsS, hcusp hs.1.1⟩).1 (hlines s ⟨hs.1, hsS⟩)
    exact ⟨a, b, za, zb, hab, hnadj, heq.symm ▸ mem_insert za {zb},
      heq.symm ▸ mem_insert_of_mem za rfl, ha.1, hb.1⟩
  obtain ⟨z, hzZ, hzw⟩ := (harc ht htS).2
  have hzK : z ∈ K := (harc ht htS).1 hzZ
  have hzS : p z ∈ c.C.surface :=
    (connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) t hzZ).1
  obtain ⟨a, b, za, zb, hab, hnadj, hza, hzb, ha, hb⟩ := hends ⟨hzK, hzw⟩ hzS
  have hsidecomp : ∀ {u : F} {x y : W}, x ∈ st.place u → p x ∈ m.sides →
      y ∈ connectedComponentIn (p ⁻¹' m.sides) x → y ∈ st.place u := by
    intro u x y hx hxs hy
    obtain ⟨u', hu'⟩ := st.exists_side x hxs
    obtain rfl : u = u' := by_contra fun h => (st.disjoint_place u u' h).notMem_of_mem_left hx
      (hu' ▸ mem_connectedComponentIn hxs)
    exact hu' ▸ hy
  have hzaK : za ∈ K := (harc hzK hzS).1 hza.1
  have hzbK : zb ∈ K := (harc hzK hzS).1 hzb.1
  -- all sides there are those two
  have hall : ∀ {x}, x ∈ K → p x ∈ m.sides → x ∈ st.place a ∪ st.place b := fun {x} hx hxs => by
    rcases hsides za ⟨hzaK, hza.2⟩ zb ⟨hzbK, hzb.2⟩ x ⟨hx, hxs⟩ with h | h | h
    · exact absurd (hsidecomp ha hza.2 h) ((st.disjoint_place b a hab.symm).notMem_of_mem_left hb)
    · exact .inl (hsidecomp ha hza.2 h)
    · exact .inr (hsidecomp hb hzb.2 h)
  refine ⟨hcomp, a, b, hab, hnadj, ?_, fun x ⟨hx, hxw⟩ => hall hx
    (hcs ⟨hx.1, st.web_subset univ hxw⟩), fun s hs hsS => ?_, ?_⟩
  · refine union_subset ((st.place_subset_sides c ha hza.2).trans ?_)
      ((st.place_subset_sides c hb hzb.2).trans ?_)
    · rw [← connectedComponentIn_eq hzaK.1]
    · rw [← connectedComponentIn_eq hzbK.1]
  · obtain ⟨a', b', za', zb', hne, -, hza', hzb', ha', hb'⟩ := hends hs hsS
    have h₁ := hall ((harc hs.1 hsS).1 hza'.1) hza'.2
    have h₂ := hall ((harc hs.1 hsS).1 hzb'.1) hzb'.2
    have key : ∀ {u u' x}, x ∈ st.place u → x ∈ st.place u' → u = u' := fun h h' =>
      by_contra fun e => (st.disjoint_place _ _ e).notMem_of_mem_left h h'
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd ((key ha' h₁).trans (key hb' h₂).symm) hne
    · exact ⟨⟨za', hza'.1, h₁⟩, zb', hzb'.1, h₂⟩
    · exact ⟨⟨zb', hzb'.1, h₂⟩, za', hza'.1, h₁⟩
    · exact absurd ((key ha' h₁).trans (key hb' h₂).symm) hne
  -- one arc would leave an end in the patterned part
  obtain ⟨s', hs', hne⟩ : ∃ s' ∈ K ∩ p ⁻¹' c.C.surface,
      s' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z := by
    by_contra hno
    push Not at hno
    obtain ⟨q, hq, hqp, hqn⟩ := hend z ⟨hzK, hzS⟩ hno
    refine hqn (.inl (hcs ⟨?_, hqp⟩))
    exact (Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      (c.isClosed_cusp.preimage hp.isCoveringMap.continuous) w).closure_subset_iff.2
        (fun _ hy => hy.1.1) hq
  obtain ⟨z', hz'Z, hz'w⟩ := (harc hs'.1 hs'.2).2
  have hz'K : z' ∈ K := (harc hs'.1 hs'.2).1 hz'Z
  have hz'c : z' ∈ connectedComponentIn (p ⁻¹' c.C.surface) s' :=
    connectedComponentIn_mono s' (preimage_mono inter_subset_left) hz'Z
  have hne' : z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z := fun h => hne <| by
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hz'c]
    exact mem_connectedComponentIn hs'.2
  have hz'S : p z' ∈ c.C.surface := connectedComponentIn_subset (p ⁻¹' c.C.surface) s' hz'c
  exact ⟨z, ⟨hzK, hzw⟩, z', ⟨hz'K, hz'w⟩, hzS, hz'S, hne', fun s hs hsS =>
    (htwo z ⟨hzK, hzS⟩ z' ⟨hz'K, hz'S⟩ s ⟨hs, hsS⟩).resolve_left hne'⟩

end Manifold3.Pattern.Cut

end
