/-
The ends of a crossed cell.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Cocompact
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossedCells
import Canon.Lemmas.Combinatorics.AcyclicLeaves

/-!
# The ends of a crossed cell

The lifted pieces that a crossed cell meets are finitely many and form part of the tree, each
bordered by at most two of its arcs.  Beside an end of the rectangle of a piece with one arc the
cusp part is a subsurface, so there one of the two faces off the traces has its place, for else a
whole part off the traces would be in the closure of the region, with four faces of its own.  Each
of the two faces is at one vertex alone and the part of the tree has two leaves, so a piece has
either one arc and one of the faces, or two arcs and neither face.

## Main results

* `Manifold3.Pattern.Cut.exists_face_of_one_arc`: an end piece has a face off the traces.
* `Manifold3.Pattern.Cut.crossed_piece_cases`: one arc and one face, or two arcs and none.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p) (w₀ : W)
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [LocallyConnectedSpace m.sides] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hX : IsTopologicalManifold 3 X)

omit [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
include hX in
/-- A face off the traces is at one vertex only. -/
theorem eq_of_mem_vertexSet_of_disjoint {u : F} (hu : Disjoint (st.place u) (p ⁻¹' m.traces))
    {v v' : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : v ∈ c.C.vertexSet hp w₀ (st.place u))
    (hv' : v' ∈ c.C.vertexSet hp w₀ (st.place u)) : v = v' := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨t, ht, htv⟩ := hv
  obtain ⟨t', ht', htv'⟩ := hv'
  obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ (st.isPreconnected_place u)
    (disjoint_left.2 fun z hz => c.notMem_surface hb
      ⟨st.place_subset u hz, hu.notMem_of_mem_left hz⟩) ht
  have huniq : ∀ {z : W} {w}, z ∈ st.place u → z ∈ c.C.region hp w₀ w → w = k := by
    intro z w hz hzw
    rcases (c.C.mem_region_iff hp w₀).1 hzw with ⟨_, h⟩ | ⟨e, he, -⟩
    · exact h.symm.trans (hk hz).2
    · exact absurd he.1 (hk hz).1
  exact (huniq ht htv).trans (huniq ht' htv').symm

variable {r : Set W} (hr : r ∈ regions p D st.place st.link) {a x b y : F} {z₀ : W}
  (hcell : IsCellRegion D st.place st.link {a, x, b, y} r) (hsq : IsSquare D a x b y)
  (hab : st.place a ∪ st.place b ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) z₀)

include hp hX hcell hsq hab in
omit [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- Off surface and sides the frontier of a crossed cell is at the faces off the traces. -/
theorem exists_face_of_mem_frontier {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {t : W}
    (ht : t ∈ closure r) (htr : t ∉ r) (htv : t ∈ hp.pieceSet w₀ v) (hts : p t ∉ m.sides) :
    v ∈ c.C.vertexSet hp w₀ (st.place x) ∨ v ∈ c.C.vertexSet hp w₀ (st.place y) := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have htreg : t ∈ c.C.region hp w₀ v := .inl htv
  have hplace : ∀ {u}, u ∈ ({a, x, b, y} : Set F) → t ∈ st.place u →
      v ∈ c.C.vertexSet hp w₀ (st.place x) ∨ v ∈ c.C.vertexSet hp w₀ (st.place y) := by
    rintro u (rfl | rfl | rfl | rfl) hu
    exacts [absurd (hab (.inl hu)).1 hts, .inl ⟨t, hu, htreg⟩, absurd (hab (.inr hu)).1 hts,
      .inr ⟨t, hu, htreg⟩]
  rcases hcell.frontier_subset ⟨ht, htr⟩ with h | h
  · obtain ⟨u, hu, htu⟩ := mem_iUnion₂.1 h
    exact hplace hu htu
  simp only [mem_iUnion] at h
  obtain ⟨u, hu, u', hu', hadj, hl⟩ := h
  by_cases h₁ : t ∈ st.place u
  · exact hplace hu h₁
  by_cases h₂ : t ∈ st.place u'
  · exact hplace hu' h₂
  obtain ⟨-, hvu, hvu'⟩ := c.link_subset_region hp w₀ st hb hadj
    ⟨hl, fun h => h.elim h₁ h₂⟩ htv.1 htreg
  rcases hu with rfl | rfl | rfl | rfl
  · rcases hu' with rfl | rfl | rfl | rfl
    exacts [absurd hadj (SimpleGraph.irrefl D), .inl hvu', absurd hadj hsq.2.2.2.2.2.2.1,
      .inr hvu']
  · exact .inl hvu
  · rcases hu' with rfl | rfl | rfl | rfl
    exacts [absurd hadj.symm hsq.2.2.2.2.2.2.1, .inl hvu', absurd hadj (SimpleGraph.irrefl D),
      .inr hvu']
  · exact .inr hvu

variable (hoff : Disjoint (st.place x ∪ st.place y) (p ⁻¹' m.traces)) (hz₀ : z₀ ∈ r)
  (hz₀S : p z₀ ∈ c.C.surface)
  (hgates : ∀ z ∈ r, p z ∈ c.C.surface → z ∈ connectedComponentIn (p ⁻¹' m.cusp) z₀ ∧
    (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place a).Nonempty ∧
    (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z ∩ st.place b).Nonempty)

include hp hX hr hab hgates in
omit [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- Where a crossing arc borders a piece of the cusp component an arc of the region does. -/
theorem exists_arc_of_mem {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hQr : (connectedComponentIn (p ⁻¹' m.cusp) z₀ ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned ⊆ r)
    {z : W} (hzr : z ∈ r) (hzS : p z ∈ c.C.surface) (hzv : z ∈ c.C.region hp w₀ v) {t : W}
    (htP : t ∈ connectedComponentIn (p ⁻¹' m.cusp) z₀) (htv : t ∈ c.C.region hp w₀ v)
    (htS : p t ∈ c.C.surface) :
    ∃ t' ∈ r, p t' ∈ c.C.surface ∧ t' ∈ c.C.region hp w₀ v ∧
      t' ∈ connectedComponentIn (p ⁻¹' c.C.surface) t := by
  obtain ⟨u, hu, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ v
  have hz₀c : p z₀ ∈ m.cusp := (connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨t, htP⟩
  have hcross := (c.crossing W p hp u z₀ hu hz₀c).2
  rw [hR, c.C.closure_pieceSet_compl hp w₀ v] at hcross
  have hZS : ∀ {w : W}, connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w ⊆
      connectedComponentIn (p ⁻¹' c.C.surface) w :=
    fun {w} => connectedComponentIn_mono w (preimage_mono inter_subset_left)
  have hreg : ∀ {w : W}, p w ∈ c.C.surface → w ∈ c.C.region hp w₀ v →
      connectedComponentIn (p ⁻¹' c.C.surface) w ⊆ c.C.region hp w₀ v := by
    intro w hwS hw
    obtain ⟨h, -⟩ | ⟨e, he, hev⟩ := (c.C.mem_region_iff hp w₀).1 hw
    · exact absurd hwS h
    · rw [c.C.connectedComponentIn_preimage_surface hp w₀ hwS, he.2]
      exact c.C.pieceSet_subset_region hp w₀ hev
  obtain ⟨za, hzaZ, hza⟩ := (hgates z hzr hzS).2.1
  have hzZ : p z ∈ m.cusp :=
    connectedComponentIn_subset (p ⁻¹' m.cusp) z₀ (hgates z hzr hzS).1
  have hne := (hcross ⟨za, ⟨⟨(hab (.inl hza)).2, hreg hzS hzv (hZS hzaZ)⟩, (hab (.inl hza)).1⟩,
    (connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z hzaZ).1⟩).2.1 t
      ⟨⟨htP, htv⟩, htS⟩
  have htc : t ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    ⟨htS, connectedComponentIn_subset (p ⁻¹' m.cusp) z₀ htP⟩
  obtain ⟨e₁, e₂, heq, hdist⟩ := (c.span W p hp t htc).resolve_left fun h =>
    hne (h.mono_right (preimage_mono subset_union_left))
  set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) t
  have h₁ : e₁ ∈ Z := (heq.symm ▸ mem_insert e₁ {e₂} :
    e₁ ∈ Z ∩ p ⁻¹' m.sides).1
  have h₂ : e₂ ∈ Z := (heq.symm ▸ mem_insert_of_mem e₁ rfl :
    e₂ ∈ Z ∩ p ⁻¹' m.sides).1
  have h12 : e₁ ≠ e₂ := fun h => hdist (congrArg _ h)
  obtain ⟨t', ht', htne₂, htne₁⟩ := isPreconnected_connectedComponentIn {e₂}ᶜ {e₁}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton
    (fun w _ => (em (w = e₂)).symm.imp id fun h => fun h' => h12 (h'.symm.trans h))
    ⟨e₁, h₁, h12⟩ ⟨e₂, h₂, Ne.symm h12⟩
  have ht's : p t' ∉ m.sides := fun h => by
    have : t' ∈ Z ∩ p ⁻¹' m.sides := ⟨ht', h⟩
    rw [heq] at this
    exact this.elim htne₁ htne₂
  have ht'c := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) t ht'
  have ht'n : p t' ∉ m.patterned := fun h => ht's (c.rim_frontier ⟨ht'c, h⟩)
  have ht'P : t' ∈ connectedComponentIn (p ⁻¹' m.cusp) z₀ :=
    (connectedComponentIn_eq htP).ge (connectedComponentIn_mono t
      (preimage_mono inter_subset_right) ht')
  have ht'v : t' ∈ c.C.region hp w₀ v := hreg htS htv (hZS ht')
  refine ⟨t', by_contra fun hn => ht'n ?_, ht'c.1, ht'v, hZS ht'⟩
  have hcl : t' ∈ closure r := by
    refine closure_mono hQr ?_
    rw [connectedComponentIn_eq ht'P]
    exact c.mem_closure_cuspPiece hp w₀ hX (c.cusp_subset ht'c.2) ht'n ht'v
  exact st.web_subset univ ((st.regions_frontier hp hX hr).2 ⟨hcl, hn⟩)

include hp hX hr hcell hsq hab hz₀ hz₀S hgates in
omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **An end piece has a face off the traces.** -/
theorem exists_face_of_one_arc {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hv : (r ∩ hp.pieceSet w₀ v).Nonempty) {z : W} (hzr : z ∈ r) (hzS : p z ∈ c.C.surface)
    (hzv : z ∈ c.C.region hp w₀ v)
    (hone : ∀ z' ∈ r, p z' ∈ c.C.surface → z' ∈ c.C.region hp w₀ v →
      z' ∈ connectedComponentIn (p ⁻¹' c.C.surface) z) :
    v ∈ c.C.vertexSet hp w₀ (st.place x) ∨ v ∈ c.C.vertexSet hp w₀ (st.place y) := by
  have := hX.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph.locallyConnectedSpace
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hcont := hp.isCoveringMap.continuous
  by_contra hno
  obtain ⟨y₀, hy₀⟩ := hv
  obtain ⟨-, -, hQr⟩ := c.piece_eq_component st hp hX hr w₀ hz₀ hz₀S
    (fun z h h' => (hgates z h h').1) hy₀
  set P := connectedComponentIn (p ⁻¹' m.cusp) z₀
  set Q := (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned
  have hz₀c : p z₀ ∈ m.cusp := (connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨z, (hgates z hzr hzS).1⟩
  obtain ⟨u, hu, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ v
  have hcross := (c.crossing W p hp u z₀ hu hz₀c).2
  rw [hR, c.C.closure_pieceSet_compl hp w₀ v] at hcross
  obtain ⟨za, hzaZ, hza⟩ := (hgates z hzr hzS).2.1
  have hzav : za ∈ c.C.region hp w₀ v := by
    obtain ⟨h, -⟩ | ⟨e, he, hev⟩ := (c.C.mem_region_iff hp w₀).1 hzv
    · exact absurd hzS h
    refine c.C.pieceSet_subset_region hp w₀ hev ?_
    have h := connectedComponentIn_mono z (preimage_mono inter_subset_left) hzaZ
    rwa [c.C.connectedComponentIn_preimage_surface hp w₀ hzS, he.2] at h
  have hzaS := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z hzaZ
  have hzat : p za ∈ m.traces := c.rim_subset ⟨hzaS.1, c.cusp_subset hzaS.2⟩
  obtain ⟨q, hqQ, hqpat, hqn⟩ :=
    (hcross ⟨za, ⟨⟨(hab (.inl hza)).2, hzav⟩, (hab (.inl hza)).1⟩, hzaS.1⟩).2.2.2.1 z
      ⟨⟨(hgates z hzr hzS).1, hzv⟩, hzS⟩ fun t ⟨⟨htP, htv⟩, htS⟩ => by
        obtain ⟨t', ht'r, ht'S, ht'v, ht't⟩ := c.exists_arc_of_mem st hp w₀ hX hr hab hgates
          hQr hzr hzS hzv htP htv htS
        rw [connectedComponentIn_eq (hone t' ht'r ht'S ht'v), ← connectedComponentIn_eq ht't]
        exact mem_connectedComponentIn htS
  -- the point at the end of the rectangle
  have hqs : p q ∉ m.sides := fun h => hqn (.inl h)
  have hqS : p q ∉ c.C.surface := fun h => hqn (.inr h)
  have hqr : q ∈ closure r := closure_mono hQr hqQ
  have hqc : p q ∈ m.cusp :=
    closure_minimal (fun t ht => connectedComponentIn_subset (p ⁻¹' m.cusp) z₀ ht.1.1)
      (c.isClosed_cusp.preimage hcont) hqQ
  have hqv : q ∈ hp.pieceSet w₀ v := by
    rcases (c.C.mem_region_iff hp w₀).1 (closure_minimal (fun t ht => (.inl ht.1.2 :
      t ∈ c.C.region hp w₀ v)) (c.C.isClosed_region hp w₀ v) hqQ) with ⟨h, h'⟩ | ⟨e, he, -⟩
    · exact ⟨h, h'⟩
    · exact absurd he.1 hqS
  by_cases hqin : q ∈ r
  swap
  · exact hno (c.exists_face_of_mem_frontier st hp w₀ hX hcell hsq hab hqr hqin hqv hqs)
  obtain ⟨w, -, rfl⟩ := id hr
  set A := p ⁻¹' boundary 3 X \ web D st.place st.link univ
  have hqA : q ∈ A := connectedComponentIn_subset A w hqin
  have hqt : p q ∉ m.traces := fun h => hqA.2 (st.mem_web_of_traces ⟨h, hqpat⟩)
  -- lifted small neighbourhoods on the frontier of the cusp part
  have hlift : ∀ t : W, p t ∈ m.cusp ∩ m.patterned → ∀ U ∈ 𝓝 t, ∃ N ∈ 𝓝 t, N ⊆ U ∧
      IsPreconnected (N ∩ p ⁻¹' (boundary 3 X \ m.cusp)) := by
    intro t ht U hU
    obtain ⟨e, hte, he⟩ := hp.isCoveringMap.isLocalHomeomorph t
    have hV : e '' (e.source ∩ U) ∈ 𝓝 (p t) := by
      rw [he]
      exact e.image_mem_nhds hte (inter_mem (e.open_source.mem_nhds hte) hU)
    obtain ⟨N, hN, hNV, hNpre⟩ := c.outside_connected (p t) ht _ hV
    have hNt : N ⊆ e.target := hNV.trans (image_subset_iff.2 fun s hs => e.map_source hs.1)
    refine ⟨e.source ∩ p ⁻¹' N, inter_mem (e.open_source.mem_nhds hte)
      (hcont.continuousAt.preimage_mem_nhds hN), fun s ⟨hs, hsN⟩ => ?_, ?_⟩
    · obtain ⟨s', ⟨hs', hs'U⟩, heq⟩ := hNV hsN
      rw [he] at heq
      exact e.injOn hs' hs heq ▸ hs'U
    · have heq : e.source ∩ p ⁻¹' N ∩ p ⁻¹' (boundary 3 X \ m.cusp) =
          e.symm '' (N ∩ (boundary 3 X \ m.cusp)) := by
        ext s
        constructor
        · rintro ⟨⟨hs, hsN⟩, hsb⟩
          exact ⟨p s, ⟨hsN, hsb⟩, by rw [he]; exact e.left_inv hs⟩
        · rintro ⟨w', ⟨hwN, hwb⟩, rfl⟩
          have : p (e.symm w') = w' := by rw [he]; exact e.right_inv (hNt hwN)
          exact ⟨⟨e.map_target (hNt hwN), by rwa [mem_preimage, this]⟩, by rwa [mem_preimage, this]⟩
      rw [heq]
      exact hNpre.image _ (e.continuousOn_symm.mono (inter_subset_left.trans hNt))
  have hcl : ∀ {t : W}, p t ∈ m.patterned →
      t ∈ closure (p ⁻¹' (boundary 3 X \ m.cusp)) := fun ht => by
    rw [← hp.isCoveringMap.isLocalHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage hcont]
    exact ht
  set V := m.cusp ∪ m.traces
  have hVc : IsClosed (p ⁻¹' V) := (c.isClosed_cusp.union c.isClosed_trace).preimage hcont
  -- a point of the outside beside the end
  have hnear : ∀ᶠ t in 𝓝 q, t ∈ hp.pieceSet w₀ v ∧ p t ∉ m.traces ∧
      (p t ∈ boundary 3 X → t ∈ connectedComponentIn A w) := by
    obtain ⟨N, hN, hNr⟩ := st.regions_nhds hp c.isClosed_sides hX hr hqin
    filter_upwards [(c.C.isOpen_pieceSet_compl hp w₀ v).mem_nhds hqv, hN,
      (c.isClosed_trace.preimage hcont).isOpen_compl.mem_nhds hqt,
      (st.isClosed_web hp c.isClosed_sides).isOpen_compl.mem_nhds hqA.2] with t h1 h2 h3 h4
    exact ⟨h1, h3, fun h => hNr ⟨h2, h, h4⟩⟩
  obtain ⟨N₀, hN₀, hN₀sub, hN₀pre⟩ := hlift q ⟨hqc, hqpat⟩ _ hnear
  obtain ⟨y₁, hy₁N, hy₁o⟩ := mem_closure_iff_nhds.1 (hcl hqpat) N₀ hN₀
  set O := connectedComponentIn (p ⁻¹' boundary 3 X \ p ⁻¹' V) y₁
  have hy₁ : y₁ ∈ p ⁻¹' boundary 3 X \ p ⁻¹' V :=
    ⟨hy₁o.1, fun h => h.elim hy₁o.2 (hN₀sub hy₁N).2.1⟩
  have hOsub : O ⊆ p ⁻¹' boundary 3 X \ p ⁻¹' V := connectedComponentIn_subset _ _
  have hOv : O ⊆ hp.pieceSet w₀ v := by
    obtain ⟨k, hk⟩ := c.C.exists_subset_pieceSet_compl hp w₀ isPreconnected_connectedComponentIn
      (disjoint_left.2 fun t ht h => (hOsub ht).2 (.inr (c.rim_subset ⟨h, (hOsub ht).1⟩)))
      (mem_connectedComponentIn hy₁)
    obtain ⟨h, h'⟩ := hk (mem_connectedComponentIn hy₁)
    exact (show k = v from h'.symm.trans (hN₀sub hy₁N).1.2) ▸ hk
  -- it stays in the region, for it meets no face of the cell
  have hOr : O ⊆ connectedComponentIn A w := by
    intro t ht
    by_contra htr
    obtain ⟨s', hs', hs'U, hs'V⟩ := (isPreconnected_connectedComponentIn :
        IsPreconnected O)
      (interior (connectedComponentIn A w ∪ (p ⁻¹' boundary 3 X)ᶜ))
      (closure (connectedComponentIn A w))ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun s hs => by
        by_cases h : s ∈ closure (connectedComponentIn A w)
        · by_cases hsr : s ∈ connectedComponentIn A w
          · obtain ⟨N, hN, hNr⟩ := st.regions_nhds hp c.isClosed_sides hX hr hsr
            refine .inl (mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem hN
              ((st.isClosed_web hp c.isClosed_sides).isOpen_compl.mem_nhds
                (connectedComponentIn_subset A w hsr).2)) fun s' hs' => ?_))
            exact (em (s' ∈ p ⁻¹' boundary 3 X)).imp (fun h => hNr ⟨hs'.1, h, hs'.2⟩) id
          · exact absurd (c.exists_face_of_mem_frontier st hp w₀ hX hcell hsq hab h hsr (hOv hs)
              fun hs' => (hOsub hs).2 (.inl (c.sides_subset hs'))) hno
        · exact .inr h)
      ⟨y₁, mem_connectedComponentIn hy₁, mem_interior_iff_mem_nhds.2 <| by
        have hy₁r : y₁ ∈ connectedComponentIn A w := (hN₀sub hy₁N).2.2 hy₁o.1
        obtain ⟨N, hN, hNr⟩ := st.regions_nhds hp c.isClosed_sides hX hr hy₁r
        exact mem_of_superset (inter_mem hN
          ((st.isClosed_web hp c.isClosed_sides).isOpen_compl.mem_nhds
            (connectedComponentIn_subset A w hy₁r).2)) fun s hs =>
          (em (s ∈ p ⁻¹' boundary 3 X)).imp (fun h => hNr ⟨hs.1, h, hs.2⟩) id⟩
      ⟨t, ht, fun h => hno (c.exists_face_of_mem_frontier st hp w₀ hX hcell hsq hab h htr
        (hOv ht) fun h' => (hOsub ht).2 (.inl (c.sides_subset h')))⟩
    rcases interior_subset hs'U with h | h
    · exact hs'V (subset_closure h)
    · exact h (hOsub hs').1
  -- so the part off the traces at the end is in the closure of the region
  set T := connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) q
  have hTsub : T ⊆ p ⁻¹' (m.patterned \ m.traces) := connectedComponentIn_subset _ _
  have hqO : q ∈ closure O := by
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨N, hN, hNU, -⟩ := hlift q ⟨hqc, hqpat⟩ U hU
    obtain ⟨s, ⟨hsN, hsN₀⟩, hso⟩ := mem_closure_iff_nhds.1 (hcl hqpat) _ (inter_mem hN hN₀)
    exact ⟨s, hNU hsN, hN₀pre.subset_connectedComponentIn
      (F := p ⁻¹' boundary 3 X \ p ⁻¹' V) (x := y₁) ⟨hy₁N, hy₁o⟩
      (fun k hk => ⟨hk.2.1, fun h => h.elim hk.2.2 (hN₀sub hk.1).2.1⟩) ⟨hsN₀, hso⟩⟩
  have hstep : ∀ t ∈ T, t ∈ closure O → ∀ᶠ k in 𝓝 t, k ∈ T → k ∈ closure O := by
    intro t ht htO
    have htt : p t ∉ m.traces := (hTsub ht).2
    by_cases htc : p t ∈ m.cusp
    · obtain ⟨N, hN, hNsub, hNpre⟩ := hlift t ⟨htc, (hTsub ht).1⟩ _
        ((c.isClosed_trace.preimage hcont).isOpen_compl.mem_nhds htt)
      obtain ⟨s, hsN, hsO⟩ := mem_closure_iff_nhds.1 htO N hN
      have hsub : N ∩ p ⁻¹' (boundary 3 X \ m.cusp) ⊆ O := by
        show _ ⊆ connectedComponentIn _ y₁
        rw [connectedComponentIn_eq hsO]
        exact hNpre.subset_connectedComponentIn
          ⟨hsN, (hOsub hsO).1, fun h => (hOsub hsO).2 (.inl h)⟩
          fun k hk => ⟨hk.2.1, fun h => h.elim hk.2.2 (hNsub hk.1)⟩
      filter_upwards [interior_mem_nhds.2 hN] with k hk hkT
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨i, ⟨hiU, hiN⟩, hio⟩ := mem_closure_iff_nhds.1 (hcl (hTsub hkT).1) _
        (inter_mem hU (isOpen_interior.mem_nhds hk))
      exact ⟨i, hiU, hsub ⟨interior_subset hiN, hio⟩⟩
    · have htB : t ∈ p ⁻¹' boundary 3 X :=
        closure_minimal sdiff_subset hb (hTsub ht).1
      have htO' : t ∈ O := by_contra fun h =>
        ((closure_connectedComponentIn_diff_subset (hb.preimage hcont) (p ⁻¹' V) y₁).2
          ⟨htO, h⟩).elim htc htt
      obtain ⟨N, hN, hNO⟩ := exists_nhds_inter_subset_connectedComponentIn_diff hVc htO'
      filter_upwards [hN] with k hk hkT
      exact subset_closure (hNO ⟨hk, closure_minimal sdiff_subset hb (hTsub hkT).1⟩)
  have hTO : T ⊆ closure O := by
    intro t ht
    by_contra htn
    obtain ⟨k, hk, hkU, hkV⟩ := (isPreconnected_connectedComponentIn : IsPreconnected T)
      (interior {k | k ∈ T → k ∈ closure O}) (closure O)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl
      (fun k hk => by
        by_cases h : k ∈ closure O
        · exact .inl (mem_interior_iff_mem_nhds.2 (hstep k hk h))
        · exact .inr h)
      ⟨q, mem_connectedComponentIn ⟨hqpat, hqt⟩, mem_interior_iff_mem_nhds.2
        (hstep q (mem_connectedComponentIn ⟨hqpat, hqt⟩) hqO)⟩ ⟨t, ht, htn⟩
    exact hkV (interior_subset hkU hk)
  obtain ⟨f₁, f₂, f₃, f₄, hiso, hin⟩ := st.spare q ⟨hqpat, hqt⟩
  have hmem : ∀ {f}, f = f₁ ∨ f = f₂ ∨ f = f₃ ∨ f = f₄ → f = x ∨ f = y := by
    intro f hf
    obtain ⟨t, htf⟩ := st.place_nonempty f
    have htT := hin f hf htf
    rcases st.mem_of_mem_closure_region hr hcell htf (closure_mono hOr (hTO htT)) with
      rfl | rfl | rfl | rfl
    · exact absurd hzat (hTsub (hin _ hf hza)).2
    · exact .inl rfl
    · obtain ⟨zb, hzbZ, hzb⟩ := (hgates z hzr hzS).2.2
      have h := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z hzbZ
      exact absurd (c.rim_subset ⟨h.1, c.cusp_subset h.2⟩) (hTsub (hin _ hf hzb)).2
    · exact .inr rfl
  obtain ⟨h12, h23, -, -, h13, -⟩ := hiso.1
  rcases hmem (f := f₁) (.inl rfl) with rfl | rfl <;>
    rcases hmem (f := f₂) (.inr (.inl rfl)) with rfl | rfl <;>
    rcases hmem (f := f₃) (.inr (.inr (.inl rfl))) with rfl | rfl
  all_goals first
    | exact h12.ne rfl
    | exact h23.ne rfl
    | exact h13 rfl

include hp hX hr hcell hsq hab hoff hz₀ hz₀S hgates in
/-- **The pieces of a crossed cell.**  In a lifted piece it is bordered either by one arc and has
one of the faces off the traces there, or by two arcs and has neither. -/
theorem crossed_piece_cases {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hv : (r ∩ hp.pieceSet w₀ v).Nonempty) :
    ∃ z ∈ r, p z ∈ c.C.surface ∧ z ∈ c.C.region hp w₀ v ∧
      ((∀ z' ∈ r, p z' ∈ c.C.surface → z' ∈ c.C.region hp w₀ v →
          z' ∈ connectedComponentIn (p ⁻¹' c.C.surface) z) ∧
        (v ∈ c.C.vertexSet hp w₀ (st.place x) ↔ v ∉ c.C.vertexSet hp w₀ (st.place y)) ∨
      ∃ z' ∈ r, p z' ∈ c.C.surface ∧ z' ∈ c.C.region hp w₀ v ∧
        z' ∉ connectedComponentIn (p ⁻¹' c.C.surface) z ∧
        (∀ t ∈ r, p t ∈ c.C.surface → t ∈ c.C.region hp w₀ v →
          t ∈ connectedComponentIn (p ⁻¹' c.C.surface) z ∨
            t ∈ connectedComponentIn (p ⁻¹' c.C.surface) z') ∧
        v ∉ c.C.vertexSet hp w₀ (st.place x) ∧ v ∉ c.C.vertexSet hp w₀ (st.place y)) := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  set V := {k | (r ∩ hp.pieceSet w₀ k).Nonempty}
  have hVfin : V.Finite := (c.C.finite_vertexSet_of_isCompact hp w₀ hcell.isCompact_closure).subset
    fun k ⟨t, ht, htk⟩ => ⟨t, subset_closure ht, .inl htk⟩
  have hgate : ∀ k ∈ V, ∃ z ∈ r, p z ∈ c.C.surface ∧ z ∈ c.C.region hp w₀ k := fun k ⟨t, ht⟩ =>
    (c.piece_eq_component st hp hX hr w₀ hz₀ hz₀S (fun z h h' => (hgates z h h').1) ht).2.1
  -- at an arc the pieces of both ends are in the region
  have hother : ∀ {k} {z}, z ∈ r → p z ∈ c.C.surface → z ∈ c.C.region hp w₀ k → ∃ e k',
      k' ∈ V ∧ (c.C.graph (p w₀)).Adj k k' ∧
        connectedComponentIn (p ⁻¹' c.C.surface) z = hp.pieceSet w₀ e ∧
        (c.C.minus e = k ∧ c.C.plus e = k' ∨ c.C.minus e = k' ∧ c.C.plus e = k) := by
    intro k z hz hzS hzk
    obtain ⟨h, -⟩ | ⟨e, he, hek⟩ := (c.C.mem_region_iff hp w₀).1 hzk
    · exact absurd hzS h
    have hmem : ∀ {k'}, c.C.minus e = k' ∨ c.C.plus e = k' → k' ∈ V := fun {k'} h => by
      obtain ⟨t, -, ht⟩ := mem_closure_iff_nhds.1 (c.mem_closure_region_piece st hp hX hr w₀
        c.isClosed_sides hz (c.C.pieceSet_subset_region hp w₀ h he)) _ univ_mem
      exact ⟨t, ht⟩
    have heq : connectedComponentIn (p ⁻¹' c.C.surface) z = hp.pieceSet w₀ e := by
      rw [c.C.connectedComponentIn_preimage_surface hp w₀ hzS, he.2]
    rcases hek with rfl | rfl
    · exact ⟨e, _, hmem (.inr rfl), c.C.adj_ends hloc e, heq, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, _, hmem (.inl rfl), (c.C.adj_ends hloc e).symm, heq, .inr ⟨rfl, rfl⟩⟩
  -- so a piece with one neighbour has one arc
  have hleaf : ∀ k ∈ V, (∀ i ∈ V, ∀ j ∈ V, (c.C.graph (p w₀)).Adj k i →
      (c.C.graph (p w₀)).Adj k j → i = j) → ∀ {z z'}, z ∈ r → p z ∈ c.C.surface →
      z ∈ c.C.region hp w₀ k → z' ∈ r → p z' ∈ c.C.surface → z' ∈ c.C.region hp w₀ k →
      z' ∈ connectedComponentIn (p ⁻¹' c.C.surface) z := by
    intro k _ h1 z z' hz hzS hzk hz' hzS' hzk'
    obtain ⟨e, i, hi, hki, heq, hends⟩ := hother hz hzS hzk
    obtain ⟨e', j, hj, hkj, heq', hends'⟩ := hother hz' hzS' hzk'
    obtain rfl := h1 i hi j hj hki hkj
    have : e = e' := by
      rcases hends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩
      · exact c.C.ends_injective hloc (h.trans g.symm) (h'.trans g'.symm)
      · exact absurd ⟨h.trans g'.symm, h'.trans g.symm⟩ (c.C.minus_ne_plus hloc e e')
      · exact absurd ⟨h.trans g'.symm, h'.trans g.symm⟩ (c.C.minus_ne_plus hloc e e')
      · exact c.C.ends_injective hloc (h.trans g.symm) (h'.trans g'.symm)
    rw [heq, this, ← heq']
    exact mem_connectedComponentIn hzS'
  have hface : ∀ k ∈ V, ∀ {z}, z ∈ r → p z ∈ c.C.surface → z ∈ c.C.region hp w₀ k →
      (∀ z' ∈ r, p z' ∈ c.C.surface → z' ∈ c.C.region hp w₀ k →
        z' ∈ connectedComponentIn (p ⁻¹' c.C.surface) z) →
      k ∈ c.C.vertexSet hp w₀ (st.place x) ∨ k ∈ c.C.vertexSet hp w₀ (st.place y) :=
    fun k hk {_} hz hzS hzk h => c.exists_face_of_one_arc st hp w₀ hX hr hcell hsq hab 
      hz₀ hz₀S hgates hk hz hzS hzk h
  obtain ⟨i, hi, j, hj, hij, hi1, hj1⟩ := (c.C.isTree_graph hloc).isAcyclic.exists_two_leaves
    hVfin ⟨v, hv⟩ fun k hk => by
      obtain ⟨z, hz, hzS, hzk⟩ := hgate k hk
      obtain ⟨-, k', hk', hadj, -⟩ := hother hz hzS hzk
      exact ⟨k', hk', hadj⟩
  have huniq : ∀ {u k k'}, (u = x ∨ u = y) → k ∈ c.C.vertexSet hp w₀ (st.place u) →
      k' ∈ c.C.vertexSet hp w₀ (st.place u) → k = k' := fun {u _ _} hu =>
    c.eq_of_mem_vertexSet_of_disjoint st hp w₀ hX <| by
      rcases hu with rfl | rfl
      exacts [hoff.mono_left subset_union_left, hoff.mono_left subset_union_right]
  have hends : ∀ k ∈ V, (∀ i' ∈ V, ∀ j' ∈ V, (c.C.graph (p w₀)).Adj k i' →
      (c.C.graph (p w₀)).Adj k j' → i' = j') →
      k ∈ c.C.vertexSet hp w₀ (st.place x) ∨ k ∈ c.C.vertexSet hp w₀ (st.place y) := by
    intro k hk h1
    obtain ⟨z, hz, hzS, hzk⟩ := hgate k hk
    exact hface k hk hz hzS hzk fun z' h h' h'' => hleaf k hk h1 hz hzS hzk h h' h''
  -- the two leaves take the two faces
  have hxy : ∀ k, k ∈ c.C.vertexSet hp w₀ (st.place x) ∨
      k ∈ c.C.vertexSet hp w₀ (st.place y) → k = i ∨ k = j := by
    intro k hk
    rcases hends i hi hi1 with hix | hiy <;> rcases hends j hj hj1 with hjx | hjy
    · exact absurd (huniq (.inl rfl) hix hjx) hij
    · exact hk.imp (fun h => huniq (.inl rfl) h hix) fun h => huniq (.inr rfl) h hjy
    · exact hk.symm.imp (fun h => huniq (.inr rfl) h hiy) fun h => huniq (.inl rfl) h hjx
    · exact absurd (huniq (.inr rfl) hiy hjy) hij
  obtain ⟨z, hz, hzS, hzv⟩ := hgate v hv
  refine ⟨z, hz, hzS, hzv, ?_⟩
  by_cases hone : ∀ z' ∈ r, p z' ∈ c.C.surface → z' ∈ c.C.region hp w₀ v →
      z' ∈ connectedComponentIn (p ⁻¹' c.C.surface) z
  · refine .inl ⟨hone, ⟨fun hx hy => ?_, fun hy => (hface v hv hz hzS hzv hone).resolve_right hy⟩⟩
    rcases hends i hi hi1 with hix | hiy <;> rcases hends j hj hj1 with hjx | hjy
    · exact hij (huniq (.inl rfl) hix hjx)
    · exact hij ((huniq (.inl rfl) hix hx).trans (huniq (.inr rfl) hy hjy))
    · exact hij ((huniq (.inr rfl) hiy hy).trans (huniq (.inl rfl) hx hjx))
    · exact hij (huniq (.inr rfl) hiy hjy)
  push Not at hone
  obtain ⟨z', hz', hzS', hzv', hne⟩ := hone
  refine .inr ⟨z', hz', hzS', hzv', hne, fun t ht htS htv => ?_, ?_⟩
  · obtain ⟨u, hu, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ v
    have hz₀c : p z₀ ∈ m.cusp :=
      (connectedComponentIn_nonempty_iff (F := p ⁻¹' m.cusp)).1 ⟨z, (hgates z hz hzS).1⟩
    have hcross := (c.crossing W p hp u z₀ hu hz₀c).2
    rw [hR, c.C.closure_pieceSet_compl hp w₀ v] at hcross
    obtain ⟨za, hzaZ, hza⟩ := (hgates z hz hzS).2.1
    have hzav : za ∈ c.C.region hp w₀ v := by
      obtain ⟨e, _, -, -, heq, hev⟩ := hother hz hzS hzv
      refine c.C.pieceSet_subset_region hp w₀ (e := e) ?_
        (heq ▸ connectedComponentIn_mono z (preimage_mono inter_subset_left) hzaZ)
      exact hev.imp And.left And.right
    have hE : ∀ {t}, t ∈ r → p t ∈ c.C.surface → t ∈ c.C.region hp w₀ v →
        t ∈ connectedComponentIn (p ⁻¹' m.cusp) z₀ ∩ c.C.region hp w₀ v ∩ p ⁻¹' c.C.surface :=
      fun h h' h'' => ⟨⟨(hgates _ h h').1, h''⟩, h'⟩
    exact ((hcross ⟨za, ⟨⟨(hab (.inl hza)).2, hzav⟩, (hab (.inl hza)).1⟩,
      (connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z hzaZ).1⟩).2.2.1 z
        (hE hz hzS hzv) z' (hE hz' hzS' hzv') t (hE ht htS htv)).resolve_left hne
  · refine not_or.1 fun h => hne ?_
    rcases hxy v h with rfl | rfl
    · exact hleaf v hi hi1 hz hzS hzv hz' hzS' hzv'
    · exact hleaf v hj hj1 hz hzS hzv hz' hzS' hzv'

end Manifold3.Pattern.Cut

end
