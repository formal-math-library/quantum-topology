/-
Cells crossed by a cut surface in a cusp.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CuspPieces
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift

/-!
# Crossed cells

A region of a cell that meets the lifted surface does so in arcs that cross one lifted cusp
component from the place of one face to that of another.  The cell is a square, the two faces are
opposite in it and are sides of the component, and the other two lie off the traces.  In each
lifted piece the region is one component of the lifted boundary off web and surface, and contains
what the component has there off the patterned part.

## Main results

* `Manifold3.Pattern.Cut.exists_crossed_square`: the shape of a crossed cell.
* `Manifold3.Pattern.Cut.piece_eq_component`: one component in each lifted piece.
* `Manifold3.Pattern.Cut.mem_closure_region_piece`: the surface is reached from both sides.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Manifold3.Pattern.Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} (c : Cut m m') (st : Stage m p G D) (hp : Canon.IsUniversalCover p)
  [T2Space X] [T2Space W] [LocallyPathConnectedSpace W] [LocallyCompactSpace W]
  [LocallyConnectedSpace m.sides] (hX : IsTopologicalManifold 3 X)
  {r : Set W} (hr : r ∈ regions p D st.place st.link)

include hp hr in
omit [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] in
/-- **A crossed cell is a square** with two opposite faces on the sides of the crossed cusp
component and two off the traces; every arc of the lifted surface in it crosses between the
two. -/
theorem exists_crossed_square {s : Set F} (hs : IsCell D s)
    (hcell : IsCellRegion D st.place st.link s r) {z : W} (hzr : z ∈ r)
    (hzS : p z ∈ c.C.surface) :
    ∃ a b x y : F, IsSquare D a x b y ∧ s = {a, x, b, y} ∧
      st.place a ∪ st.place b ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) z ∧
      Disjoint (st.place x ∪ st.place y) (p ⁻¹' m.traces) ∧
      ∀ z' ∈ r, p z' ∈ c.C.surface →
        z' ∈ connectedComponentIn (p ⁻¹' m.cusp) z ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ st.place a).Nonempty ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ st.place b).Nonempty ∧
        connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' \ p ⁻¹' m.sides ⊆ r := by
  have hrB : r ⊆ p ⁻¹' boundary 3 X \ web D st.place st.link univ := by
    obtain ⟨w, -, rfl⟩ := hr
    exact connectedComponentIn_subset _ _
  have hrim : ∀ {z'}, z' ∈ r → p z' ∈ c.C.surface → z' ∈ p ⁻¹' (c.C.surface ∩ m.cusp) :=
    fun hz' hS => ⟨hS, (c.notMem_patterned_of_rim st ⟨hS, (hrB hz').1⟩ (hrB hz').2).2⟩
  -- every arc of the surface in the region reaches sides
  have hcross : ∀ {z'}, z' ∈ r → p z' ∈ c.C.surface →
      ¬ Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z') (p ⁻¹' m.sides) := by
    intro z' hz' hS hd
    set Z := connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z'
    have hZr : Z ⊆ r := by
      obtain ⟨w, -, rfl⟩ := id hr
      rw [connectedComponentIn_eq hz']
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hrim hz' hS)) fun y hy => ?_
      have hyZ := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z' hy
      exact ⟨c.cusp_subset hyZ.2, fun h => hd.notMem_of_mem_left hy
        (c.rim_frontier ⟨hyZ, st.web_subset univ h⟩)⟩
    have hZc : IsClosed Z :=
      Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
        ((c.C.isCompact.isClosed.inter c.isClosed_cusp).preimage hp.isCoveringMap.continuous) z'
    exact ((c.rim_arc W p hp z' (hrim hz' hS)).2 hd).2
      (hcell.isCompact_closure.of_isClosed_subset hZc (hZr.trans subset_closure))
  have hgate : ∀ {z'}, z' ∈ r → p z' ∈ c.C.surface → ∃ a b : F, ∃ za zb : W, a ≠ b ∧
      ¬ D.Adj a b ∧ a ∈ s ∧ b ∈ s ∧
      za ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ st.place a ∧
      zb ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ st.place b ∧
      p za ∈ m.sides ∧ p za ∈ m.traces ∧ p zb ∈ m.traces ∧
      connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' \ p ⁻¹' m.sides ⊆ r := by
    intro z' hz' hS
    obtain ⟨hsub, a, b, za, zb, hab, hnadj, heq, ha, hb⟩ :=
      c.exists_crossing_ends st hp hr hz' hS (c.rim_arc W p hp z' (hrim hz' hS)).1 (hcross hz' hS)
    have ha' : za ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ p ⁻¹' m.sides :=
      heq.symm ▸ mem_insert za {zb}
    have hb' : zb ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ p ⁻¹' m.sides :=
      heq.symm ▸ mem_insert_of_mem za rfl
    have htr : ∀ {y}, y ∈ connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' →
        p y ∈ m.traces := fun hy =>
      have hy' := connectedComponentIn_subset (p ⁻¹' (c.C.surface ∩ m.cusp)) z' hy
      c.rim_subset ⟨hy'.1, c.cusp_subset hy'.2⟩
    exact ⟨a, b, za, zb, hab, hnadj, st.mem_of_mem_closure_region hr hcell ha.1 ha.2,
      st.mem_of_mem_closure_region hr hcell hb.1 hb.2, ⟨ha'.1, ha.1⟩, ⟨hb'.1, hb.1⟩,
      ha'.2, htr ha'.1, htr hb'.1, hsub⟩
  obtain ⟨a₀, b₀, za, zb, hab, hnadj, ha₀, hb₀, hza, hzb, -, hzat, hzbt, -⟩ := hgate hzr hzS
  rcases hs with ⟨A, B, E, hAB, hBE, hEA, rfl⟩ | ⟨A, B, E, H, hsq, rfl⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at ha₀ hb₀
    rcases ha₀ with rfl | rfl | rfl <;> rcases hb₀ with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab
        | exact absurd hAB hnadj | exact absurd hAB.symm hnadj
        | exact absurd hBE hnadj | exact absurd hBE.symm hnadj
        | exact absurd hEA hnadj | exact absurd hEA.symm hnadj
  -- the two faces of an arc meet the traces, so they are the opposite pair on the sides
  obtain ⟨P₀, hcases⟩ : ∃ P₀, (st.place A ∪ st.place E ⊆
        p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) P₀ ∧
        Disjoint (st.place B ∪ st.place H) (p ⁻¹' m.traces)) ∨
      (st.place B ∪ st.place H ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) P₀ ∧
        Disjoint (st.place A ∪ st.place E) (p ⁻¹' m.traces)) := by
    refine (st.square_cases A B E H hsq).resolve_left fun ⟨w, hw⟩ => ?_
    exact (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w
      (hw a₀ ha₀ hza.2)).2 hzat
  have main : ∀ {a b x y : F}, IsSquare D a x b y → ({A, B, E, H} : Set F) = {a, x, b, y} →
      st.place a ∪ st.place b ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) P₀ →
      Disjoint (st.place x ∪ st.place y) (p ⁻¹' m.traces) →
      ∀ z' ∈ r, p z' ∈ c.C.surface → z' ∈ connectedComponentIn (p ⁻¹' m.cusp) P₀ ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ st.place a).Nonempty ∧
        (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' ∩ st.place b).Nonempty ∧
        connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) z' \ p ⁻¹' m.sides ⊆ r := by
    intro a b x y _ hset hP hoff z' hz' hS
    obtain ⟨a', b', za', zb', hne, -, ha', hb', hza', hzb', -, hat, hbt, hsub⟩ := hgate hz' hS
    have hpair : ∀ {u t}, u ∈ ({A, B, E, H} : Set F) → t ∈ st.place u → p t ∈ m.traces →
        u = a ∨ u = b := fun hu ht htt => by
      rw [hset] at hu
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd htt (hoff.notMem_of_mem_left (.inl ht))
      · exact .inr rfl
      · exact absurd htt (hoff.notMem_of_mem_left (.inr ht))
    have hP' : za' ∈ connectedComponentIn (p ⁻¹' m.cusp) P₀ := by
      rcases hpair ha' hza'.2 hat with h | h
      · exact (hP (.inl (h ▸ hza'.2))).2
      · exact (hP (.inr (h ▸ hza'.2))).2
    refine ⟨?_, ?_, ?_, hsub⟩
    · rw [connectedComponentIn_eq hP']
      exact connectedComponentIn_eq (connectedComponentIn_mono z'
        (preimage_mono inter_subset_right) hza'.1) ▸ mem_connectedComponentIn (hrim hz' hS).2
    · rcases hpair ha' hza'.2 hat with h | h
      · exact ⟨za', hza'.1, h ▸ hza'.2⟩
      rcases hpair hb' hzb'.2 hbt with h' | h'
      · exact ⟨zb', hzb'.1, h' ▸ hzb'.2⟩
      · exact absurd (h.trans h'.symm) hne
    · rcases hpair ha' hza'.2 hat with h | h
      swap
      · exact ⟨za', hza'.1, h ▸ hza'.2⟩
      rcases hpair hb' hzb'.2 hbt with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact ⟨zb', hzb'.1, h' ▸ hzb'.2⟩
  rcases hcases with ⟨hP, hoff⟩ | ⟨hP, hoff⟩
  · have h := main hsq rfl hP hoff
    rw [connectedComponentIn_eq (h z hzr hzS).1] at hP h
    exact ⟨A, E, B, H, hsq, rfl, hP, hoff, h⟩
  · have hsq' : IsSquare D B E H A := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsq
      exact ⟨h2, h3, h4, h1, h6, Ne.symm h5, h8, fun h => h7 h.symm⟩
    have hset : ({A, B, E, H} : Set F) = {B, E, H, A} := by
      ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [union_comm (st.place A)] at hoff
    have h := main hsq' hset hP hoff
    rw [connectedComponentIn_eq (h z hzr hzS).1] at hP h
    exact ⟨B, H, E, A, hsq', hset, hP, hoff, h⟩

variable (w₀ : W)

omit [LocallyPathConnectedSpace W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
  [T2Space W] in
/-- A lifted cusp component has one piece in each lifted piece, off the patterned part. -/
theorem isPreconnected_cuspPiece [LocallyPathConnectedSpace W] (hp : Canon.IsUniversalCover p)
    (w₀ : W) {w : W} (hw : p w ∈ m.cusp) (v : Canon.Piece (p w₀) c.C.surfaceᶜ) :
    IsPreconnected ((connectedComponentIn (p ⁻¹' m.cusp) w ∩ hp.pieceSet w₀ v) \
      p ⁻¹' m.patterned) := by
  obtain ⟨u, hu, hR, -⟩ := c.exists_component_eq_pieceSet hp w₀ v
  have h := (c.crossing W p hp u w hu hw).1
  rwa [hR] at h

include hp hX hr in
omit [LocallyCompactSpace W] [LocallyConnectedSpace m.sides] in
/-- A point of the surface in a region is reached by the region from both sides. -/
theorem mem_closure_region_piece [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
    (hsides : IsClosed m.sides) {z : W} (hzr : z ∈ r) {v : Canon.Piece (p w₀) c.C.surfaceᶜ}
    (hv : z ∈ c.C.region hp w₀ v) : z ∈ closure (r ∩ hp.pieceSet w₀ v) := by
  rcases (c.C.mem_region_iff hp w₀).1 hv with ⟨h, hz'⟩ | ⟨e, he, hev⟩
  · exact subset_closure ⟨hzr, h, hz'⟩
  obtain ⟨N, hN, hsub⟩ := st.regions_nhds hp hsides hX hr hzr
  have hzA : z ∈ p ⁻¹' boundary 3 X \ web D st.place st.link univ := by
    obtain ⟨w, -, rfl⟩ := hr
    exact connectedComponentIn_subset _ _ hzr
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  obtain ⟨y, ⟨hyO, hyN, hyW⟩, hyv, hyb⟩ := mem_closure_iff_nhds.1
    (Canon.TwoSidedCut.mem_closure_boundary_side (c.witness.1.isTopologicalManifold hX) hzA.1 he
      hev) _ (inter_mem hO (inter_mem hN ((st.isClosed_web hp hsides).isOpen_compl.mem_nhds hzA.2)))
  exact ⟨y, hyO, hsub ⟨hyN, hyb, hyW⟩, hyv⟩

include hp hX hr in
/-- **A crossed region is one component in each lifted piece** if the surface meets it in one
lifted cusp component, and there the piece of that component off the patterned part is in it. -/
theorem piece_eq_component {z₀ : W} (hz₀ : z₀ ∈ r) (hz₀S : p z₀ ∈ c.C.surface)
    (hgates : ∀ z ∈ r, p z ∈ c.C.surface → z ∈ connectedComponentIn (p ⁻¹' m.cusp) z₀)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {y : W} (hy : y ∈ r ∩ hp.pieceSet w₀ v) :
    connectedComponentIn (p ⁻¹' boundary 3 X \ (web D st.place st.link univ ∪ p ⁻¹' c.C.surface))
        y = r ∩ hp.pieceSet w₀ v ∧
      (∃ z ∈ r, p z ∈ c.C.surface ∧ z ∈ c.C.region hp w₀ v) ∧
      (connectedComponentIn (p ⁻¹' m.cusp) z₀ ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned ⊆ r := by
  have := hX.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph.locallyConnectedSpace
  have hbd : IsClosed (p ⁻¹' boundary 3 X) :=
    (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x).preimage
      hp.isCoveringMap.continuous
  set Z := web D st.place st.link univ ∪ p ⁻¹' c.C.surface with hZ
  have hZc : IsClosed Z := (st.isClosed_web hp c.isClosed_sides).union
    (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous)
  set P := connectedComponentIn (p ⁻¹' m.cusp) z₀
  set Q := (P ∩ hp.pieceSet w₀ v) \ p ⁻¹' m.patterned
  obtain ⟨w, -, rfl⟩ := id hr
  set A := p ⁻¹' boundary 3 X \ web D st.place st.link univ
  have hcusp : p z₀ ∈ m.cusp := by
    have h := connectedComponentIn_subset A w hz₀
    exact (c.notMem_patterned_of_rim st ⟨hz₀S, h.1⟩ h.2).2
  have hQ : IsPreconnected Q := c.isPreconnected_cuspPiece hp w₀ hcusp v
  -- the component of a point reaches the surface and holds the piece of the cusp
  have key : ∀ y ∈ connectedComponentIn A w ∩ hp.pieceSet w₀ v,
      connectedComponentIn (p ⁻¹' boundary 3 X \ Z) y ⊆
          connectedComponentIn A w ∩ hp.pieceSet w₀ v ∧
        ∃ z ∈ connectedComponentIn A w, p z ∈ c.C.surface ∧ z ∈ c.C.region hp w₀ v ∧
          Q.Nonempty ∧ Q ⊆ connectedComponentIn (p ⁻¹' boundary 3 X \ Z) y := by
    rintro y ⟨hyr, hyS, hyv⟩
    set R := connectedComponentIn (p ⁻¹' boundary 3 X \ Z) y
    have hyA := connectedComponentIn_subset A w hyr
    have hyR : y ∈ R := mem_connectedComponentIn ⟨hyA.1, fun h => h.elim hyA.2 hyS⟩
    have hRr : R ⊆ connectedComponentIn A w := by
      rw [connectedComponentIn_eq hyr]
      exact connectedComponentIn_mono y (sdiff_subset_sdiff_right subset_union_left)
    have hRv : R ⊆ hp.pieceSet w₀ v := by
      obtain ⟨r', hr'⟩ := c.C.exists_subset_pieceSet_compl hp w₀
        isPreconnected_connectedComponentIn (disjoint_left.2 fun t ht h =>
          (connectedComponentIn_subset _ _ ht).2 (.inr h)) hyR
      obtain ⟨h, h'⟩ := hr' hyR
      exact (show r' = v from h'.symm.trans hyv) ▸ hr'
    refine ⟨subset_inter hRr hRv, ?_⟩
    -- else it would be closed and open in the region
    obtain ⟨z, hzR, hzr, hzS⟩ :
        ∃ z ∈ closure R, z ∈ connectedComponentIn A w ∧ p z ∈ c.C.surface := by
      by_contra hno
      push Not at hno
      have hcl : ∀ t ∈ connectedComponentIn A w, t ∈ closure R → t ∈ R := fun t ht htR =>
        by_contra fun hn => ((closure_connectedComponentIn_diff_subset hbd Z y).2 ⟨htR, hn⟩).elim
          (connectedComponentIn_subset A w ht).2 (hno t htR ht)
      obtain ⟨t, ht, htU, htV⟩ := (isPreconnected_connectedComponentIn (F := A) (x := w))
        (interior (R ∪ (p ⁻¹' boundary 3 X)ᶜ)) (closure R)ᶜ isOpen_interior
        isClosed_closure.isOpen_compl
        (fun t ht => by
          by_cases h : t ∈ closure R
          · obtain ⟨N, hN, hNR⟩ :=
              exists_nhds_inter_subset_connectedComponentIn_diff hZc (hcl t ht h)
            refine .inl (mem_interior_iff_mem_nhds.2 (mem_of_superset hN fun s hs => ?_))
            exact (em (s ∈ p ⁻¹' boundary 3 X)).imp (fun h => hNR ⟨hs, h⟩) id
          · exact .inr h)
        ⟨y, hyr, mem_interior_iff_mem_nhds.2 (by
          obtain ⟨N, hN, hNR⟩ := exists_nhds_inter_subset_connectedComponentIn_diff hZc hyR
          exact mem_of_superset hN fun s hs =>
            (em (s ∈ p ⁻¹' boundary 3 X)).imp (fun h => hNR ⟨hs, h⟩) id)⟩
        ⟨z₀, hz₀, fun h => (connectedComponentIn_subset _ _ (hcl z₀ hz₀ h)).2 (.inr hz₀S)⟩
      rcases interior_subset htU with h | h
      · exact htV (subset_closure h)
      · exact h (connectedComponentIn_subset A w ht).1
    have hzA := connectedComponentIn_subset A w hzr
    have hzn := (c.notMem_patterned_of_rim st ⟨hzS, hzA.1⟩ hzA.2).1
    obtain ⟨t, ht, htR⟩ := mem_closure_iff_nhds.1 hzR _
      (m.eventually_mem_cusp hp hX hzA.1 hzn)
    have htb := (connectedComponentIn_subset _ _ htR).1
    have htQ : t ∈ Q := ⟨⟨(connectedComponentIn_eq (hgates z hzr hzS)).ge (ht htb).1,
      hRv htR⟩, (ht htb).2⟩
    refine ⟨z, hzr, hzS, ?_, ⟨t, htQ⟩, ?_⟩
    · rw [← c.C.closure_pieceSet_compl hp w₀ v]
      exact closure_mono hRv hzR
    · show Q ⊆ connectedComponentIn (p ⁻¹' boundary 3 X \ Z) y
      rw [connectedComponentIn_eq htR]
      exact c.cuspPiece_subset st hp w₀ hQ htQ
  obtain ⟨hsub, z, hzr, hzS, hzv, hne, hQR⟩ := key y hy
  refine ⟨hsub.antisymm fun y' hy' => ?_, ⟨z, hzr, hzS, hzv⟩,
    hQR.trans (hsub.trans inter_subset_left)⟩
  obtain ⟨-, -, -, -, -, -, hQR'⟩ := key y' hy'
  obtain ⟨t, ht⟩ := hne
  rw [connectedComponentIn_eq (hQR ht), ← connectedComponentIn_eq (hQR' ht)]
  exact mem_connectedComponentIn ⟨(connectedComponentIn_subset A w hy'.1).1, fun h =>
    h.elim (connectedComponentIn_subset A w hy'.1).2 hy'.2.1⟩

end Manifold3.Pattern.Cut

end
