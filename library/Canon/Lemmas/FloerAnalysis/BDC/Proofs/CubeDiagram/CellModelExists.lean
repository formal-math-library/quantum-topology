/-
Cells of a code read off a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModel
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModelLocal
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModelSurface
import Canon.Lemmas.HeegaardFloer.CellCodeTransport

/-!
# Every code of a diagram has cells

A code read off a Heegaard diagram with crossings on every circle has cells at the same crossings
and charts.  On a Riemann surface carrying the diagram the arcs are the edges of the darts to
which the signs of the charts send the ends; the corners go to the flipped corners, along which
the boundary of a region runs either forwards or, for a negative product of the signs, backwards.
So the strips beside edges, the two halves near an edge and the closed discs of disc regions give
the cells.

## Main results

* `FloerAnalysis.BDC.exists_cellModel`: cells of a code of a Heegaard diagram.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open CodeDarts (endColour)
open CodeCells (endFlip)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {H : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {B : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph H ℂ}

/-- A code read off the image of two crossing families of a Riemann surface has cells. -/
theorem exists_cellModel_of_curvePair {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] (P : Cells.CurvePair S g) {ι : S → Y}
    (hι : IsEmbedding ι) (hr : range ι = H)
    (hcur : ∀ e i, ι '' range (P.curve e i) = range fun u => (bif e then b else a) (i, u))
    (hR : IsReadOff H a b w edge circ B pt c) (hmeet : ∀ e i, ∃ p, circ (p, e) = i) :
    ∃ arc, CellModel H a b w edge circ B pt c arc := by
  classical
  -- the diagram on the Riemann surface
  have hfam : ∀ e, ι '' P.union e = range (bif e then b else a) := fun e => by
    ext y
    simp only [Cells.CurvePair.union, curveUnion, image_iUnion, hcur, mem_iUnion, mem_range,
      Prod.exists]
  have hu : ∀ (e : Bool) x, ι x ∈ range (bif e then b else a) ↔ x ∈ P.union e := fun e x => by
    rw [← hfam, hι.injective.mem_set_image]
  have hU : ι '' (P.union false ∪ P.union true) = range a ∪ range b := by
    rw [image_union, hfam, hfam, cond_false, cond_true]
  have hsub : range a ∪ range b ⊆ H := hU ▸ hr ▸ image_subset_range _ _
  have hoff : ∀ x, x ∈ P.off ↔ ι x ∈ H \ (range a ∪ range b) := fun x => by
    rw [← hU, Set.mem_sdiff, hι.injective.mem_set_image, mem_union, P.mem_off_iff, Bool.forall_bool,
      not_or]
    exact ⟨fun h => ⟨hr ▸ mem_range_self x, h⟩, fun h => h.2⟩
  have hreg : ∀ x, region H (range a ∪ range b) (ι x) = ι '' P.regionOf x := fun x => by
    rw [← hU, ← hr, ← image_univ, region_image hι]
    congr 1
    rw [region, ← Set.compl_eq_univ_sdiff]
    rfl
  have hnhds : ∀ {p : Y → Prop} {x : S}, (∀ᶠ y in 𝓝 x, p (ι y)) → ∀ᶠ y in 𝓝[H] ι x, p y :=
    fun h => by
      rw [← hr, ← hι.map_nhds_eq]
      exact h
  let θ : (univ : Set S) ≃ₜ H :=
    (Homeomorph.Set.univ S).trans (hι.toHomeomorph.trans (Homeomorph.setCongr hr))
  let c' : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ :=
    fun p => θ.transOpenPartialHomeomorph (c p)
  have hsymm : ∀ p z, ι (((c' p).symm z : (univ : Set S)) : S) = (((c p).symm z : H) : Y) :=
    fun p z => congrArg Subtype.val (θ.apply_symm_apply ((c p).symm z))
  have hcs : ∀ p j, ι '' cornerSet (c' p) j = cornerSet (c p) j := fun p j => by
    rw [cornerSet, cornerSet, image_image]
    exact image_congr fun z _ => hsymm p z
  have hptH : ∀ p, pt p ∈ range ι := fun p => by
    rw [hr]
    exact hsub (Or.inl ((hR.crossings.2 _).1 ⟨p, rfl⟩).1)
  choose q hq using hptH
  have hcr : range q = P.crossings := by
    ext x
    rw [Cells.CurvePair.crossings, mem_inter_iff, ← hu, ← hu, cond_false, cond_true,
      ← hR.crossings.2, ← hι.injective.mem_set_image, ← range_comp,
      show ι ∘ q = pt from funext hq]
  have hcc : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) (q p) (c' p) := by
    intro p
    obtain ⟨ht, h0, hax⟩ := hR.chart p
    refine ⟨by simp [c', ht], hι.injective ((hsymm p 0).trans (h0.trans (hq p).symm)),
      fun z hz => ?_⟩
    rw [← hu, ← hu, hsymm]
    exact hax z hz
  have : Nonempty S := ConnectedSpace.toNonempty
  let κ : Y → S := invFun ι
  have hκ : ∀ y ∈ H, ι (κ y) = y := fun y hy => invFun_eq (hr ▸ hy : y ∈ range ι)
  have hκι : ∀ x, κ (ι x) = x := leftInverse_invFun hι.injective
  have hcoh : AreCoherentlyOriented c' := fun p p' => by
    obtain ⟨k, hk, hmem, hends⟩ := hR.coherent p p'
    refine ⟨fun t z => κ (k t z), hι.isInducing.continuousOn_iff.2
        (hk.congr fun tz htz => hκ _ ((hmem _ htz.1).2 htz.2)),
      fun t ht => ⟨fun z hz z' hz' e => (hmem t ht).1 hz hz' ?_, fun z _ => mem_univ _⟩,
      fun z hz => ?_⟩
    · rw [← hκ _ ((hmem t ht).2 hz), ← hκ _ ((hmem t ht).2 hz')]
      exact congrArg ι e
    · change κ (k 0 z) = _ ∧ κ (k 1 z) = _
      rw [(hends z hz).1, (hends z hz).2, ← hsymm, ← hsymm, hκι, hκι]
      exact ⟨rfl, rfl⟩
  obtain ⟨ptc, r, e₁, e₂, hval, hrad, h₁, h₂, hs, hsign, hflip'⟩ := CodeCells.exists_signs P
    (edge := edge) (fun p p' e => hR.crossings.1 (by rw [← hq, ← hq, e])) hcr hcc hcoh fun d => by
      obtain ⟨-, hne, h, hh, h00, h10, harc, ⟨ε, hε, hst⟩, ⟨δ, hδ, hend⟩, -⟩ := hR.strips d
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 ∈ H := fun t ht => by
        rcases ht.1.eq_or_lt with rfl | ht0
        · rw [h00, ← hr]; exact ⟨_, hq _⟩
        rcases ht.2.eq_or_lt with rfl | ht1
        · rw [h10, ← hr]; exact ⟨_, hq _⟩
        exact hsub (harc t ⟨ht0, ht1⟩).1
      refine ⟨hne, fun t => κ (h t 0), hι.isInducing.continuousOn_iff.2
        ((hh.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
          fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩).congr fun t ht => hκ _ (hmem t ht)),
        ?_, ?_, fun t ht => ⟨?_, fun ⟨p, hp⟩ => (harc t ht).2 ⟨p, ?_⟩⟩,
        ⟨ε, hε, fun t ht => ?_⟩, ⟨δ, hδ, fun t ht => ?_⟩⟩
      · show κ (h 0 0) = q d.1
        rw [h00, ← hq, hκι]
      · show κ (h 1 0) = q (edge d).1
        rw [h10, ← hq, hκι]
      · rw [← hι.injective.mem_set_image, hU, hκ _ (hmem t (Ioo_subset_Icc_self ht))]
        exact (harc t ht).1
      · rw [← hq, hp]
        exact hκ _ (hmem t (Ioo_subset_Icc_self ht))
      · obtain ⟨s, hs, e⟩ := hst t ht
        exact ⟨s, hs, (congrArg κ (e.trans (hsymm _ _).symm)).trans (hκι _)⟩
      · obtain ⟨s, hs, e⟩ := hend t ht
        exact ⟨s, hs, (congrArg κ (e.trans (hsymm _ _).symm)).trans (hκι _)⟩
  have hcc' : ∀ p, Manifold3.IsCrossingChart univ (P.union false) (P.union true) (ptc p : S)
      (c' p) := fun p => (hval p).symm ▸ hcc p
  have hpt : ∀ p, ι (ptc p : S) = pt p := fun p => by rw [hval, hq]
  -- ends and corners
  let E : Fin m × ZMod 4 ≃ P.Dart := Equiv.prodShear ptc fun p =>
    Function.Involutive.toPerm (endFlip (e₁ p) (e₂ p)) (CodeCells.endFlip_endFlip _ _)
  let Q : Fin m × ZMod 4 ≃ P.Dart := Equiv.prodShear ptc fun p =>
    Function.Involutive.toPerm (CornerChart.quarterFlip (e₁ p) (e₂ p))
      (IND.involutive_quarterFlip (h₁ p) (h₂ p))
  have hE : ∀ d, E d = (ptc d.1, endFlip (e₁ d.1) (e₂ d.1) d.2) := fun d => rfl
  have hQ : ∀ d, Q d = (ptc d.1, CornerChart.quarterFlip (e₁ d.1) (e₂ d.1) d.2) := fun d => rfl
  have hflip : ∀ d, P.flipDart (E d) = E (edge d) := hflip'
  have hcol : ∀ d, P.family (E d) = endColour d := fun d => CodeCells.endColour_endFlip _ _ _
  -- the boundary runs forwards or backwards
  have hrel : (∀ d, Q d = E d ∧ P.dartMap.next (E d) = Q (faceNext edge d)) ∨
      ∀ d, Q (faceNext edge d) = E (edge d) ∧ P.dartMap.next (E (edge d)) = Q d := by
    rcases hsign with hsg | hsg
    · have hQE : ∀ d, Q d = E d := fun d => by
        rw [hQ, hE, ← hsg d.1, (CodeCells.flip_of_eq (h₁ d.1) d.2).2]
      refine Or.inl fun d => ⟨hQE d, ?_⟩
      rw [P.dartMap_next, hflip, hQE, hE, hE]
      refine Prod.ext rfl ?_
      show endFlip (e₁ (edge d).1) (e₂ (edge d).1) (edge d).2 - 1 =
        endFlip (e₁ (edge d).1) (e₂ (edge d).1) ((edge d).2 - 1)
      rw [← hsg (edge d).1, sub_eq_iff_eq_add, ← (CodeCells.flip_of_eq (h₁ _) _).1, sub_add_cancel]
    · refine Or.inr fun d => ⟨?_, ?_⟩
      · have h := (CodeCells.flip_of_ne (h₁ (edge d).1) (h₂ _) (hsg _) (-(edge d).2)).2
        rw [neg_neg] at h
        rw [hQ, hE]
        exact Prod.ext rfl h
      · have h := CodeCells.flip_of_ne (h₁ d.1) (h₂ _) (hsg _) (-d.2 - 1)
        rw [show -(-d.2 - 1) - 1 = d.2 by ring, show -(-d.2 - 1 + 1) = d.2 by ring] at h
        rw [P.dartMap_next, hflip, hR.edge_edge, hQ, hE]
        refine Prod.ext rfl ?_
        show endFlip _ _ d.2 - 1 = CornerChart.quarterFlip _ _ d.2
        rw [h.2, sub_eq_iff_eq_add]
        exact h.1
  obtain ⟨N, hN, hNs⟩ : ∃ N : Equiv.Perm P.Dart, (∀ d, Q (faceNext edge d) = N (Q d)) ∧
      ∀ x y, N.SameCycle x y ↔ P.dartMap.next.SameCycle x y := by
    rcases hrel with h | h
    · exact ⟨P.dartMap.next, fun d => by rw [(h d).1, (h d).2], fun x y => Iff.rfl⟩
    · refine ⟨P.dartMap.next⁻¹, fun d => ?_, fun x y => Equiv.Perm.sameCycle_inv⟩
      rw [Equiv.Perm.eq_inv_iff_eq, (h d).1, (h d).2]
  -- the arcs lie on the boundaries of their two regions
  have hedges : ∀ d, P.edgePath (E d) '' Icc 0 1 ⊆
      P.edgePath (Q d) '' Icc 0 1 ∪ P.edgePath (Q (faceNext edge d)) '' Icc 0 1 := by
    intro d
    rcases hrel with h | h
    · rw [(h d).1]
      exact subset_union_left
    · rintro _ ⟨t, ht, rfl⟩
      refine Or.inr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      rw [(h d).1, ← hflip, P.edgePath_flipDart, sub_sub_cancel]
  have hsides : ∀ d, ({P.cornerRegion (E d), P.cornerRegion (E (edge d))} : Set (Set S)) =
      {P.cornerRegion (Q d), P.cornerRegion (Q (edge d))} := by
    intro d
    rcases hrel with h | h
    · rw [(h d).1, (h (edge d)).1]
    · rw [← (h d).2, ← (h (edge d)).2, hR.edge_edge, P.cornerRegion_next, P.cornerRegion_next,
        pair_comm]
  have hcorner : ∀ d, cornerRegion (range a ∪ range b) c d = ι '' P.cornerRegion (Q d) := by
    intro d
    have h := (CodeCells.cornerSet_subset_iff (hcc' d.1) (hrad _) (h₁ _) (h₂ _) (hs _) d.2
      (P.cornerPoint (Q d))).2 rfl
    have h' := image_mono (f := ι) h
    rw [hcs, ← region_image hι, image_univ, hr, hU] at h'
    rw [(hR.cornerSet_subset_iff d _).1 h', hreg]
    rfl
  have hface : ∀ d, P.face (Q d) = Q '' ↑(faceOf edge d) := by
    intro d
    have hit : ∀ k : ℕ, Q ((faceNext edge)^[k] d) = N^[k] (Q d) := fun k =>
      (show Semiconj Q (faceNext edge) N from hN).iterate_right k d
    ext x
    constructor
    · intro hx
      obtain ⟨k, -, hk⟩ := ((hNs _ _).2 hx).exists_pow_eq'
      rw [Equiv.Perm.coe_pow, ← hit] at hk
      exact ⟨_, (mem_faceOf_iff hR.edge_edge).2 ⟨k, rfl⟩, hk⟩
    · rintro ⟨_, hd', rfl⟩
      obtain ⟨k, rfl⟩ := (mem_faceOf_iff hR.edge_edge).1 hd'
      rw [hit, ← Equiv.Perm.coe_pow]
      exact (hNs _ _).1 ⟨k, by simp⟩
  have hdisc : ∀ d ∉ B, Nonempty (P.cornerRegion (Q d) ≃ₜ ball (0 : ℂ) 1) := by
    intro d hd
    obtain ⟨y, hy, ⟨φ⟩⟩ := hR.disc d hd
    exact ⟨(hι.homeomorphImage _).trans ((Homeomorph.setCongr
      ((hcorner d).symm.trans ((hR.cornerSet_subset_iff d y).1 hy))).trans φ)⟩
  refine ⟨fun d t => ι (P.edgePath (E d) t),
    { readOff := hR
      subset := hsub
      continuous_arc := fun d => (hι.continuous.comp (P.continuous_edgePath _)).continuousOn
      arc_zero := fun d => (congrArg ι (P.edgePath_zero (E d))).trans (hpt d.1)
      arc_edge := fun d t _ => congrArg ι (by rw [← hflip, P.edgePath_flipDart])
      injOn_arc := fun d t ht t' ht' e => P.eq_of_edgePath_eq _ ht ht' (hι.injective e)
      disjoint_arc := fun d d' hne hne' => disjoint_left.2 ?_
      arc_mem := fun d t _ => (hu _ _).2 (hcol d ▸ P.edgePath_mem_union (E d) t)
      arc_notMem := fun d t ht => ?_
      cover := ?_
      start := fun d => ?_
      strip := fun d => ?_
      region_mem := ?_
      near_arc := fun d t ht => ?_
      face := fun d d' hd e => ?_
      cell := fun d hd hinj => ?_ }⟩
  · rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
    rcases P.eq_or_eq_flipDart_of_edgePath_eq ht ht' (hι.injective e).symm with ⟨h, -⟩ | ⟨h, -⟩
    · exact hne (E.injective h)
    · exact hne' (E.injective (h.trans (hflip d)))
  · rintro ⟨p, hp⟩
    refine P.edgePath_not_mem_crossings (E d) ht ?_
    rw [← hcr]
    exact ⟨p, hι.injective ((hq p).trans hp)⟩
  · -- every point of a circle is on an arc
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hU.symm ▸ hy
    by_cases hxc : x ∈ P.crossings
    · obtain ⟨p, rfl⟩ := hcr.symm ▸ hxc
      exact Or.inl ⟨p, (hq p).symm⟩
    obtain ⟨e, hxe⟩ : ∃ e, x ∈ P.union e := hx.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨i, φ, rfl⟩ := P.exists_path_eq hxe
    obtain ⟨p, hp⟩ := hmeet e i
    have hpi : ι (q p) ∈ ι '' range (P.curve e i) := by
      rw [hq, hcur, ← hp]
      cases e
      exacts [(hR.circles p).1, (hR.circles p).2]
    obtain ⟨u, hu'⟩ := hι.injective.mem_set_image.1 hpi
    obtain ⟨ψ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨D, t, ht, hD⟩ := P.exists_edgePath_eq hxc
      (show P.path e i ψ ∈ P.crossings from hcr ▸ ⟨p, hu'.symm⟩)
    refine Or.inr (mem_iUnion.2 ⟨E.symm D, t, ht, ?_⟩)
    show ι (P.edgePath (E (E.symm D)) t) = _
    rw [E.apply_symm_apply, hD]
  · have hev := CodeCells.eventually_exists_ray (hcc' d.1) (hrad _) (h₁ _) (h₂ _) (hs _) d.2
    obtain ⟨ε, hε, hst⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    refine ⟨ε, hε, fun t ht => ?_⟩
    obtain ⟨s, hs', e⟩ := hst ht
    exact ⟨s, hs', (congrArg ι e).trans (hsymm _ _)⟩
  · obtain ⟨h, hh, hbot, hside⟩ : ∃ h : ℝ → ℝ → S,
        ContinuousOn (uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h t 0 = P.edgePath (E d) t) ∧
        ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ P.quarter (Q d) ∧ h 1 s ∈ P.quarter (Q (faceNext edge d)) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ P.off := by
      rcases hrel with hrel | hrel
      · rw [(hrel d).1, ← (hrel d).2]
        exact P.exists_edgeStrip (E d)
      · obtain ⟨h, hh, hbot, hside⟩ := P.exists_edgeStrip (E (edge d))
        have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine ⟨fun t s => h (1 - t) s, hh.comp (f := fun u : ℝ × ℝ => (1 - u.1, u.2))
          (by fun_prop) fun u hu => ⟨hI _ hu.1, hu.2⟩, fun t ht => ?_,
          fun s hs => ⟨?_, ?_, fun t ht => (hside s hs).2.2 _ (hI t ht)⟩⟩
        · show h (1 - t) 0 = _
          rw [hbot _ (hI t ht), ← hflip, P.edgePath_flipDart, sub_sub_cancel]
        · simpa [(hrel d).2] using (hside s hs).2.1
        · simpa [(hrel d).1] using (hside s hs).1
    have hlim : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun s => h u s) (𝓝[>] 0) (𝓝 (h u 0)) := by
      intro u hu'
      have h' : ContinuousOn (fun s => h u s) (Icc 0 1) :=
        hh.comp (f := fun s : ℝ => (u, s)) (by fun_prop) fun s hs => ⟨hu', hs⟩
      exact (h' 0 (left_mem_Icc.2 zero_le_one)).mono_left
        (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
    have e0 : h 0 0 = (ptc d.1 : S) := by
      rw [hbot 0 (left_mem_Icc.2 zero_le_one), P.edgePath_zero]
      rfl
    have e1 : h 1 0 = (ptc (faceNext edge d).1 : S) := by
      rw [hbot 1 (right_mem_Icc.2 zero_le_one), P.edgePath_one, hflip]
      rfl
    have c0 := (hlim 0 (left_mem_Icc.2 zero_le_one)).eventually
      (e0 ▸ CodeCells.eventually_mem_cornerSet (hcc' d.1) (hrad _) (h₁ _) (h₂ _) (hs _) d.2)
    have c1 := (hlim 1 (right_mem_Icc.2 zero_le_one)).eventually
      (e1 ▸ CodeCells.eventually_mem_cornerSet (hcc' (faceNext edge d).1) (hrad _) (h₁ _) (h₂ _)
        (hs _) (faceNext edge d).2)
    obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((c0.and c1).and (Ioc_mem_nhdsGT one_pos))
    have hη2 : 0 < η / 2 := half_pos hη
    have hscale : ∀ s ∈ Ioc (0 : ℝ) 1, η / 2 * s ∈ Ioo 0 η := fun s hs =>
      ⟨mul_pos hη2 hs.1, by nlinarith [hs.1, hs.2, show (0 : ℝ) < η from hη]⟩
    have hη1 : η / 2 ≤ 1 := by
      have := (hsmall ⟨hη2, half_lt_self hη⟩).2.2
      exact this
    refine ⟨fun t s => ι (h t (η / 2 * s)), hι.continuous.comp_continuousOn (hh.comp
      (f := fun u : ℝ × ℝ => (u.1, η / 2 * u.2)) (by fun_prop) fun u hu => ⟨hu.1,
        mul_nonneg hη2.le hu.2.1, (mul_le_of_le_one_right hη2.le hu.2.2).trans hη1⟩),
      fun t ht => by simp [hbot t ht], fun s hs => ?_⟩
    obtain ⟨⟨m0, m1⟩, hs1⟩ := hsmall (hscale s hs)
    obtain ⟨q0, q1, qoff⟩ := hside _ hs1
    exact ⟨hcs d.1 _ ▸ mem_image_of_mem ι (m0 q0),
      hcs (faceNext edge d).1 _ ▸ mem_image_of_mem ι (m1 q1), fun t ht => (hoff _).1 (qoff t ht)⟩
  · rintro y hy
    obtain ⟨x, rfl⟩ := hr.symm ▸ hy.1
    rw [hreg]
    refine hnhds (p := fun y => y ∈ ι '' P.regionOf x) ?_
    filter_upwards [(P.isOpen_regionOf x).mem_nhds (mem_connectedComponentIn ((hoff x).2 hy))]
      with z hz using mem_image_of_mem ι hz
  · set e := E d
    set u := P.len e * t
    have hl := (P.len_spec e).1
    obtain ⟨χ, htgt, h0, hreal, hhalf⟩ := P.exists_halves (c := P.family e) (i := P.curveIndex e)
      (θ := P.angleOf e + Cells.sgn (P.forward e) * u) (P.edgePath_not_mem_crossings e ht)
    have hN' : χ.symm '' ball 0 1 ∈ 𝓝 (P.edgePath e t) :=
      (χ.isOpen_image_symm_of_subset_target isOpen_ball htgt.ge).mem_nhds
        ⟨0, mem_ball_self one_pos, h0⟩
    refine hnhds ?_
    filter_upwards [hN'] with x ⟨z, hz, hx⟩
    subst hx
    by_cases him : z.im = 0
    · have h := hreal z hz him
      rw [hoff, Set.mem_sdiff] at h
      exact Or.inl (not_not.1 fun h' => h ⟨hr ▸ mem_range_self _, h'⟩)
    obtain ⟨v, hv⟩ := Cells.exists_sgn_mul_pos him
    obtain ⟨hzoff, hzr⟩ := hhalf v z hz hv
    have hmem : P.regionOf (χ.symm z) ∈ ({P.cornerRegion e, P.cornerRegion (E (edge d))} :
        Set (Set S)) := by
      rw [hzr, P.side_edge e ⟨mul_pos hl ht.1, mul_lt_of_lt_one_right hl ht.2⟩ v]
      split_ifs
      · exact Or.inl rfl
      · refine Or.inr (mem_singleton_iff.2 ?_)
        have : (e.1, e.2 - 1) = P.dartMap.next (E (edge d)) := by
          rw [P.dartMap_next, ← hflip, P.flipDart_flipDart]
        rw [this, P.cornerRegion_next]
    rw [hsides] at hmem
    have hzm : ι (χ.symm z) ∈ ι '' P.regionOf (χ.symm z) :=
      mem_image_of_mem ι (mem_connectedComponentIn hzoff)
    refine Or.inr ?_
    rw [hcorner, hcorner]
    rcases hmem with h | h
    · exact Or.inl (h ▸ hzm)
    · exact Or.inr (mem_singleton_iff.1 h ▸ hzm)
  · rw [hcorner, hcorner] at e
    have h : Q d' ∈ P.face (Q d) :=
      P.sameCycle_of_isDisc (hdisc d hd) rfl (hι.injective.image_injective e)
    rw [hface, Q.injective.mem_set_image] at h
    exact h
  · set n := (faceOf edge d).card
    have hper : n = minimalPeriod (faceNext edge) d := CodeDarts.card_faceOf hR.edge_edge d
    have hn : 0 < n := Finset.card_pos.2 ⟨d, (mem_faceOf_iff hR.edge_edge).2 ⟨0, rfl⟩⟩
    have : NeZero n := ⟨hn.ne'⟩
    have hmem : ∀ k, (faceNext edge)^[k] d ∈ faceOf edge d := fun k =>
      (mem_faceOf_iff hR.edge_edge).2 ⟨k, rfl⟩
    have hsucc : ∀ l : Fin n, (faceNext edge)^[((l + 1 : Fin n) : ℕ)] d =
        faceNext edge ((faceNext edge)^[(l : ℕ)] d) := fun l => by
      have h := iterate_mod_minimalPeriod_eq (f := faceNext edge) (x := d) (n := (l : ℕ) + 1)
      rw [← hper] at h
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, h, iterate_succ_apply']
    obtain ⟨G, hGc, hGi, hGb, hGr⟩ := Cells.CurvePair.exists_cellDisc (hdisc d hd) (e := Q d)
      (by
        rw [hface]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
        exact congrArg Q (hinj hx hy (ptc.injective e)))
      (fun l : Fin n => E ((faceNext edge)^[(l : ℕ)] d))
      (fun l => (hedges _).trans (union_subset
        (subset_biUnion_of_mem (u := fun a => P.edgePath a '' Icc 0 1)
          (hface d ▸ mem_image_of_mem Q (hmem l)))
        (subset_biUnion_of_mem (u := fun a => P.edgePath a '' Icc 0 1)
          (hface d ▸ mem_image_of_mem Q
            (by rw [← iterate_succ_apply' (faceNext edge)]; exact hmem _)))))
      (fun l => by
        simp only [hflip, hsucc]
        rfl)
      (fun k l e => Fin.ext (iterate_injOn_Iio_minimalPeriod (by simp [← hper])
        (by simp [← hper]) (hinj (hmem _) (hmem _) (ptc.injective e))))
      (fun l e => by
        simp only [hflip, hsucc] at e
        have := congrArg Prod.snd (E.injective e)
        simp [faceNext] at this
        exact absurd this ((show ∀ j : ZMod 4, j ≠ j - 1 by decide) _))
    refine ⟨ι ∘ G, hι.continuous.comp_continuousOn hGc, hι.injective.comp_injOn hGi, ?_,
      fun k hk t ht => congrArg ι (hGr ⟨k, hk⟩ t ht)⟩
    rw [image_comp, hGb, hcorner]

/-- **Cells of a code of a Heegaard diagram.**  A code read off a Heegaard diagram with crossings
on every circle has cells at the same crossings and charts. -/
theorem exists_cellModel [T2Space Y] {H₁ H₂ : Set Y} {a b : Fin g → Circle → Y}
    {c : Fin m → OpenPartialHomeomorph (H₁ ∩ H₂ : Set Y) ℂ}
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hR : IsReadOff (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ B pt c)
    (hmeet : ∀ e i, ∃ p, circ (p, e) = i) :
    ∃ arc, CellModel (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ B pt c arc := by
  obtain ⟨S, _, _, _, _, _, P, ι, hι, hr, hcur, -⟩ := exists_curvePair h fun p hp => by
    obtain ⟨q, rfl⟩ := (hR.crossings.2 p).2 hp
    exact ⟨c q, hR.isCrossingChart q⟩
  refine exists_cellModel_of_curvePair P hι hr (fun e i => ?_) hR hmeet
  rw [← range_comp, hcur]
  cases e <;> rfl

end FloerAnalysis.BDC
