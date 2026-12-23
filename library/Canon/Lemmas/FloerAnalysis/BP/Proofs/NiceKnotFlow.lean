/-
A diagram of a knot which is nice with respect to its first basepoint alone.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.MovableBasepoint

/-!
# Knot diagrams which are nice with respect to one basepoint

The algorithm of Sarkar and Wang, run with the first basepoint as the only base point, makes the
diagram of a carried knot nice: every region without the first basepoint is a bigon or a square.
The second basepoint is kept off the curves by moving it inside its region out of the way of each
finger and each slide, which keeps the diagram read off from a flow which carries the knot.

## Main results

* `FloerAnalysis.exists_isNice_singleBase_of_isReadFromKnotFlow`: the algorithm keeps the genus.
* `FloerAnalysis.exists_isNice_singleBase_isReadFromKnotFlow`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis

open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.PointedHeegaardDiagram (exists_fingerMove_addBases
  exists_slideMove_addBases)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- Without further points the circles of a changed system are disjoint from a set off all of
them. -/
private theorem disjoint_curves {S : Type*} {m k : ℕ} {c : CurveSystem S m k} {U : Set S}
    (hU : U ⊆ c.complement) :
    (∀ i, Disjoint U (c.alpha i)) ∧ ∀ i, Disjoint U (c.beta i) :=
  ⟨fun i => disjoint_left.2 fun _ h h' => hU h (Or.inl (mem_iUnion.2 ⟨i, h'⟩)),
    fun i => disjoint_left.2 fun _ h h' => hU h (Or.inr (mem_iUnion.2 ⟨i, h'⟩))⟩

variable {H : PointedHeegaardDiagram}

/-- The curves of a changed system leave an open complement. -/
private theorem isOpen_complement_of_change
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H') : IsOpen c.complement := by
  obtain ⟨hα, hβ, hαd, hβd, ht, -⟩ := hc
  obtain ⟨F⟩ : Nonempty (c.CurveFrame H.orientation) := exists_frame ht hα hβ hαd hβd
  exact F.isOpen_complement

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- A system reached from the diagram whose circles, first point and some point off the circles
are read off from a flow which carries the knot. -/
private def Readable (H : PointedHeegaardDiagram) (M : ClosedOrientedManifold 3)
    (K : Circle → M.carrier)
    (c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints) : Prop :=
  (∃ H', H.IsCurveChange c H') ∧ ∃ z ∈ c.complement,
    ∀ i, IsReadFromKnotFlow H.orientation M K c.alpha c.beta (c.base i) z

/-- Readable systems are closed under fingers in charts free of the base points. -/
private theorem Readable.finger
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (h : Readable H M K c)
    (χ : (c.addBases (Fin.elim0 : Fin 0 → H.surface)).FingerChart H.orientation) :
    ∃ d, Readable H M K d ∧ χ.IsFingered (d.addBases (Fin.elim0 : Fin 0 → H.surface)) := by
  obtain ⟨⟨H', hc⟩, z, hz, hr⟩ := h
  have hopen := isOpen_complement_of_change hc
  obtain ⟨d, H'', f, -, hd, -, hf, hiso, hb⟩ :=
    exists_fingerMove_addBases (z := (Fin.elim0 : Fin 0 → H.surface)) (fun i => i.elim0) hc χ
  have hbase : d.base = c.base := funext fun i => by
    have := congrFun hf.base_eq (Fin.castAdd 0 i)
    simpa [addBases, CurveSystem.base_triple] using this
  have hwχ : ∀ i, c.base i ∉ χ.chart.source := fun i => by
    simpa [addBases, CurveSystem.base_triple] using χ.base_notMem (Fin.castAdd 0 i)
  let χ₀ : c.FingerChart H.orientation :=
    ⟨χ.chart, χ.isPositive, χ.target_eq, hwχ, χ.alpha_iff, χ.beta_iff⟩
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, L, hL, hLs, hfix⟩ := hiso
  have hiso' : IsIsotopicToIdIn (𝓡 2) L f := ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, L, hL, subset_rfl, hfix⟩
  obtain ⟨z', hz'L, hz'c, hr'⟩ : ∃ z', z' ∉ L ∧ z' ∈ c.complement ∧
      ∀ i, IsReadFromKnotFlow H.orientation M K c.alpha c.beta (c.base i) z' := by
    by_cases hzs : z ∈ χ.chart.source
    · obtain ⟨z', hz'L, hmem⟩ := exists_point_off_compact χ₀ hL hLs hzs hz
      have hsub := connectedComponentIn_subset (χ₀.chart.source ∩ c.complement) z
      obtain ⟨ha, hb'⟩ := disjoint_curves fun p hp => (hsub hp).2
      exact ⟨z', hz'L, (hsub hmem).2, fun i => isReadFromKnotFlow_move (hr i)
        (isOpen_connectedComponentIn_surface (χ₀.chart.open_source.inter hopen))
        isPreconnected_connectedComponentIn ha hb' (fun hw => hwχ i (hsub hw).1)
        (mem_connectedComponentIn ⟨hzs, hz⟩) hmem⟩
    · exact ⟨z, fun hL' => hzs (hLs hL'), hz, hr⟩
  refine ⟨d, ⟨⟨H'', hd⟩, z', ?_, fun i => ?_⟩, hf⟩
  · rintro (hα | hβ)
    · refine hz'c (Or.inl ?_)
      rwa [CurveSystem.alphaUnion, show d.alpha = c.alpha from hf.alpha_eq] at hα
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
      rw [hb j] at hj
      obtain ⟨y, hy, he⟩ := hj
      rw [hiso'.bijective.1 (he.trans (hiso'.apply_of_notMem hz'L).symm)] at hy
      exact hz'c (Or.inr (mem_iUnion.2 ⟨j, hy⟩))
  · rw [show d.alpha = c.alpha from hf.alpha_eq, funext hb, hbase]
    exact (hr' i).image_beta hiso' (fun h' => hwχ i (hLs h')) hz'L

/-- A slide of the map of a readable system is realised by a readable system. -/
private theorem Readable.slide
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    (h : Readable H M K c) (hm : 0 < H.genus + H.numBasepoints - 1)
    (hpoly : (c.addBases (Fin.elim0 : Fin 0 → H.surface)).HasPolygonRegions H.orientation)
    (F : (c.addBases (Fin.elim0 : Fin 0 → H.surface)).CurveFrame H.orientation)
    {t e : (c.addBases (Fin.elim0 : Fin 0 → H.surface)).Dart} (hs : F.toSquareMap.CanSlide t e) :
    ∃ d, Readable H M K d ∧
      (d.addBases (Fin.elim0 : Fin 0 → H.surface)).HasPolygonRegions H.orientation ∧
      ∃ F' : (d.addBases (Fin.elim0 : Fin 0 → H.surface)).CurveFrame H.orientation,
        Nonempty ((F.toSquareMap.slide t e hs).Iso F'.toSquareMap) := by
  obtain ⟨⟨H', hc⟩, z, hz, hr⟩ := h
  have hopen := isOpen_complement_of_change hc
  have hc' := hc
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, -⟩ := hc'
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite c.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  have hdense : closure c.complement = univ := closure_complement
    (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
  have hwz := base_addBases_mem_complement (z := (Fin.elim0 : Fin 0 → H.surface)) hw
    fun i => i.elim0
  obtain ⟨site₀, G, t', e', h', hends, ⟨I⟩⟩ := F.exists_namedSlide hpoly hwz hs
  obtain ⟨site, hsrc, hover, hb0, hb3, z', hz'site, hz'c, hjoin⟩ :=
    exists_smaller_site site₀.ofAddBases hopen hz
  -- the smaller site, seen with no further points
  let site₁ : (c.addBases (Fin.elim0 : Fin 0 → H.surface)).SlideSite H.orientation :=
    { site with
      base_notMem := Fin.addCases
        (fun i => by
          show Fin.append c.base Fin.elim0 _ ∉ _
          rw [Fin.append_left]
          exact site.base_notMem i)
        fun i => i.elim0 }
  have hends₁ : site₁.AreEnds G t' e' :=
    ⟨show G.band false site.src = site.levelBand 0 by rw [hsrc, hb0]; exact hends.band_src,
      show G.band false site.over = site.levelBand 3 by rw [hover, hb3]; exact hends.band_over,
      show G.OnEdge false site.src 0 true t' by rw [hsrc]; exact hends.onEdge_src,
      show G.OnEdge false site.over 0 false e' by rw [hover]; exact hends.onEdge_over,
      hends.mod_two_src, hends.mod_two_over⟩
  obtain ⟨J⟩ := SlideSite.nonempty_iso_slide hends₁ h' hpoly hwz
  let G₀ : c.CurveFrame H.orientation :=
    ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
  have hends₀ : site₁.ofAddBases.AreEnds G₀ t' e' :=
    ⟨hends₁.band_src, hends₁.band_over, hends₁.onEdge_src, hends₁.onEdge_over,
      hends₁.mod_two_src, hends₁.mod_two_over⟩
  have hmark : ∀ d, G₀.toSquareMap.marked d → G.toSquareMap.marked d := fun d ⟨i, hi⟩ =>
    ⟨Fin.castAdd 0 i, show Fin.append c.base Fin.elim0 _ ∈
        c.regionSet (dartRegion G₀.isTransverse d) by rw [Fin.append_left]; exact hi⟩
  have h₀ : G₀.toSquareMap.CanSlide t' e' :=
    { parity_eq := h'.parity_eq
      sameFace := h'.sameFace
      not_marked := fun hd => h'.not_marked (hmark _ hd)
      not_marked_side := fun x hx hd => h'.not_marked_side x hx (hmark _ hd)
      ne_beyond_beta := h'.ne_beyond_beta
      notMem_side := h'.notMem_side }
  have hpoly₀ : site₁.ofAddBases.slidSystem.HasPolygonRegions H.orientation :=
    SlideSite.hasPolygonRegions_slidSystem (H := c) (site := site₁.ofAddBases) (F := G₀) hends₀
      h₀ hpoly hdense H.isSurfaceOfGenus (by have := H.numBasepoints_pos; omega) hm
      fun y hy => (hwα y hy).exists
  -- the second point joins the base points of the site
  let site₂ : (c.addBases fun _ : Fin 1 => z').SlideSite H.orientation :=
    { site with
      base_notMem := Fin.addCases
        (fun i => by
          show Fin.append c.base (fun _ : Fin 1 => z') (Fin.castAdd 1 i) ∉
            site.map '' bridgeDomain site.width
          rw [Fin.append_left]
          exact site.base_notMem i)
        fun i => by
          show Fin.append c.base (fun _ : Fin 1 => z') (Fin.natAdd _ i) ∉
            site.map '' bridgeDomain site.width
          rw [Fin.append_right]
          exact hz'site }
  have hr' : ∀ i, IsReadFromKnotFlow H.orientation M K c.alpha c.beta (c.base i) z' := fun i => by
    rcases hjoin with rfl | ⟨U, hUo, hUc, hU, hUw, hzU, hz'U⟩
    · exact hr i
    · exact isReadFromKnotFlow_move (hr i) hUo hUc (disjoint_curves hU).1 (disjoint_curves hU).2
        (hUw i) hzU hz'U
  obtain ⟨d, H'', hz'd, hd, -, -, he, ha, hbase, hb⟩ :=
    exists_slideMove_addBases (M := M.carrier) (z := fun _ : Fin 1 => z') (fun _ => hz'c) hc site₂
  have hde : d.addBases (Fin.elim0 : Fin 0 → H.surface) = site₁.slidSystem := by
    show (_, _, _) = ((_, _, _) : _ × _ × _)
    rw [ha, hbase, hb]
    rfl
  refine ⟨d, ⟨⟨H'', hd⟩, z', hz'd 0, fun i => ?_⟩, ?_⟩
  · rw [ha, hb, hbase]
    exact (hr' i).slide (c := c.addBases fun _ : Fin 1 => z') hβd site₂
      ⟨Fin.castAdd 1 i, Fin.append_left c.base (fun _ : Fin 1 => z') i⟩
      ⟨Fin.natAdd _ 0, Fin.append_right c.base (fun _ : Fin 1 => z') 0⟩
  · rw [hde]
    exact ⟨hpoly₀, site₁.slidFrame G, ⟨I.trans J⟩⟩

/-- A diagram with one basepoint of each kind, read off from a flow which carries a knot, can be
changed, on the same surface, to one in which every region without the first basepoint is a
bigon or a square; the second basepoint is only asked to be off the curves. -/
theorem exists_isNice_singleBase_of_isReadFromKnotFlow {D : PointedHeegaardDiagram}
    {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}
    {z : Fin D.numBasepoints → D.surface} (hk : D.numBasepoints = 1)
    (hz : ∀ i, z i ∈ D.curves.complement)
    (hr : ∀ i, IsReadFromKnotFlow D.orientation M K D.curves.alpha D.curves.beta
      (D.curves.base i) (z i)) :
    ∃ (H : PointedHeegaardDiagram) (z : Fin H.numBasepoints → H.surface),
      H.genus = D.genus ∧ H.numBasepoints = 1 ∧ (∀ i, z i ∈ H.curves.complement) ∧
      (∀ i, IsReadFromKnotFlow H.orientation M K H.curves.alpha H.curves.beta
        (H.curves.base i) (z i)) ∧
      H.curves.IsNice H.orientation := by
  let i₀ : Fin D.numBasepoints := ⟨0, D.numBasepoints_pos⟩
  have hsub : Subsingleton (Fin D.numBasepoints) := hk ▸ inferInstance
  have hstart : Readable D M K D.curves :=
    ⟨⟨D, D.isCurveChange_self⟩, z i₀, hz i₀, fun i => Subsingleton.elim i₀ i ▸ hr i₀⟩
  have hgood : ∀ c, Readable D M K c →
      (∀ i : Fin 0, (Fin.elim0 : Fin 0 → D.surface) i ∈ c.complement) ∧
        ∃ H', D.IsCurveChange c H' := fun _ h => ⟨fun i => i.elim0, h.1⟩
  obtain ⟨c, ⟨⟨H', hc⟩, z', hz', hr'⟩, hn⟩ : ∃ c, Readable D M K c ∧
      c.IsNice D.orientation := by
    rcases Nat.eq_zero_or_pos (D.genus + D.numBasepoints - 1) with hm | hm
    · exact ⟨_, hstart, PointedHeegaardDiagram.isNice_of_addBases
        (D.isNice_addBases_of_eq_zero hm Fin.elim0)⟩
    obtain ⟨c, hc, hpoly⟩ := D.exists_hasPolygonRegions_of_fingers Fin.elim0 (Readable D M K)
      hgood (fun c hc χ => hc.finger χ) hm hstart
    obtain ⟨c', hc', hn⟩ := D.exists_isNice_of_realised Fin.elim0 (Readable D M K) hgood
      (fun c hc hpoly F t a h => by
        obtain ⟨hz, H', hc'⟩ := hgood c hc
        obtain ⟨χ, hχ⟩ := D.exists_fingerChart_iso_addBases Fin.elim0 hc' hz hpoly F h
        obtain ⟨d, hd, hf⟩ := hc.finger χ
        obtain ⟨-, _, hα, hβ, hαd, hβd, ht, -⟩ := hgood d hd
        obtain ⟨F₀⟩ : Nonempty ((d.addBases (Fin.elim0 : Fin 0 → D.surface)).CurveFrame
            D.orientation) := exists_frame ht hα hβ hαd hβd
        exact ⟨d, hd, (hχ _ F₀ hf).1, (hχ _ F₀ hf).2⟩)
      (fun c hc hpoly F t e h => hc.slide hm hpoly F h) hc hpoly
    exact ⟨c', hc', PointedHeegaardDiagram.isNice_of_addBases hn⟩
  obtain ⟨hα, hβ, hαd, hβd, htr, hw, hwα, hwβ, rfl⟩ := hc
  exact ⟨{ D with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := htr
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ }, fun _ => z', rfl, hk, fun _ => hz', hr', hn⟩

/-- A smoothly embedded knot has a diagram with one basepoint of each kind, read off from a flow
which carries the knot, in which every region without the first basepoint is a bigon or a square;
the second basepoint is only asked to be off the curves. -/
theorem exists_isNice_singleBase_isReadFromKnotFlow (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {K : Circle → M.carrier}
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ (H : PointedHeegaardDiagram) (z : Fin H.numBasepoints → H.surface),
      H.numBasepoints = 1 ∧ (∀ i, z i ∈ H.curves.complement) ∧
      (∀ i, IsReadFromKnotFlow H.orientation M K H.curves.alpha H.curves.beta
        (H.curves.base i) (z i)) ∧
      H.curves.IsNice H.orientation := by
  obtain ⟨D, z, hk, hz, hr, -⟩ :=
    PointedHeegaardDiagram.exists_isNice_isReadFromKnotFlow M hK
  obtain ⟨H, z', -, h⟩ := exists_isNice_singleBase_of_isReadFromKnotFlow hk hz hr
  exact ⟨H, z', h⟩

end FloerAnalysis

end
