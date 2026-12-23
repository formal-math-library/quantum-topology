/-
A division is given by its vertices and a choice of one edge on each inner segment between them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Basic
import Canon.Lemmas.DefectTQFT.FRS.Net.Local
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Segments

/-!
# Divisions as choices of edges

The edges of a division are one on each segment between its vertices inside the surface, and every
such choice is a division.

## Main results

* `DefectTQFT.FRS.IsDivision.exists_arc`: the segments between the vertices are regular arcs.
* `DefectTQFT.FRS.IsDivision.exists_edge`: each inner one holds one edge.
* `DefectTQFT.FRS.IsDivision.of_choice`: every choice is a division.
* `DefectTQFT.Net.IsRegularArc.component_eq`: the parts of a segment cut at a point.
* `DefectTQFT.Net.IsStar.ordConnected_notMem`: outside a disc at an end a segment is connected.
-/

open Set Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace Net

namespace IsRegularArc

variable {γ : ℝ → X} (hγ : IsRegularArc γ) [T2Space X]
include hγ

/-- A connected part of the inner part of the arc which misses two of its points stays between
them if it comes between them. -/
theorem subset_image_Ioo {S : Set X} (hS : IsPreconnected S) (hsub : S ⊆ γ '' Ioo 0 1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hsS : γ s ∉ S) (htS : γ t ∉ S) {m : ℝ} (hm : m ∈ Ioo s t)
    (hmS : γ m ∈ S) : S ⊆ γ '' Ioo s t := by
  have hst : s ≤ t := (hm.1.trans hm.2).le
  have hcl : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → IsClosed (γ '' Icc a b) := fun a b ha hb =>
    (isCompact_Icc.image_of_continuousOn
      (hγ.smooth.continuousOn.mono (Icc_subset_Icc ha hb))).isClosed
  have hout : ∀ u ∈ Icc 0 s ∪ Icc t 1, ∀ v ∈ Icc s t, γ u ∈ S → γ v ≠ γ u := by
    intro u hu v hv huS he
    obtain ⟨w, hw, hwe⟩ := hsub huS
    have hu01 : u ∈ Icc (0 : ℝ) 1 := hu.elim (fun h => ⟨h.1, h.2.trans (hst.trans ht)⟩)
      fun h => ⟨(hs.trans hst).trans h.1, h.2⟩
    have key : ∀ x ∈ Icc (0 : ℝ) 1, γ x = γ w → x = w := fun x hx hxw => by
      rcases hx.2.eq_or_lt with rfl | h1
      · exact hγ.injOn_Ioc ⟨zero_lt_one, le_rfl⟩ (Ioo_subset_Ioc_self hw) hxw
      · exact hγ.injOn_Ico ⟨hx.1, h1⟩ (Ioo_subset_Ico_self hw) hxw
    have huv : u = v := (key u hu01 hwe.symm).trans
      (key v ⟨hs.trans hv.1, hv.2.trans ht⟩ (he.trans hwe.symm)).symm
    subst huv
    rcases hu with h | h
    · exact hsS (le_antisymm h.2 hv.1 ▸ huS)
    · exact htS (le_antisymm hv.2 h.1 ▸ huS)
  have hcov : S ⊆ γ '' Icc s t ∪ (γ '' Icc 0 s ∪ γ '' Icc t 1) := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hsub hy
    rcases le_or_gt u s with h | h
    · exact Or.inr (Or.inl ⟨u, ⟨hu.1.le, h⟩, rfl⟩)
    rcases le_or_gt t u with h' | h'
    · exact Or.inr (Or.inr ⟨u, ⟨h', hu.2.le⟩, rfl⟩)
    · exact Or.inl ⟨u, ⟨h.le, h'.le⟩, rfl⟩
  have hdis : S ∩ (γ '' Icc s t ∩ (γ '' Icc 0 s ∪ γ '' Icc t 1)) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hy, ⟨v, hv, rfl⟩, ⟨u, hu, he⟩ | ⟨u, hu, he⟩⟩
    · exact hout u (Or.inl hu) v hv (he ▸ hy) he.symm
    · exact hout u (Or.inr hu) v hv (he ▸ hy) he.symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hcl s t hs ht)
    ((hcl 0 s le_rfl (hst.trans ht)).union (hcl t 1 (hs.trans hst) le_rfl)) hcov hdis with h | h
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := h hy
    exact ⟨v, ⟨hv.1.lt_of_ne fun e => hsS (e ▸ hy), hv.2.lt_of_ne fun e => htS (e ▸ hy)⟩, rfl⟩
  · rcases h hmS with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · exact absurd he.symm (hout u (Or.inl hu) m (Ioo_subset_Icc_self hm) (he ▸ hmS))
    · exact absurd he.symm (hout u (Or.inr hu) m (Ioo_subset_Icc_self hm) (he ▸ hmS))

/-- The part of the inner arc cut off by two points which are left out is one component. -/
theorem component_eq {L : Set X} {s t m : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hm : m ∈ Ioo s t)
    (hsub : connectedComponentIn L (γ m) ⊆ γ '' Ioo 0 1) (hin : γ '' Ioo s t ⊆ L)
    (hsL : γ s ∉ L) (htL : γ t ∉ L) : connectedComponentIn L (γ m) = γ '' Ioo s t :=
  Subset.antisymm (hγ.subset_image_Ioo isPreconnected_connectedComponentIn hsub hs ht
      (fun h => hsL (connectedComponentIn_subset _ _ h))
      (fun h => htL (connectedComponentIn_subset _ _ h)) hm
      (mem_connectedComponentIn (hin ⟨m, hm, rfl⟩)))
    ((isPreconnected_Ioo.image γ (hγ.smooth.continuousOn.mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc hs ht)))).subset_connectedComponentIn
      ⟨m, hm, rfl⟩ hin)

end IsRegularArc

/-- **Outside a disc at an end a segment is connected**: the parameters of the inner part of a
segment outside a disc in which the net is a star centred at a chosen point form an interval. -/
theorem IsStar.ordConnected_notMem [T2Space X] {n : ℕ} {G V : Set X} {W : Disc X}
    {θ : Fin n → ℝ → ℝ} (hW : IsStar G W θ) (hc : W.centrePt ∈ V)
    (hV : V ∩ W.carrier ⊆ {W.centrePt}) {γ : ℝ → X} (hγ : IsRegularArc γ) {x : X}
    (hγx : γ '' Ioo 0 1 = connectedComponentIn (G \ V) x) :
    OrdConnected {s ∈ Ioo (0 : ℝ) 1 | γ s ∉ W.carrier} := by
  refine ⟨fun u hu w hw s hs => ⟨⟨hu.1.1.trans_le hs.1, hs.2.trans_lt hw.1.2⟩, fun hsW => ?_⟩⟩
  have hus : u < s := hs.1.lt_of_ne fun e => hu.2 (e ▸ hsW)
  have hsw : s < w := hs.2.lt_of_ne fun e => hw.2 (e ▸ hsW)
  have hsx : γ s ∈ connectedComponentIn (G \ V) x := hγx ▸
    mem_image_of_mem γ ⟨hu.1.1.trans hus, hsw.trans hw.1.2⟩
  have hsG := connectedComponentIn_subset _ _ hsx
  obtain ⟨z, hz, hzs⟩ : γ s ∈ W.coord.symm '' rays W.centre θ W.radius :=
    hW.inter_carrier_eq ▸ ⟨hsG.1, hsW⟩
  rcases hz with rfl | hz
  · exact hsG.2 (hzs ▸ hc)
  obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
  rcases hρ.1.eq_or_lt with rfl | hρ0
  · exact hsG.2 (hzs ▸ by simpa [polar, Disc.centrePt] using hc)
  have hR : ∀ σ ∈ Ioc 0 ρ, W.rayCurve θ j σ ∈ (G \ V) ∩ W.carrier := fun σ hσ => by
    have hm := hW.rayCurve_mem (j := j) (ρ := σ) ⟨hσ.1.le, hσ.2.trans hρ.2⟩
    refine ⟨⟨hm.1, fun hmV => hσ.1.ne' ?_⟩, hm.2⟩
    have e := congrArg (fun y => dist (W.coord y) W.centre) (mem_singleton_iff.1 (hV ⟨hmV, hm.2⟩))
    simpa [hW.coord_rayCurve ⟨hσ.1.le, hσ.2.trans hρ.2⟩, W.coord_centrePt, dist_polar,
      abs_of_pos hσ.1] using e
  set R := W.rayCurve θ j '' Ioc 0 ρ
  have hRc : IsPreconnected R := isPreconnected_Ioc.image _
    ((hW.continuousOn_rayCurve j).mono fun σ hσ => ⟨hσ.1.le, hσ.2.trans hρ.2⟩)
  have hsR : γ s ∈ R := ⟨ρ, ⟨hρ0, le_rfl⟩, hzs⟩
  have hRW : R ⊆ W.carrier := fun y ⟨σ, hσ, e⟩ => e ▸ (hR σ hσ).2
  have hRsub : R ⊆ γ '' Ioo u w := by
    refine hγ.subset_image_Ioo hRc ?_ hu.1.1.le hw.1.2.le (fun h => hu.2 (hRW h))
      (fun h => hw.2 (hRW h)) ⟨hus, hsw⟩ hsR
    rw [hγx, _root_.connectedComponentIn_eq hsx]
    exact hRc.subset_connectedComponentIn hsR fun y ⟨σ, hσ, e⟩ => e ▸ (hR σ hσ).1
  have hcR : W.centrePt ∈ closure R := by
    have hclo : closure (Ioc 0 ρ) = Icc 0 ρ := closure_Ioc hρ0.ne
    have hcl := ((hW.continuousOn_rayCurve j).mono
      (hclo.subset.trans (Icc_subset_Icc_right hρ.2))).image_closure
    rw [hclo] at hcl
    exact hcl ⟨0, left_mem_Icc.2 hρ0.le, by simp [Disc.rayCurve, polar, Disc.centrePt]⟩
  obtain ⟨v, hv, hve⟩ := closure_minimal (hRsub.trans (image_mono Ioo_subset_Icc_self))
    (isCompact_Icc.image_of_continuousOn (hγ.smooth.continuousOn.mono
      (Icc_subset_Icc hu.1.1.le hw.1.2.le))).isClosed hcR
  exact (connectedComponentIn_subset _ _ (hγx ▸ mem_image_of_mem γ
    (show v ∈ Ioo 0 1 from ⟨hu.1.1.trans_le hv.1, hv.2.trans_lt hw.1.2⟩))).2 (hve ▸ hc)

end Net

namespace FRS

open Net

variable {M G V E : Set X}

variable [T2Space X] [IsManifold (𝓡∂ 2) ∞ X]

/-- The line at an edge has a point of the division's segments beside it, joined to the edge. -/
theorem IsDivision.exists_beside (hdiv : IsDivision M G V E) {e : X} (he : e ∈ E) :
    ∃ (S : Set X) (y : X), IsPreconnected S ∧ e ∈ S ∧ y ∈ S ∧ S ⊆ G \ V ∧ y ∉ V ∪ E ∧
      y ∈ (𝓡∂ 2).interior X := by
  have heV : e ∈ G \ V := ⟨hdiv.subset' he, disjoint_right.1 hdiv.disjoint he⟩
  obtain ⟨W, t, hc, hW⟩ := hdiv.straight e heV
  obtain ⟨r, hr, hle, hsub⟩ := W.exists_shrink_subset (U := ((V ∪ E) \ {e})ᶜ ∩ (𝓡∂ 2).interior X)
    (by
      refine inter_mem ((hdiv.finite.union hdiv.finite').sdiff.isClosed.isOpen_compl.mem_nhds ?_)
        ((((𝓡∂ 2).isOpen_interior (M := X) (n := ∞) (by simp))).mem_nhds ?_)
      · simp [hc]
      · rw [hc]; exact hdiv.edge_interior e he)
  have hs := hW.shrink hr hle
  obtain ⟨y, hy, hyr⟩ := hs.exists_mem_rim
  have hin := hsub r hr hle le_rfl
  have hce : (W.shrink r hr hle).centrePt = e := hc
  refine ⟨G ∩ (W.shrink r hr hle).carrier, y, hs.isConnected_inter_carrier.isPreconnected,
    hce ▸ ⟨hs.centrePt_mem, Disc.openPart_subset_carrier _ (Disc.centrePt_mem_openPart _)⟩,
    hy, fun z hz => ⟨hz.1, fun hzV => (hin hz.2).1
      ⟨Or.inl hzV, fun h => disjoint_left.1 hdiv.disjoint hzV ((h : z = e) ▸ he)⟩⟩,
    fun h => (hin (Disc.rim_subset_carrier _ hyr)).1 ⟨h, fun h' => ?_⟩,
    (hin (Disc.rim_subset_carrier _ hyr)).2⟩
  have hd := Metric.mem_sphere.1 hyr.2
  rw [show y = (W.shrink r hr hle).centrePt from h'.trans hce.symm, Disc.coord_centrePt,
    dist_self] at hd
  exact hr.ne' hd.symm

/-- Every component of a divided net has a vertex. -/
theorem IsDivision.component_inter_vertices (hdiv : IsDivision M G V E) (hG : IsNet G) {x : X}
    (hx : x ∈ G) : (connectedComponentIn G x ∩ V).Nonempty := by
  obtain ⟨q, hq, hqV | hqE⟩ := hdiv.component_inter_nonempty hG hx
  · exact ⟨q, hq, hqV⟩
  obtain ⟨S, y, hS, heS, hyS, hSG, hyP, hyi⟩ := hdiv.exists_beside hqE
  obtain ⟨a, ha, e, -, hcl⟩ := hdiv.segment y ⟨(hSG hyS).1, hyP⟩ hyi
  refine ⟨a, ?_, ha⟩
  rw [connectedComponentIn_eq hq, connectedComponentIn_eq
    (hS.subset_connectedComponentIn heS (hSG.trans sdiff_subset) hyS)]
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn (show y ∈ G \ (V ∪ E) from ⟨(hSG hyS).1, hyP⟩)))
    (hG.isClosed.closure_subset_iff.2 ((connectedComponentIn_subset _ _).trans sdiff_subset))
    (hcl ▸ mem_insert _ _)

variable [CompactSpace X]

/-- The segments between the vertices are regular arcs. -/
theorem IsDivision.exists_arc (hdiv : IsDivision M G V E) (hG : IsNet G) {x : X}
    (hx : x ∈ G \ V) : ∃ γ : ℝ → X, IsRegularArc γ ∧ γ 0 ∈ V ∧ γ 1 ∈ V ∧
      γ '' Ioo 0 1 = connectedComponentIn (G \ V) x :=
  hG.exists_segment hdiv.finite hdiv.straight hx (closure_segment_inter_nonempty hG.isClosed
    hdiv.finite hdiv.straight (fun _ => hdiv.component_inter_vertices hG) hx)

/-- **Each inner segment between vertices holds just one edge.** -/
theorem IsDivision.exists_edge (hdiv : IsDivision M G V E) (hG : IsNet G) {x : X}
    (hx : x ∈ G \ V) (hxi : x ∈ (𝓡∂ 2).interior X) :
    ∃ e, E ∩ connectedComponentIn (G \ V) x = {e} := by
  obtain ⟨γ, hγ, hγ0, hγ1, hr⟩ := hdiv.exists_arc hG hx
  have hno : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ V := fun s hs =>
    (connectedComponentIn_subset _ _ (hr ▸ mem_image_of_mem γ hs)).2
  have hne : (E ∩ connectedComponentIn (G \ V) x).Nonempty := by
    by_cases hxE : x ∈ E
    · exact ⟨x, hxE, mem_connectedComponentIn hx⟩
    have hx' : x ∈ G \ (V ∪ E) := ⟨hx.1, fun h => h.elim hx.2 hxE⟩
    obtain ⟨a, -, e, he, hcl⟩ := hdiv.segment x hx' hxi
    refine ⟨e, he, ?_⟩
    obtain ⟨v, hv, hve⟩ := (closure_mono (show connectedComponentIn (G \ (V ∪ E)) x ⊆ γ '' Icc 0 1
        from (connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)).trans
          (hr ▸ image_mono Ioo_subset_Icc_self))).trans
      (isCompact_Icc.image_of_continuousOn hγ.smooth.continuousOn).isClosed.closure_eq.subset
      (hcl ▸ mem_insert_of_mem _ (mem_insert _ _) : e ∈ closure _)
    subst hve
    rw [← hr]
    exact ⟨v, ⟨hv.1.lt_of_ne fun h => disjoint_right.1 hdiv.disjoint he (h ▸ hγ0),
      hv.2.lt_of_ne fun h => disjoint_right.1 hdiv.disjoint he (h ▸ hγ1)⟩, rfl⟩
  obtain ⟨e, he⟩ := hne
  refine ⟨e, Subset.antisymm (fun e' he' => mem_singleton_iff.2 ?_) (singleton_subset_iff.2 he)⟩
  obtain ⟨s, hs, rfl⟩ := hr.symm.le he'.2
  obtain ⟨t, ht, rfl⟩ := hr.symm.le he.2
  by_contra hst
  wlog hlt : s < t generalizing s t
  · exact this t ht he s hs he' (fun h => hst h.symm)
      (lt_of_le_of_ne (not_lt.1 hlt) fun h => hst (h ▸ rfl))
  -- the next edge after `s`
  set T : Set ℝ := {u ∈ Ioc s t | γ u ∈ E}
  have hT : T.Finite := Finite.of_finite_image (hdiv.finite'.subset
    (image_subset_iff.2 fun u (hu : u ∈ T) => hu.2)) (hγ.injOn_Ico.mono
      (fun u hu => ⟨hs.1.le.trans hu.1.1.le, hu.1.2.trans_lt ht.2⟩ : T ⊆ Ico 0 1))
  obtain ⟨t', ht', hmin⟩ := hT.exists_minimalFor id T ⟨t, ⟨hlt, le_rfl⟩, he.1⟩
  have hm : (s + t') / 2 ∈ Ioo s t' := ⟨by linarith [ht'.1.1], by linarith [ht'.1.1]⟩
  have ht'1 : t' < 1 := ht'.1.2.trans_lt ht.2
  have hmI : (s + t') / 2 ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hm.1, hm.2.trans ht'1⟩
  have hmV := connectedComponentIn_subset _ _ (hr ▸ mem_image_of_mem γ hmI)
  have hm' : γ ((s + t') / 2) ∈ G \ (V ∪ E) := ⟨hmV.1, fun h => h.elim hmV.2 fun hmE =>
    hm.2.not_ge (hmin (j := (s + t') / 2) ⟨⟨hm.1, hm.2.le.trans ht'.1.2⟩, hmE⟩ hm.2.le)⟩
  obtain ⟨a, ha, e', -, hcl⟩ := hdiv.segment _ hm'
    (segment_subset_interior hdiv.straight hxi (hr ▸ mem_image_of_mem γ hmI))
  have hC : connectedComponentIn (G \ (V ∪ E)) (γ ((s + t') / 2)) ⊆ γ '' Ioo s t' :=
    hγ.subset_image_Ioo isPreconnected_connectedComponentIn
      ((connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)).trans
        (by
          rw [hr, connectedComponentIn_eq (hr ▸ mem_image_of_mem γ hmI :
            γ ((s + t') / 2) ∈ connectedComponentIn (G \ V) x)]))
      hs.1.le ht'1.le (fun h => (connectedComponentIn_subset _ _ h).2 (Or.inr he'.1))
      (fun h => (connectedComponentIn_subset _ _ h).2 (Or.inr ht'.2)) hm
      (mem_connectedComponentIn hm')
  obtain ⟨v, hv, hve⟩ := closure_minimal (hC.trans (image_mono Ioo_subset_Icc_self))
    (isCompact_Icc.image_of_continuousOn (hγ.smooth.continuousOn.mono
      (Icc_subset_Icc hs.1.le ht'1.le))).isClosed (hcl ▸ mem_insert _ _ : a ∈ closure _)
  exact hno v ⟨hs.1.trans_le hv.1, hv.2.trans_lt ht'1⟩ (hve ▸ ha)

/-- **Every choice of one edge on each inner segment is a division.** -/
theorem IsDivision.of_choice (hG : IsNet G) (hMV : M ⊆ V) (hV : V.Finite) (hVG : V ⊆ G)
    (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ),
      W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π])
    (hcircle : ∀ x ∈ (𝓡∂ 2).boundary X,
      (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ V).Nonempty)
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty)
    (hE : E.Finite) (hEG : E ⊆ (G \ V) ∩ (𝓡∂ 2).interior X)
    (hsub : ∀ x ∈ G \ V, (E ∩ connectedComponentIn (G \ V) x).Subsingleton)
    (hne : ∀ x ∈ G \ V, x ∈ (𝓡∂ 2).interior X →
      (E ∩ connectedComponentIn (G \ V) x).Nonempty) :
    IsDivision M G V E := by
  obtain ⟨E', hE', hdiv, -⟩ := exists_isDivision hG hMV hV hVG (Q := ∅) finite_empty hstraight
    hcircle hmeet hE hEG hsub
  rwa [show E = E' from Subset.antisymm hE' fun e he => ?_]
  have heV : e ∈ G \ V := ⟨hdiv.subset' he, disjoint_right.1 hdiv.disjoint he⟩
  obtain ⟨e₀, he₀⟩ := hne e heV (hdiv.edge_interior e he)
  obtain ⟨e₁, he₁⟩ := hdiv.exists_edge hG heV (hdiv.edge_interior e he)
  have h0 : e₀ ∈ ({e₁} : Set X) := he₁ ▸ ⟨hE' he₀.1, he₀.2⟩
  have h1 : e ∈ ({e₁} : Set X) := he₁ ▸ ⟨he, mem_connectedComponentIn heV⟩
  rw [mem_singleton_iff] at h0 h1
  rw [h1, ← h0]
  exact he₀.1

end FRS

end DefectTQFT

end
