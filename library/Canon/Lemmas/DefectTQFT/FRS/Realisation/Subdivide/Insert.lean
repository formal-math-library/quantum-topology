/-
Sliding an edge of a division and inserting a vertex.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Choice

/-!
# Changing a division

An edge of a division may be slid along its segment, a vertex inserted in a segment inside the
surface with an edge on either side, or on the boundary alone.  Outside a disc off the vertices,
crossed by one open piece of the net, each point of the net reaches a vertex.

## Main results

* `DefectTQFT.FRS.IsDivision.slide`, `DefectTQFT.FRS.IsDivision.insert_interior`,
  `DefectTQFT.FRS.IsDivision.insert_boundary`.
* `DefectTQFT.FRS.IsDivision.exists_reach`.
-/

open Set Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The open disc meets a star in a connected set. -/
theorem Net.IsStar.isPreconnected_inter_openPart {n : ℕ} {G : Set X} {W : Net.Disc X}
    {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ) : _root_.IsPreconnected (G ∩ W.openPart) := by
  rw [show G ∩ W.openPart = ⋃ r : Ioo 0 W.radius,
      G ∩ (W.shrink r r.2.1 r.2.2.le).carrier from Subset.antisymm ?_ ?_]
  · refine isPreconnected_iUnion ⟨W.centrePt, mem_iInter.2 fun r => ⟨h.centrePt_mem, ?_⟩⟩
      fun r => (h.shrink r.2.1 r.2.2.le).isConnected_inter_carrier.isPreconnected
    exact (W.shrink r r.2.1 r.2.2.le).openPart_subset_carrier
      (W.shrink r r.2.1 r.2.2.le).centrePt_mem_openPart
  · rintro x ⟨hxG, hx, hxd⟩
    have hR := W.radius_pos
    refine mem_iUnion.2 ⟨⟨max (dist (W.coord x) W.centre) (W.radius / 2),
      lt_max_of_lt_right (by linarith), max_lt (Metric.mem_ball.1 hxd) (by linarith)⟩, hxG, hx, ?_⟩
    exact Metric.mem_closedBall.2 (le_max_left _ _)
  · refine iUnion_subset fun r x hx => ⟨hx.1, hx.2.1, ?_⟩
    exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx.2.2).trans_lt r.2.2)

/-- A part between chosen points without a new one is a part between them. -/
theorem Net.component_insert_eq {X : Type*} [TopologicalSpace X] {G V : Set X} {v y : X}
    (hy : y ∈ G \ insert v V) (hv : v ∉ connectedComponentIn (G \ V) y) :
    connectedComponentIn (G \ insert v V) y = connectedComponentIn (G \ V) y :=
  (connectedComponentIn_mono _ (sdiff_subset_sdiff_right (subset_insert _ _))).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hy.1, fun h => hy.2 (mem_insert_of_mem _ h)⟩)
      fun _ hz => ⟨(connectedComponentIn_subset _ _ hz).1, fun h => h.elim (fun e => hv (e ▸ hz))
        (connectedComponentIn_subset _ _ hz).2⟩)

namespace FRS.IsDivision

open Net

variable {M G V E : Set X} (hdiv : IsDivision M G V E) (hG : IsNet G)
  [T2Space X] [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace X]
include hdiv hG

/-- **Outside a disc off the vertices**, crossed by one piece of the net, each point of the net is
joined to a vertex. -/
theorem exists_reach {W : Disc X} (hW : Disjoint W.carrier V)
    (hpre : _root_.IsPreconnected (G ∩ W.openPart)) {x : X} (hx : x ∈ G) (hxW : x ∉ W.openPart) :
    ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ W.openPart ∧
      (S ∩ V).Nonempty := by
  by_cases hxV : x ∈ V
  · exact ⟨{x}, isCompact_singleton, isPreconnected_singleton, rfl,
      singleton_subset_iff.2 ⟨hx, hxW⟩, x, rfl, hxV⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hr⟩ := hdiv.exists_arc hG ⟨hx, hxV⟩
  obtain ⟨s, hs, rfl⟩ := hr.symm.le (mem_connectedComponentIn (F := G \ V) ⟨hx, hxV⟩)
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ G := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h0
    · exact hdiv.subset hγ0
    rcases hu.2.eq_or_lt with rfl | h1
    · exact hdiv.subset hγ1
    exact (connectedComponentIn_subset _ _ (hr ▸ mem_image_of_mem γ
      (show u ∈ Ioo 0 1 from ⟨h0, h1⟩))).1
  have hS : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → s ∈ Icc a b → (γ a ∈ V ∨ γ b ∈ V) →
      (∀ u ∈ Icc a b, γ u ∉ W.openPart) → ∃ S, IsCompact S ∧ _root_.IsPreconnected S ∧ γ s ∈ S ∧
        S ⊆ G \ W.openPart ∧ (S ∩ V).Nonempty := fun a b ha hb hsab hV hW' => by
    have hc := hγ.smooth.continuousOn.mono (Icc_subset_Icc ha hb)
    refine ⟨γ '' Icc a b, isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image γ hc,
      ⟨s, hsab, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hin u ⟨ha.trans hu.1, hu.2.trans hb⟩, hW' u hu⟩
    · rcases hV with h | h
      exacts [⟨_, ⟨a, left_mem_Icc.2 (hsab.1.trans hsab.2), rfl⟩, h⟩,
        ⟨_, ⟨b, right_mem_Icc.2 (hsab.1.trans hsab.2), rfl⟩, h⟩]
  by_cases hu : ∀ u ∈ Icc 0 s, γ u ∉ W.openPart
  · exact hS 0 s le_rfl hs.2.le ⟨hs.1.le, le_rfl⟩ (Or.inl hγ0) hu
  by_cases hw : ∀ u ∈ Icc s 1, γ u ∉ W.openPart
  · exact hS s 1 hs.1.le le_rfl ⟨le_rfl, hs.2.le⟩ (Or.inr hγ1) hw
  push Not at hu hw
  obtain ⟨u, hu, huW⟩ := hu
  obtain ⟨w, hw, hwW⟩ := hw
  have hu0 : 0 < u := hu.1.lt_of_ne fun h =>
    disjoint_left.1 hW (W.openPart_subset_carrier huW) (h ▸ hγ0)
  have hus : u < s := hu.2.lt_of_ne fun h => hxW (h ▸ huW)
  have hsw : s < w := hw.1.lt_of_ne fun h => hxW (h.symm ▸ hwW)
  have hw1 : w < 1 := hw.2.lt_of_ne fun h =>
    disjoint_left.1 hW (W.openPart_subset_carrier hwW) (h ▸ hγ1)
  have huC : γ u ∈ G ∩ W.openPart := ⟨hin u ⟨hu.1, hus.le.trans hs.2.le⟩, huW⟩
  have hsub : G ∩ W.openPart ⊆ γ '' Ioo 0 1 := by
    rw [hr, _root_.connectedComponentIn_eq (hr ▸ mem_image_of_mem γ
      (show u ∈ Ioo 0 1 from ⟨hu0, hus.trans hs.2⟩) :
        γ u ∈ connectedComponentIn (G \ V) (γ s))]
    exact hpre.subset_connectedComponentIn huC
      fun y hy => ⟨hy.1, disjoint_left.1 hW (W.openPart_subset_carrier hy.2)⟩
  obtain ⟨v, hv, hve⟩ := hγ.subset_image_Ioo hpre hsub le_rfl hs.2.le
    (fun h => disjoint_left.1 hW (W.openPart_subset_carrier h.2) hγ0) (fun h => hxW h.2)
    ⟨hu0, hus⟩ huC
    (show γ w ∈ G ∩ W.openPart from ⟨hin w ⟨hs.1.le.trans hw.1, hw.2⟩, hwW⟩)
  exact absurd (hγ.injOn_Ico ⟨hv.1.le, hv.2.trans hs.2⟩ ⟨(hs.1.trans hsw).le, hw1⟩ hve)
    (hv.2.trans hsw).ne

/-- An edge may be put anywhere on its segment. -/
theorem slide {e e' : X} (he : e ∈ E) (he' : e' ∈ connectedComponentIn (G \ V) e) :
    IsDivision M G V (insert e' (E \ {e})) := by
  have heV : e ∈ G \ V := ⟨hdiv.subset' he, disjoint_right.1 hdiv.disjoint he⟩
  have hσ := connectedComponentIn_eq he'
  refine of_choice hG hdiv.marks hdiv.finite hdiv.subset hdiv.straight hdiv.circle
    (fun _ => hdiv.component_inter_vertices hG) (hdiv.finite'.sdiff.insert e')
    (insert_subset ⟨connectedComponentIn_subset _ _ he',
      segment_subset_interior hdiv.straight (hdiv.edge_interior e he) he'⟩
      fun q hq => ⟨⟨hdiv.subset' hq.1, disjoint_right.1 hdiv.disjoint hq.1⟩,
        hdiv.edge_interior q hq.1⟩) (fun x hx => ?_) fun x hx hxi => ?_
  · intro a ha b hb
    have key : ∀ q ∈ insert e' (E \ {e}), q ∈ connectedComponentIn (G \ V) x →
        e' ∈ connectedComponentIn (G \ V) x → q = e' := by
      rintro q (rfl | hq) hqx hex
      · rfl
      obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG heV (hdiv.edge_interior e he)
      have hcx : connectedComponentIn (G \ V) x = connectedComponentIn (G \ V) e :=
        (connectedComponentIn_eq hex).trans hσ.symm
      have h1 : q ∈ ({e₀} : Set X) := he₀ ▸ ⟨hq.1, hcx ▸ hqx⟩
      have h2 : e ∈ ({e₀} : Set X) := he₀ ▸ ⟨he, mem_connectedComponentIn heV⟩
      exact absurd ((mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm) hq.2
    by_cases hex : e' ∈ connectedComponentIn (G \ V) x
    · rw [key a ha.1 ha.2 hex, key b hb.1 hb.2 hex]
    rcases ha.1 with rfl | ha'
    · exact absurd ha.2 hex
    rcases hb.1 with rfl | hb'
    · exact absurd hb.2 hex
    obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG hx
      (segment_subset_interior hdiv.straight (hdiv.edge_interior a ha'.1)
        (connectedComponentIn_eq ha.2 ▸ mem_connectedComponentIn hx))
    have h1 : a ∈ ({e₀} : Set X) := he₀ ▸ ⟨ha'.1, ha.2⟩
    have h2 : b ∈ ({e₀} : Set X) := he₀ ▸ ⟨hb'.1, hb.2⟩
    exact (mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm
  · obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG hx hxi
    have h0 : e₀ ∈ E ∩ connectedComponentIn (G \ V) x := he₀ ▸ rfl
    by_cases hee : e₀ = e
    · subst hee
      exact ⟨e', mem_insert _ _, connectedComponentIn_eq h0.2 ▸ he'⟩
    · exact ⟨e₀, mem_insert_of_mem _ ⟨h0.1, hee⟩, h0.2⟩

/-- A boundary point may be added to the vertices. -/
theorem insert_boundary {v : X} (hv : v ∈ (𝓡∂ 2).boundary X) :
    IsDivision M G (insert v V) E := by
  have hvi : v ∉ (𝓡∂ 2).interior X := by
    rw [← ModelWithCorners.compl_boundary]
    exact fun h => h hv
  have hoff : ∀ y ∈ G \ insert v V, y ∈ (𝓡∂ 2).interior X →
      connectedComponentIn (G \ insert v V) y = connectedComponentIn (G \ V) y := fun y hy hyi =>
    component_insert_eq hy fun h => hvi (segment_subset_interior hdiv.straight hyi h)
  refine of_choice hG (hdiv.marks.trans (subset_insert _ _)) (hdiv.finite.insert v)
    (insert_subset (hG.boundary_subset hv) hdiv.subset)
    (fun x hx => hdiv.straight x ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩)
    (fun x hx => (hdiv.circle x hx).mono (inter_subset_inter_right _ (subset_insert _ _)))
    (fun x hx => (hdiv.component_inter_vertices hG hx).mono
      (inter_subset_inter_right _ (subset_insert _ _))) hdiv.finite'
    (fun e he => ⟨⟨hdiv.subset' he, fun h => h.elim (fun h' => hvi (h' ▸ hdiv.edge_interior e he))
      (disjoint_right.1 hdiv.disjoint he)⟩, hdiv.edge_interior e he⟩) (fun x hx => ?_)
    fun x hx hxi => ?_
  · intro a ha b hb
    have hxi : x ∈ (𝓡∂ 2).interior X := by
      refine segment_subset_interior (V := insert v V)
        (fun y hy => hdiv.straight y ⟨hy.1, fun h => hy.2 (mem_insert_of_mem _ h)⟩)
        (hdiv.edge_interior a ha.1) ?_
      rw [← connectedComponentIn_eq ha.2]
      exact mem_connectedComponentIn hx
    obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩ hxi
    rw [hoff x hx hxi] at ha hb
    exact (mem_singleton_iff.1 (he₀ ▸ ha : a ∈ ({e₀} : Set X))).trans
      (mem_singleton_iff.1 (he₀ ▸ hb : b ∈ ({e₀} : Set X))).symm
  · obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩ hxi
    rw [hoff x hx hxi]
    exact ⟨e₀, he₀ ▸ rfl⟩

/-- **A vertex inserted in a segment**, with an edge on either side of it. -/
theorem insert_interior {γ : ℝ → X} (hγ : IsRegularArc γ) {e : X} (he : e ∈ E) (hγ0 : γ 0 ∈ V)
    (hγ1 : γ 1 ∈ V) (hr : γ '' Ioo 0 1 = connectedComponentIn (G \ V) e) {s₁ s₀ s₂ : ℝ}
    (h1 : 0 < s₁) (h10 : s₁ < s₀) (h02 : s₀ < s₂) (h2 : s₂ < 1) :
    IsDivision M G (insert (γ s₀) V) (insert (γ s₁) (insert (γ s₂) (E \ {e}))) := by
  have heV : e ∈ G \ V := ⟨hdiv.subset' he, disjoint_right.1 hdiv.disjoint he⟩
  obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG heV (hdiv.edge_interior e he)
  have hee : e₀ = e := (mem_singleton_iff.1
    (he₀ ▸ ⟨he, mem_connectedComponentIn heV⟩ : e ∈ ({e₀} : Set X))).symm
  subst hee
  have hmem : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ connectedComponentIn (G \ V) e₀ := fun u hu =>
    hr ▸ mem_image_of_mem γ hu
  have hI : s₀ ∈ Ioo (0 : ℝ) 1 ∧ s₁ ∈ Ioo (0 : ℝ) 1 ∧ s₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨⟨h1.trans h10, h02.trans h2⟩, ⟨h1, (h10.trans h02).trans h2⟩, ⟨(h1.trans h10).trans h02, h2⟩⟩
  have hne : ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ s₀ → γ u ≠ γ s₀ := fun u hu hne h =>
    hne (hγ.injOn_Ico (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self hI.1) h)
  have hnotV : ∀ u ∈ Ioo (0 : ℝ) 1, u ≠ s₀ → γ u ∈ G \ insert (γ s₀) V := fun u hu hu' =>
    ⟨(connectedComponentIn_subset _ _ (hmem u hu)).1, fun h => h.elim (hne u hu hu')
      (connectedComponentIn_subset _ _ (hmem u hu)).2⟩
  -- the two halves
  have hleft : ∀ u ∈ Ioo 0 s₀,
      connectedComponentIn (G \ insert (γ s₀) V) (γ u) = γ '' Ioo 0 s₀ := fun u hu =>
    hγ.component_eq le_rfl hI.1.2.le hu
      ((connectedComponentIn_mono _ (sdiff_subset_sdiff_right (subset_insert _ _))).trans (by
        rw [hr, connectedComponentIn_eq (hmem u ⟨hu.1, hu.2.trans hI.1.2⟩)]))
      (by rintro _ ⟨w, hw, rfl⟩; exact hnotV w ⟨hw.1, hw.2.trans hI.1.2⟩ hw.2.ne)
      (fun h => h.2 (mem_insert_of_mem _ hγ0)) fun h => h.2 (mem_insert _ _)
  have hright : ∀ u ∈ Ioo s₀ 1,
      connectedComponentIn (G \ insert (γ s₀) V) (γ u) = γ '' Ioo s₀ 1 := fun u hu =>
    hγ.component_eq hI.1.1.le le_rfl hu
      ((connectedComponentIn_mono _ (sdiff_subset_sdiff_right (subset_insert _ _))).trans (by
        rw [hr, connectedComponentIn_eq (hmem u ⟨hI.1.1.trans hu.1, hu.2⟩)]))
      (by rintro _ ⟨w, hw, rfl⟩; exact hnotV w ⟨hI.1.1.trans hw.1, hw.2⟩ hw.1.ne')
      (fun h => h.2 (mem_insert _ _)) fun h => h.2 (mem_insert_of_mem _ hγ1)
  -- which edge lies in the part of a point
  have hcase : ∀ x ∈ G \ insert (γ s₀) V, ∀ q ∈ E \ {e₀},
      q ∈ connectedComponentIn (G \ insert (γ s₀) V) x →
        x ∉ connectedComponentIn (G \ V) e₀ := fun x _ q hq hqx hxσ => by
    have : q ∈ E ∩ connectedComponentIn (G \ V) e₀ := ⟨hq.1, connectedComponentIn_eq hxσ ▸
      connectedComponentIn_mono _ (sdiff_subset_sdiff_right (subset_insert _ _)) hqx⟩
    rw [he₀] at this
    exact hq.2 this
  refine of_choice hG (hdiv.marks.trans (subset_insert _ _)) (hdiv.finite.insert _)
    (insert_subset (connectedComponentIn_subset _ _ (hmem s₀ hI.1)).1 hdiv.subset)
    (fun x hx => hdiv.straight x ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩)
    (fun x hx => (hdiv.circle x hx).mono (inter_subset_inter_right _ (subset_insert _ _)))
    (fun x hx => (hdiv.component_inter_vertices hG hx).mono
      (inter_subset_inter_right _ (subset_insert _ _))) ((hdiv.finite'.sdiff.insert _).insert _)
    ?_ (fun x hx => ?_) fun x hx hxi => ?_
  · refine insert_subset ⟨hnotV _ hI.2.1 h10.ne, segment_subset_interior hdiv.straight
      (hdiv.edge_interior _ he) (hmem _ hI.2.1)⟩ (insert_subset ⟨hnotV _ hI.2.2 h02.ne',
      segment_subset_interior hdiv.straight (hdiv.edge_interior _ he) (hmem _ hI.2.2)⟩
      fun q hq => ⟨⟨hdiv.subset' hq.1, ?_⟩, hdiv.edge_interior q hq.1⟩)
    rintro (rfl | h)
    · have : γ s₀ ∈ E ∩ connectedComponentIn (G \ V) e₀ := ⟨hq.1, hmem s₀ hI.1⟩
      rw [he₀] at this
      exact hq.2 this
    · exact disjoint_right.1 hdiv.disjoint hq.1 h
  · by_cases hxσ : x ∈ connectedComponentIn (G \ V) e₀
    · obtain ⟨u, hu, rfl⟩ := hr.symm.le hxσ
      rcases lt_or_gt_of_ne (fun h : u = s₀ => hx.2 (h ▸ mem_insert _ _)) with h | h
      · refine Subsingleton.anti (subsingleton_singleton (a := γ s₁)) fun q hq => ?_
        rcases hq.1 with rfl | rfl | hq'
        · rfl
        · obtain ⟨w, hw, hwe⟩ := (hleft u ⟨hu.1, h⟩).le hq.2
          have := hγ.injOn_Ico ⟨hw.1.le, hw.2.trans hI.1.2⟩ (Ioo_subset_Ico_self hI.2.2) hwe
          linarith [hw.2]
        · exact absurd hxσ (hcase _ hx q hq' hq.2)
      · refine Subsingleton.anti (subsingleton_singleton (a := γ s₂)) fun q hq => ?_
        rcases hq.1 with rfl | rfl | hq'
        · obtain ⟨w, hw, hwe⟩ := (hright u ⟨h, hu.2⟩).le hq.2
          have := hγ.injOn_Ico ⟨(hI.1.1.trans hw.1).le, hw.2⟩ (Ioo_subset_Ico_self hI.2.1) hwe
          linarith [hw.1]
        · rfl
        · exact absurd hxσ (hcase _ hx q hq' hq.2)
    · intro a ha b hb
      have hin : ∀ q ∈ insert (γ s₁) (insert (γ s₂) (E \ {e₀})),
          q ∈ connectedComponentIn (G \ insert (γ s₀) V) x →
            q ∈ E ∩ connectedComponentIn (G \ V) x := by
        intro q hq hqx
        have hqx' := connectedComponentIn_mono _
          (sdiff_subset_sdiff_right (subset_insert _ _)) hqx
        refine ⟨?_, hqx'⟩
        rcases hq with rfl | rfl | hq
        · exact absurd ((connectedComponentIn_eq hqx').trans (connectedComponentIn_eq
            (hmem _ hI.2.1)).symm ▸ mem_connectedComponentIn
              ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩) hxσ
        · exact absurd ((connectedComponentIn_eq hqx').trans (connectedComponentIn_eq
            (hmem _ hI.2.2)).symm ▸ mem_connectedComponentIn
              ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩) hxσ
        · exact hq.1
      have h := hin a ha.1 ha.2
      obtain ⟨e', he'⟩ := hdiv.exists_edge hG ⟨hx.1, fun h' => hx.2 (mem_insert_of_mem _ h')⟩
        (segment_subset_interior hdiv.straight (hdiv.edge_interior a h.1)
          (connectedComponentIn_eq h.2 ▸ mem_connectedComponentIn
            ⟨hx.1, fun h' => hx.2 (mem_insert_of_mem _ h')⟩))
      exact (mem_singleton_iff.1 (he' ▸ h : a ∈ ({e'} : Set X))).trans
        (mem_singleton_iff.1 (he' ▸ hin b hb.1 hb.2 : b ∈ ({e'} : Set X))).symm
  · have hxV : x ∈ G \ V := ⟨hx.1, fun h => hx.2 (mem_insert_of_mem _ h)⟩
    by_cases hxσ : x ∈ connectedComponentIn (G \ V) e₀
    · obtain ⟨u, hu, rfl⟩ := hr.symm.le hxσ
      rcases lt_or_gt_of_ne (fun h : u = s₀ => hx.2 (h ▸ mem_insert _ _)) with h | h
      · exact ⟨γ s₁, mem_insert _ _, (hleft u ⟨hu.1, h⟩).symm ▸ ⟨s₁, ⟨h1, h10⟩, rfl⟩⟩
      · exact ⟨γ s₂, mem_insert_of_mem _ (mem_insert _ _),
          (hright u ⟨h, hu.2⟩).symm ▸ ⟨s₂, ⟨h02, h2⟩, rfl⟩⟩
    · obtain ⟨e', he'⟩ := hdiv.exists_edge hG hxV hxi
      have h' : e' ∈ E ∩ connectedComponentIn (G \ V) x := he' ▸ rfl
      refine ⟨e', mem_insert_of_mem _ (mem_insert_of_mem _ ⟨h'.1, fun h => hxσ ?_⟩), ?_⟩
      · rw [show e' = e₀ from h] at h'
        rw [← connectedComponentIn_eq h'.2]
        exact mem_connectedComponentIn hxV
      · rw [component_insert_eq hx fun h => hxσ ?_]
        · exact h'.2
        · rw [connectedComponentIn_eq (hmem s₀ hI.1), ← connectedComponentIn_eq h]
          exact mem_connectedComponentIn hxV

end FRS.IsDivision

end DefectTQFT

end
