/-
Moves that follow a homeomorphism inside a disc.
-/
import Canon.FoamCategories.Ball.Proofs.DiscTransition
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameMoves
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.StandardMoves
import Canon.Lemmas.FloerLinks.InnerMoves.FrameChoice

/-!
# Moves that follow a homeomorphism in a disc

Let a homeomorphism rest off the interior of a round disc and carry one diagram onto another,
crossings and directions included.  Rescaled into small copies of the two tangles it rests off a
frame round the centre, where moves follow it; with the moves that shrink the tangles this gives
a chain of moves in the disc that follows the homeomorphism along the free arcs.

## Main results

* `FloerLinks.InnerMoves.InnerChain.continuousOn_mapsTo`: the map of a chain keeps free points.
* `FloerLinks.InnerMoves.exists_innerChain_of_transition`: the chain.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching LocalMaps

variable {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {o : ℝ × ℝ} {r : ℝ}

/-- The map of a chain of moves is continuous on the free points and keeps them free. -/
theorem InnerChain.continuousOn_mapsTo {s : ℝ × ℝ → ℝ × ℝ} (h : InnerChain U m D D' s) :
    ContinuousOn s (freeSupport D) ∧ MapsTo s (freeSupport D) (freeSupport D') := by
  induction h with
  | refl D => exact ⟨continuousOn_id, mapsTo_id _⟩
  | cut _ _ _ hs =>
    exact ⟨continuousOn_id, (freeSupport_of_isSegmentSubdivision hs).2 ▸ mapsTo_id _⟩
  | uncut _ _ _ hs =>
    exact ⟨continuousOn_id, (freeSupport_of_isSegmentSubdivision hs).2 ▸ mapsTo_id _⟩
  | move T hT s _ _ _ _ hs _ => exact ⟨hs.1.mono fun _ hy => hy.1, hs.2⟩
  | trans _ _ ih ih' => exact ⟨ih'.1.comp ih.1 ih.2, ih'.2.comp ih.2⟩

/-- The segments in the disc are the closure of what the diagram has inside it. -/
theorem closure_support_inter_interior (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) :
    closure (diagramSupport D ∩ interior U) =
      ⋃ e ∈ {e | InDisc D U e}, segment ℝ (D.tail e) (D.head e) := by
  refine Subset.antisymm (closure_minimal ?_ ?_) (iUnion₂_subset fun e he => ?_)
  · rintro x ⟨hx, hi⟩
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    exact mem_iUnion₂.2 ⟨e, by_contra fun hn => notMem_interior_of_not_inDisc hfit hn he hi, he⟩
  · refine (Set.toFinite _).isClosed_biUnion fun e _ => ?_
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  · rw [← closure_openSegment]
    exact closure_mono fun x hx => ⟨mem_iUnion.2 ⟨e, openSegment_subset_segment ℝ _ _ hx⟩,
      hU.openSegment_subset he.1 he.2 (D.tail_ne_head e) hx⟩

/-- A segment that starts on the rim has a segment starting there in the other diagram. -/
theorem exists_inDisc_tail (hag : AgreeOutside D D' U m) (hrim : TouchesRimAtEnds D U)
    {e : Fin D.numEdges} (he : InDisc D U e) (hp : D.tail e ∉ interior U) :
    ∃ e', InDisc D' U e' ∧ D'.tail e' = D.tail e := by
  obtain ⟨f, hf, hfe⟩ := (hrim e he).1.resolve_left hp
  obtain ⟨f', -, -, hh⟩ := hag.exists_not_inDisc hf
  have hnext : D'.tail (D'.succEdge f') = D.tail e := by rw [D'.tail_succEdge, ← hh, hfe]
  refine ⟨_, by_contra fun hn => ?_, hnext⟩
  obtain ⟨g, hg, ht, -⟩ := hag.symm.exists_not_inDisc hn
  exact hg (D.tail_injective (ht.symm.trans hnext) ▸ he)

/-- A segment that ends on the rim has a segment ending there in the other diagram. -/
theorem exists_inDisc_head (hag : AgreeOutside D D' U m) (hrim : TouchesRimAtEnds D U)
    {e : Fin D.numEdges} (he : InDisc D U e) (hp : D.head e ∉ interior U) :
    ∃ e', InDisc D' U e' ∧ D'.head e' = D.head e := by
  obtain ⟨f, hf, hfe⟩ := (hrim e he).2.resolve_left hp
  obtain ⟨f', -, ht, -⟩ := hag.exists_not_inDisc hf
  obtain ⟨q, hq, -⟩ := D'.existsUnique_prev f'
  have hprev : D'.head q = D.head e := by rw [hq, ← ht, hfe]
  refine ⟨q, by_contra fun hn => ?_, hprev⟩
  obtain ⟨g, hg, -, hh⟩ := hag.symm.exists_not_inDisc hn
  exact hg (D.head_injective (hh.symm.trans hprev) ▸ he)

namespace IsShrunk

variable (h : IsShrunk U m o r D E)
include h

/-- The copy of a segment in the disc. -/
theorem exists_copy {e : Fin D.numEdges} (he : InDisc D U e) : ∃ a, InDisc E U a ∧
    E.tail a = homothety o r (D.tail e) ∧ E.head a = homothety o r (D.head e) := by
  obtain ⟨a, ha, hx⟩ : (homothety o r (D.tail e), homothety o r (D.head e)) ∈
      {x | ∃ a, InDisc E U a ∧ x = (E.tail a, E.head a)} :=
    h.inside ▸ .inl (.inl ⟨e, he, rfl⟩)
  exact ⟨a, ha, (Prod.mk.inj hx).1.symm, (Prod.mk.inj hx).2.symm⟩

/-- The stub at a start on the rim. -/
theorem exists_stub_tail {e : Fin D.numEdges} (he : InDisc D U e)
    (hp : D.tail e ∉ interior U) : ∃ a, InDisc E U a ∧
      E.tail a = D.tail e ∧ E.head a = homothety o r (D.tail e) := by
  obtain ⟨a, ha, hx⟩ : (D.tail e, homothety o r (D.tail e)) ∈
      {x | ∃ a, InDisc E U a ∧ x = (E.tail a, E.head a)} :=
    h.inside ▸ .inl (.inr ⟨e, he, hp, rfl⟩)
  exact ⟨a, ha, (Prod.mk.inj hx).1.symm, (Prod.mk.inj hx).2.symm⟩

/-- The stub at a stop on the rim. -/
theorem exists_stub_head {e : Fin D.numEdges} (he : InDisc D U e)
    (hp : D.head e ∉ interior U) : ∃ a, InDisc E U a ∧
      E.tail a = homothety o r (D.head e) ∧ E.head a = D.head e := by
  obtain ⟨a, ha, hx⟩ : (homothety o r (D.head e), D.head e) ∈
      {x | ∃ a, InDisc E U a ∧ x = (E.tail a, E.head a)} :=
    h.inside ▸ .inr ⟨e, he, hp, rfl⟩
  exact ⟨a, ha, (Prod.mk.inj hx).1.symm, (Prod.mk.inj hx).2.symm⟩

/-- The segments of the shrunk tangle are copies and stubs. -/
theorem cases_of_inDisc {a : Fin E.numEdges} (ha : InDisc E U a) :
    (∃ e, InDisc D U e ∧ E.tail a = homothety o r (D.tail e) ∧
        E.head a = homothety o r (D.head e)) ∨
      (∃ e, InDisc D U e ∧ D.tail e ∉ interior U ∧ E.tail a = D.tail e ∧
        E.head a = homothety o r (D.tail e)) ∨
      ∃ e, InDisc D U e ∧ D.head e ∉ interior U ∧ E.tail a = homothety o r (D.head e) ∧
        E.head a = D.head e := by
  have hmem : (E.tail a, E.head a) ∈ {x | ∃ a, InDisc E U a ∧ x = (E.tail a, E.head a)} :=
    ⟨a, ha, rfl⟩
  rw [h.inside] at hmem
  obtain (⟨e, he, hx⟩ | ⟨e, he, hp, hx⟩) | ⟨e, he, hp, hx⟩ := hmem
  · exact .inl ⟨e, he, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2⟩
  · exact .inr (.inl ⟨e, he, hp, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2⟩)
  · exact .inr (.inr ⟨e, he, hp, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2⟩)

/-- The shrunk tangle fits the disc with the corners of its crossings inside. -/
theorem isInner (H : IsInner D U m) (ho : o ∈ interior U) (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsInner E U m where
  agree := h.agree.symm.trans h.agree
  apart := h.apart
  rim := h.rim
  corners_mem c' hc := by
    rw [h.corners_eq (c := Fin.cast h.numCrossings_eq c') rfl hc]
    exact image_subset_iff.2 fun z hz =>
      H.homothety_mem_interior ho hr (interior_subset (H.corners_mem _ hc hz))

end IsShrunk

section Conjugated

variable {G g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A stub is off the copy of the interior. -/
theorem notMem_image_interior_of_stub (hU : Convex ℝ U) (ho : o ∈ interior U)
    (hr : r ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∉ interior U) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ p (homothety o r p)) : z ∉ homothety o r '' interior U := by
  rintro ⟨y, hy, rfl⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨u, hu, hyz⟩ := hz
  have hw : 0 < 1 - u + u * r := by nlinarith [hu.1, hu.2, hr.1, hr.2]
  have hle : r ≤ 1 - u + u * r := by nlinarith [hu.1, hu.2, hr.1, hr.2]
  refine hp ?_
  have hpy : p = lineMap o y (r / (1 - u + u * r)) := by
    simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, lineMap_apply_module] at hyz ⊢
    have hinv : (1 - u + u * r)⁻¹ * (1 - u + u * r) = 1 := inv_mul_cancel₀ hw.ne'
    calc p = ((1 - u + u * r)⁻¹ * (1 - u + u * r)) • (p - o) + o := by
          rw [hinv, one_smul, sub_add_cancel]
      _ = (1 - u + u * r)⁻¹ • (((1 - u) • p + u • (r • (p - o) + o)) - o) + o := by module
      _ = (1 - u + u * r)⁻¹ • ((r • (y - o) + o) - o) + o := by rw [hyz]
      _ = _ := by rw [div_eq_mul_inv]; module
  rw [hpy]
  exact hU.interior.lineMap_mem ho hy ⟨div_nonneg hr.1.le hw.le, (div_le_one hw).2 hle⟩

variable (hs : IsShrunk U m o r D E) (hs' : IsShrunk U m o r D' E')
  (hag : AgreeOutside D D' U m) (ho : o ∈ interior U) (hr : r ∈ Ioo (0 : ℝ) 1)
  (hG : ∀ x ∉ interior U, G x = x)
  (hgcopy : ∀ y, g (homothety o r y) = homothety o r (G y))
  (hgfix : ∀ x ∉ homothety o r '' interior U, g x = x)
include hs hs' hag hG hgcopy hgfix ho hr

/-- Rescaled into the copies the homeomorphism carries the one shrunk diagram onto the other. -/
theorem image_conjugated (hrim : TouchesRimAtEnds D U) (hrim' : TouchesRimAtEnds D' U)
    (himage : G '' diagramSupport D = diagramSupport D') :
    g '' diagramSupport E = diagramSupport E' := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -⟩ := id hag
  have hinner : G '' (⋃ e ∈ {e | InDisc D U e}, segment ℝ (D.tail e) (D.head e)) =
      ⋃ e ∈ {e | InDisc D' U e}, segment ℝ (D'.tail e) (D'.head e) := by
    rw [← closure_support_inter_interior hU hfit, ← closure_support_inter_interior hU hfit',
      G.image_closure, image_inter G.injective, himage]
    congr 1
    ext x
    refine and_congr_right fun _ => ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      by_contra hn
      exact hn ((G.injective (hG _ hn)).symm ▸ hy)
    · refine ⟨G.symm x, by_contra fun hn => ?_, G.apply_symm_apply x⟩
      have := hG _ hn
      rw [G.apply_symm_apply] at this
      exact hn (this ▸ hx)
  have hsmall : homothety o r '' interior U ⊆ interior U := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [homothety_eq_lineMap]
    exact hU.convex.interior.lineMap_mem ho hy ⟨hr.1.le, hr.2.le⟩
  -- one inclusion, for either direction
  have key : ∀ {D D' E E' : DrawnDiagram} {g : ℝ × ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ},
      IsShrunk U m o r D E → IsShrunk U m o r D' E' → AgreeOutside D D' U m →
      TouchesRimAtEnds D U →
      (∀ x ∉ homothety o r '' interior U, g x = x) →
      (∀ y, g (homothety o r y) = homothety o r (G y)) →
      G '' (⋃ e ∈ {e | InDisc D U e}, segment ℝ (D.tail e) (D.head e)) ⊆
        (⋃ e ∈ {e | InDisc D' U e}, segment ℝ (D'.tail e) (D'.head e)) →
      g '' diagramSupport E ⊆ diagramSupport E' := by
    intro D D' E E' g G hs hs' hag hrim hgfix hgcopy hGin
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    by_cases hin : InDisc E U a
    · rcases hs.cases_of_inDisc hin with ⟨e, he, ht, hh⟩ | ⟨e, he, hp, ht, hh⟩ |
        ⟨e, he, hp, ht, hh⟩
      · rw [ht, hh, ← image_segment] at ha
        obtain ⟨y, hy, rfl⟩ := ha
        obtain ⟨e', he', hy'⟩ := mem_iUnion₂.1
          (hGin (mem_image_of_mem G (mem_iUnion₂.2 ⟨e, he, hy⟩)))
        obtain ⟨a', -, ht', hh'⟩ := hs'.exists_copy he'
        refine mem_iUnion.2 ⟨a', ?_⟩
        rw [hgcopy, ht', hh', ← image_segment]
        exact mem_image_of_mem _ hy'
      · rw [ht, hh] at ha
        rw [hgfix x (notMem_image_interior_of_stub hU.convex ho hr hp ha)]
        obtain ⟨e', he', hte⟩ := exists_inDisc_tail hag hrim he hp
        obtain ⟨a', -, ht', hh'⟩ := hs'.exists_stub_tail he' (hte ▸ hp)
        exact mem_iUnion.2 ⟨a', by rwa [ht', hh', hte]⟩
      · rw [ht, hh, segment_symm] at ha
        rw [hgfix x (notMem_image_interior_of_stub hU.convex ho hr hp ha)]
        obtain ⟨e', he', hte⟩ := exists_inDisc_head hag hrim he hp
        obtain ⟨a', -, ht', hh'⟩ := hs'.exists_stub_head he' (hte ▸ hp)
        exact mem_iUnion.2 ⟨a', by rwa [ht', hh', hte, segment_symm]⟩
    · have hxU := notMem_interior_of_not_inDisc hs.agree.2.2.2.2.2.2.1 hin ha
      rw [hgfix x fun h => hxU (hsmall h)]
      obtain ⟨a', -, ht', hh'⟩ :=
        ((hs.agree.symm.trans hag).trans hs'.agree).exists_not_inDisc hin
      exact mem_iUnion.2 ⟨a', by rwa [← ht', ← hh']⟩
  refine Subset.antisymm (key hs hs' hag hrim hgfix hgcopy hinner.subset) fun x hx => ?_
  have hback := key (g := g.symm) (G := G.symm) hs' hs hag.symm hrim'
    (fun x hx => g.symm_apply_eq.2 (hgfix x hx).symm)
    (fun y => g.symm_apply_eq.2 (by rw [hgcopy, G.apply_symm_apply]))
    (by rw [← hinner, ← image_comp, G.symm_comp_self, image_id])
  exact ⟨g.symm x, hback (mem_image_of_mem _ hx), g.apply_symm_apply x⟩

/-- It matches the crossings. -/
theorem exists_matchesCrossings_conjugated {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (hσ : MatchesCrossings D D' G σ) : ∃ τ, MatchesCrossings E E' g τ := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -, hcross⟩ := id hag
  have hsmall : homothety o r '' interior U ⊆ interior U := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [homothety_eq_lineMap]
    exact hU.convex.interior.lineMap_mem ho hy ⟨hr.1.le, hr.2.le⟩
  -- crossings keep their side of the rim, outside their numbers
  have hside : ∀ c : Fin D.numCrossings,
      ((c : ℕ) < m → (σ c : ℕ) = c) ∧ (m ≤ (c : ℕ) → m ≤ (σ c : ℕ)) := by
    intro c
    obtain ⟨hu, hov⟩ := hσ c _ _ (point_overParam c)
    have hX : Placement.IsCrossPoint D' (σ c) (G (crossPt D c)) := ⟨hov.self_of_nhds, hu⟩
    have hP : Placement.IsCrossPoint D c (crossPt D c) := crossPt_mem c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [hG _ fun hi => ((mem_interior_iff_of_isCrossPoint hU hfit hP).1 hi).not_gt hc] at hX
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hcross c ⟨c, hc.trans_le hfit'.1⟩ rfl hc
      have hY : Placement.IsCrossPoint D' ⟨c, hc.trans_le hfit'.1⟩ (crossPt D c) :=
        ⟨e₁ ▸ e₂ ▸ hP.1, e₃ ▸ e₄ ▸ hP.2⟩
      exact congrArg Fin.val (Placement.crossPoint_injective hX hY)
    · refine (mem_interior_iff_of_isCrossPoint hU hfit' hX).1 (by_contra fun hn => ?_)
      have hi := (mem_interior_iff_of_isCrossPoint hU hfit hP).2 hc
      exact hn ((G.injective (hG _ hn)).symm ▸ hi)
  refine ⟨(finCongr hs.numCrossings_eq).trans (σ.trans (finCongr hs'.numCrossings_eq.symm)), ?_⟩
  intro c₁ s s' hX
  set c := Fin.cast hs.numCrossings_eq c₁ with hc
  set c₂ := Fin.cast hs'.numCrossings_eq.symm (σ c) with hc₂
  show g _ ∈ segment ℝ (E'.tail (E'.underEdge c₂)) (E'.head (E'.underEdge c₂)) ∧
    ∀ᶠ v in 𝓝 s, g _ ∈ segment ℝ (E'.tail (E'.overEdge c₂)) (E'.head (E'.overEdge c₂))
  rcases lt_or_ge (c₁ : ℕ) m with hlt | hge
  · obtain ⟨rfl, rfl⟩ := eq_params_of_crossesAt hX
    have hsame : (c₁ : ℕ) = c₂ := ((hside c).1 hlt).symm
    obtain ⟨e₁, e₂, e₃, e₄⟩ :=
      ((hs.agree.symm.trans hag).trans hs'.agree).2.2.2.2.2.2.2.2 c₁ c₂ hsame hlt
    have hfix : ∀ v ∈ Icc (0 : ℝ) 1, g (point E (E.overEdge c₁) v) =
        point E (E.overEdge c₁) v := fun v hv => hgfix _ fun h =>
      eq_empty_iff_forall_notMem.1 (hs.agree.2.2.2.2.2.2.1.2.2.1 c₁ hlt) _
        ⟨segment_subset_convexHull (by simp [FoamCat.corners]) (by simp [FoamCat.corners])
          (mem_segment_iff.2 ⟨v, hv, rfl⟩), hsmall h⟩
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    refine ⟨?_, ?_⟩
    · show g (point E (E.overEdge c₁) (overParam E c₁)) ∈ _
      rw [hfix _ (Ioo_subset_Icc_self (overParam_mem c₁)), point_overParam]
      exact mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (underParam_mem c₁), rfl⟩
    · filter_upwards [Icc_mem_nhds (overParam_mem c₁).1 (overParam_mem c₁).2] with v hv
      show g (point E (E.overEdge c₁) v) ∈ _
      rw [hfix v hv]
      exact mem_segment_iff.2 ⟨v, hv, rfl⟩
  · have hge' : m ≤ (σ c : ℕ) := (hside c).2 hge
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hs.crossing c c₁ rfl hge
    obtain ⟨f₁, f₂, f₃, f₄⟩ := hs'.crossing (σ c) c₂ rfl hge'
    have hXD : CrossesAt D c s s' := by
      unfold CrossesAt at hX ⊢
      rw [e₁, e₂, e₃, e₄, ← apply_lineMap, ← apply_lineMap] at hX
      exact (rescale o hr.1.ne').injective (by simpa using hX)
    obtain ⟨hu, hov⟩ := hσ c s s' hXD
    have himg : ∀ v, g (lineMap (E.tail (E.overEdge c₁)) (E.head (E.overEdge c₁)) v) =
        homothety o r (G (lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) v)) := fun v => by
      rw [e₁, e₂, ← apply_lineMap, hgcopy]
    rw [f₁, f₂, f₃, f₄, ← image_segment, ← image_segment]
    refine ⟨himg s ▸ mem_image_of_mem _ hu, hov.mono fun v hv => ?_⟩
    rw [himg v]
    exact mem_image_of_mem _ hv

/-- It carries the segments forwards. -/
theorem carriesForwards_conjugated (hrim : TouchesRimAtEnds D U)
    (hfwd : CarriesForwards D D' G) : CarriesForwards E E' g := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -⟩ := id hag
  have hsmall : homothety o r '' interior U ⊆ interior U := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hz
    rw [homothety_eq_lineMap]
    exact hU.convex.interior.lineMap_mem ho hy ⟨hr.1.le, hr.2.le⟩
  intro a t ht hfree
  have htI := Ioo_subset_Icc_self ht
  -- a segment that stands still is one of the second diagram
  have still : (∀ v ∈ Icc (0 : ℝ) 1, g (point E a v) = point E a v) →
      (∃ a', E'.tail a' = E.tail a ∧ E'.head a' = E.head a) →
      ∃ e s, s ∈ Ico (0 : ℝ) 1 ∧ g (point E a t) = point E' e s ∧
        ∀ᶠ t' in 𝓝[>] t, ∃ s' ∈ Ioc s 1, g (point E a t') = point E' e s' := by
    rintro hfix ⟨a', ht', hh'⟩
    have hpt : ∀ v, point E' a' v = point E a v := fun v => by
      rw [point, point, ht', hh']
    refine ⟨a', t, ⟨ht.1.le, ht.2⟩, (hfix t htI).trans (hpt t).symm, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT ht.2] with v hv
    exact ⟨v, hv, (hfix v ⟨ht.1.le.trans hv.1.le, hv.2⟩).trans (hpt v).symm⟩
  by_cases hin : InDisc E U a
  · rcases hs.cases_of_inDisc hin with ⟨b, hb, hta, hha⟩ | ⟨b, hb, hp, hta, hha⟩ |
      ⟨b, hb, hp, hta, hha⟩
    · have hcopy : ∀ v, point E a v = homothety o r (point D b v) := fun v => by
        rw [point, point, hta, hha, apply_lineMap]
      have hGi : G (point D b t) ∈ interior U := by
        have hi : point D b t ∈ interior U :=
          hU.openSegment_subset hb.1 hb.2 (D.tail_ne_head b) (lineMap_mem_openSegment ℝ _ _ ht)
        by_contra hn
        exact hn ((G.injective (hG _ hn)).symm ▸ hi)
      rw [hcopy, hgcopy] at hfree ⊢
      have hGfree : G (point D b t) ∈ freeSupport D' := by
        obtain ⟨a', ha'⟩ := mem_iUnion.1 hfree.1
        refine ⟨?_, fun c hc => ?_⟩
        · by_cases ha'U : InDisc E' U a'
          · rcases hs'.cases_of_inDisc ha'U with ⟨e, he, ht', hh'⟩ | ⟨e, he, hp, ht', hh'⟩ |
              ⟨e, he, hp, ht', hh'⟩
            · rw [ht', hh', ← image_segment] at ha'
              obtain ⟨y, hy, hye⟩ := ha'
              exact mem_iUnion.2 ⟨e, (rescale o hr.1.ne').injective
                (show rescale o hr.1.ne' y = rescale o hr.1.ne' (G (point D b t)) by simpa) ▸ hy⟩
            · rw [ht', hh'] at ha'
              exact absurd (mem_image_of_mem _ hGi)
                (notMem_image_interior_of_stub hU.convex ho hr hp ha')
            · rw [ht', hh', segment_symm] at ha'
              exact absurd (mem_image_of_mem _ hGi)
                (notMem_image_interior_of_stub hU.convex ho hr hp ha')
          · exact absurd (hsmall (mem_image_of_mem _ hGi))
              (notMem_interior_of_not_inDisc hs'.agree.2.2.2.2.2.2.1 ha'U ha')
        · have hm := (mem_interior_iff_of_isCrossPoint hU hfit' hc).1 hGi
          obtain ⟨f₁, f₂, f₃, f₄⟩ :=
            hs'.crossing c (Fin.cast hs'.numCrossings_eq.symm c) rfl hm
          exact hfree.2 _ ⟨by rw [f₁, f₂, ← image_segment]; exact mem_image_of_mem _ hc.1,
            by rw [f₃, f₄, ← image_segment]; exact mem_image_of_mem _ hc.2⟩
      obtain ⟨e, s, hsI, hes, hlater⟩ := hfwd b t ht hGfree
      have he : InDisc D' U e := by
        by_contra hn
        exact notMem_interior_of_not_inDisc hfit' hn
          (mem_segment_iff.2 ⟨s, Ico_subset_Icc_self hsI, rfl⟩) (hes ▸ hGi)
      obtain ⟨e', -, ht', hh'⟩ := hs'.exists_copy he
      have hcopy' : ∀ v, point E' e' v = homothety o r (point D' e v) := fun v => by
        rw [point, point, ht', hh', apply_lineMap]
      refine ⟨e', s, hsI, by rw [hes, hcopy'], hlater.mono fun v hv => ?_⟩
      obtain ⟨s', hs'I, hs''⟩ := hv
      exact ⟨s', hs'I, by rw [hcopy, hgcopy, hs'', hcopy']⟩
    · refine still (fun v hv => hgfix _ ?_) ?_
      · refine notMem_image_interior_of_stub hU.convex ho hr hp ?_
        rw [← hha, ← hta]
        exact mem_segment_iff.2 ⟨v, hv, rfl⟩
      · obtain ⟨b', hb', hbe⟩ := exists_inDisc_tail hag hrim hb hp
        obtain ⟨a', -, ht', hh'⟩ := hs'.exists_stub_tail hb' (hbe ▸ hp)
        exact ⟨a', by rw [ht', hbe, hta], by rw [hh', hbe, hha]⟩
    · refine still (fun v hv => hgfix _ ?_) ?_
      · refine notMem_image_interior_of_stub hU.convex ho hr hp ?_
        rw [segment_symm, ← hta, ← hha]
        exact mem_segment_iff.2 ⟨v, hv, rfl⟩
      · obtain ⟨b', hb', hbe⟩ := exists_inDisc_head hag hrim hb hp
        obtain ⟨a', -, ht', hh'⟩ := hs'.exists_stub_head hb' (hbe ▸ hp)
        exact ⟨a', by rw [ht', hbe, hta], by rw [hh', hbe, hha]⟩
  · refine still (fun v hv => hgfix _ fun h => notMem_interior_of_not_inDisc
      hs.agree.2.2.2.2.2.2.1 hin (mem_segment_iff.2 ⟨v, hv, rfl⟩) (hsmall h)) ?_
    obtain ⟨a', -, ht', hh'⟩ :=
      ((hs.agree.symm.trans hag).trans hs'.agree).exists_not_inDisc hin
    exact ⟨a', ht'.symm, hh'.symm⟩

end Conjugated

/-- **Moves that follow a homeomorphism in a disc.**  A homeomorphism that rests off the interior
of a round disc and carries the first diagram onto the second is followed, up to sliding along
the free arcs, by a chain of moves inside the disc. -/
theorem exists_innerChain_of_transition {ρ : ℝ} (hρ : 0 < ρ) (H : IsInner D (roundDisc o ρ) m)
    (H' : IsInner D' (roundDisc o ρ) m) (hag : AgreeOutside D D' (roundDisc o ρ) m)
    (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hG : ∀ x ∉ interior (roundDisc o ρ), G x = x)
    (himage : G '' diagramSupport D = diagramSupport D')
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hσ : MatchesCrossings D D' G σ)
    (hfwd : CarriesForwards D D' G) :
    ∃ s, InnerChain (roundDisc o ρ) m D D' s ∧
      ∀ x ∈ freeSupport D, JoinedIn (freeSupport D') (s x) (G x) := by
  set U := roundDisc o ρ with hU
  have ho : o ∈ interior U := lt_mem_interior (by nlinarith [pow_pos hρ 2])
  obtain ⟨ε, A, M, r, hA, hM, hr, hband, hcopy, hframe⟩ := exists_frame_isShrunk D D' hρ
  obtain ⟨E, t₁, _, hE, ht₁, -, hj⟩ := exists_innerChain_shrunk H ho hr
  obtain ⟨E', _, t₂, hE', -, ht₂, hj'⟩ := exists_innerChain_shrunk H' ho hr
  obtain ⟨hheight, hspecial, hinj, -⟩ := hframe D (.inl rfl) E m hE
  have hr0 : r ≠ 0 := hr.1.ne'
  set g := ((rescale o hr0).symm.trans G).trans (rescale o hr0) with hg
  have hgcopy : ∀ y, g (homothety o r y) = homothety o r (G y) := fun y => by simp [hg]
  have hgfix : ∀ x ∉ homothety o r '' interior U, g x = x := fun x hx => rescale_conj_eq hr0 hG hx
  have hgimage := image_conjugated hE hE' hag ho hr hG hgcopy hgfix H.rim H'.rim himage
  obtain ⟨τ, hτ⟩ := exists_matchesCrossings_conjugated hE hE' hag ho hr hG hgcopy hgfix hσ
  obtain ⟨k, hk, hkg⟩ := exists_innerChain_frame hA hM hband (hE.isInner H ho hr)
    (hE'.isInner H' ho hr) ((hE.agree.symm.trans hag).trans hE'.agree) hheight hspecial hinj g
    (fun x hx => hgfix x fun ⟨y, hy, h⟩ => hx (h ▸ hcopy y (interior_subset hy))) hgimage τ hτ
    (carriesForwards_conjugated hE hE' hag ho hr hG hgcopy hgfix H.rim hfwd)
  refine ⟨_, (ht₁.trans hk).trans ht₂, fun x hx => ?_⟩
  obtain ⟨hkc, hkm⟩ := hk.continuousOn_mapsTo
  obtain ⟨h₂c, h₂m⟩ := ht₂.continuousOn_mapsTo
  have hGx : G x ∈ freeSupport D' := mem_freeSupport_of_matchesCrossings himage hσ hx
  -- where the point is in the first shrunk diagram
  have key : ∀ y, JoinedIn (freeSupport E) (t₁ x) y →
      JoinedIn (freeSupport D') (t₂ (g y)) (G x) →
      JoinedIn (freeSupport D') (t₂ (k (t₁ x))) (G x) := fun y hy hG' =>
    ((((hy.map_continuousOn hkc).mono hkm.image_subset).trans
      (hkg y hy.target_mem)).map_continuousOn h₂c |>.mono h₂m.image_subset).trans hG'
  by_cases hxU : x ∈ interior U
  · have hGU : G x ∈ interior U := by_contra fun hn => hn ((G.injective (hG _ hn)).symm ▸ hxU)
    refine key _ ((hj x hx).1 hxU).1 ?_
    rw [hgcopy]
    exact ((hj' _ hGx).1 hGU).2
  · refine key _ ((hj x hx).2 hxU).1 ?_
    rw [hG x hxU] at hGx ⊢
    rw [hgfix x ?_]
    · exact ((hj' _ hGx).2 hxU).2
    · rintro ⟨y, hy, rfl⟩
      exact hxU (H.homothety_mem_interior ho hr (interior_subset hy))

end FloerLinks.InnerMoves
