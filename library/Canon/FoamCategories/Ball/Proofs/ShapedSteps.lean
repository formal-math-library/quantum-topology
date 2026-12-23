/-
Flat events of small discs are shaped sequences over larger discs.
-/
import Canon.FoamCategories.Ball.Proofs.FlatDecomposition
import Canon.Lemmas.FloerLinks.FlatMap.Enlarge
import Canon.Lemmas.FloerLinks.FlatMap.Products
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent

/-!
# Shaped steps

A flat event over a small disc whose map is a level map is, over any larger disc outside which the
two diagrams agree, the map of a flat piece of the shape of its cobordism.  So a sequence with
that map is shaped over the larger disc.

## Main results

* `FloerLinks.EventValues.flatShadow_enlarge`: the shadow over the larger disc.
* `FloerLinks.EventValues.isShapedMovie_of_levelMap`: **the step is shaped**.
* `FloerLinks.EventValues.isShapedMovie_of_carried`: **a stretch along which the diagram is
  carried, fixed outside the disc, is shaped**.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {X Y : DrawnLink} {U₀ U : Set (ℝ × ℝ)} {n : ℕ} [NeZero n]
  {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {E : Knot.LinkCobordism X.link Y.link} {T : LocalTerm N} {d : ℤ}
  {F : GradedChainMap N X.diagram Y.diagram d} {z₀ : ℝ} {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {h : IsFlatStep X.diagram Y.diagram U₀ P C}

/-- A point of the diagram in the small disc is on its segments there. -/
theorem mem_discSupport_of_level (hlev : h.IsLevelMap T F)
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U₀ →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U₀, H t q = planeProj x ∧ (q, t) ∈ T.support))
    {q : ℝ × ℝ} (hq : q ∈ diagramSupport X.diagram) (hqU : q ∈ U₀) :
    q ∈ discSupport X.diagram U₀ := by
  obtain ⟨-, -, f, -, hr, -, hsupp⟩ := hlev
  obtain ⟨x, hx, hxp⟩ : X.chart q ∈ planeProj '' X.link.carrier :=
    Placement.image_support X.draws ▸ mem_image_of_mem _ hq
  obtain ⟨ε, hε, hb⟩ := E.bottom'
  obtain ⟨-, q', hq', hq'x, hmem⟩ :=
    (hin 0 ⟨le_rfl, zero_le_one⟩ x (hxp ▸ mem_image_of_mem _ hqU)).1 (((hb 0 hε).1 x).2 hx)
  obtain rfl : q' = q := (H 0).injective (hq'x.trans (hxp.trans (h0 hq).symm))
  rw [hsupp] at hmem
  rcases hmem with (⟨hm, -⟩ | ⟨hm, ht, -⟩) | ⟨hm, ht⟩ <;> simp only at *
  · exact hm
  · linarith [(hr (Or.inl (Or.inr hm))).1]
  · linarith [(hr (Or.inr hm)).1]

/-- **The shadow over the larger disc** is the moved piece with the walls beside it. -/
theorem flatShadow_enlarge (hlev : h.IsLevelMap T F) (hU : Convex ℝ U) (hsub : U₀ ⊆ U)
    (htouch : diagramSupport X.diagram ∩ U ⊆ discSupport X.diagram U)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U₀)ᶜ)
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U₀ →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U₀, H t q = planeProj x ∧ (q, t) ∈ T.support)) :
    flatShadow E (X.chart '' U) = movedPoint H ''
      (T.support ∪ (discSupport X.diagram U ∩ rimPoints X.diagram U₀) ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨-, hTsub⟩ := isCompact_support_of_isFlatMap hlev.isMap
  have small := flatShadow_eq_image (X := X) (Y := Y) hTsub hout hin
  obtain ⟨-, -, f, -, -, -, hsupp⟩ := id hlev
  have himg : ∀ {q : ℝ × ℝ}, q ∈ diagramSupport X.diagram → ∃ x ∈ X.link.carrier,
      planeProj x = X.chart q := fun hq =>
    (Placement.image_support X.draws ▸ mem_image_of_mem _ hq :)
  ext ⟨y, t⟩
  constructor
  · rintro ⟨ht, hy, p, hp, hE⟩
    simp only at ht hy hp hE
    by_cases hy₀ : y ∈ X.chart '' U₀
    · obtain ⟨x, hx, e⟩ := small ▸ (show ((y, t) : Trace.Space) ∈ flatShadow E (X.chart '' U₀)
        from ⟨ht, hy₀, p, hp, hE⟩)
      exact ⟨x, .inl hx, e⟩
    obtain ⟨q, hqU, rfl⟩ := hy
    have hq₀ : q ∉ U₀ := fun h' => hy₀ (mem_image_of_mem _ h')
    have hlink : p ∈ X.link.carrier := (hrest t ht p (hp ▸ hy₀)).1 hE
    have hdiag : q ∈ diagramSupport X.diagram :=
      mem_diagramSupport_of_mem (g := X.chart) (fun _ _ => rfl) hlink hp.symm
    refine ⟨(q, t), .inr ⟨⟨htouch ⟨hdiag, hqU⟩, subset_closure ⟨hdiag, hq₀⟩⟩, ht⟩, ?_⟩
    exact Prod.ext (hout t ht fun h' => hq₀ (interior_subset h')) rfl
  · rintro ⟨⟨q, s⟩, hx, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have inside : (q, s) ∈ T.support → (H s q, s) ∈ flatShadow E (X.chart '' U) := fun hT => by
      obtain ⟨ht, hV, hp⟩ := small ▸ mem_image_of_mem (movedPoint H) hT
      exact ⟨ht, image_mono hsub hV, hp⟩
    rcases hx with hx | ⟨⟨hqD, hqR⟩, hs⟩
    · exact inside hx
    simp only at hqD hqR hs
    have hdiag : q ∈ diagramSupport X.diagram := by
      obtain ⟨x, ⟨e, -, rfl⟩, hqx⟩ := mem_iUnion₂.1 hqD
      exact mem_iUnion.2 ⟨e, hqx⟩
    by_cases hq₀ : q ∈ U₀
    · -- a segment that reaches the rim is in both diagrams
      obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (mem_discSupport_of_level hlev h0 hin hdiag hq₀)
      have hout₀ : q ∉ interior U₀ := rimPoints_subset hqR
      have hend : x.1 ∉ interior U₀ ∨ x.2 ∉ interior U₀ := by
        obtain ⟨e, he, rfl⟩ := hx
        rw [← insert_endpoints_openSegment] at hqx
        rcases hqx with rfl | rfl | hqx
        exacts [.inl hout₀, .inr hout₀, absurd
          (h.agree.1.openSegment_subset he.1 he.2 (X.diagram.tail_ne_head e) hqx) hout₀]
      have hx' := (h.rim x (.inl hx) hend).2
      refine inside (hsupp ▸ ?_)
      rcases le_total s (f q) with hle | hle
      exacts [.inl (.inl ⟨mem_iUnion₂.2 ⟨x, hx, hqx⟩, hs.1, hle⟩),
        .inl (.inr ⟨mem_iUnion₂.2 ⟨x, hx', hqx⟩, hle, hs.2⟩)]
    obtain ⟨p, hp, hpq⟩ := himg hdiag
    have hHq : H s q = X.chart q := hout s hs fun h' => hq₀ (interior_subset h')
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 hqD
    obtain ⟨e, he, rfl⟩ := hx
    refine ⟨hs, ⟨q, ?_, hHq.symm⟩, p, hpq.trans hHq.symm, ?_⟩
    · exact hU.segment_subset he.1 he.2 hqx
    · exact (hrest s hs p fun h' => hq₀ (X.chart.injective.mem_set_image.1 (hpq ▸ h'))).2 hp

/-- **A level event over a small disc is a shaped step over a larger one.** -/
theorem isShapedMovie_of_levelMap (hlev : h.IsLevelMap T F)
    (hA : AgreeOutside X.diagram Y.diagram U X.diagram.numCrossings) (hsub : U₀ ⊆ U)
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow X.diagram (P (i - 1)) (P i))
      (edgeFlow X.diagram (P i) (P (i + 1))))
    (htouch : diagramSupport X.diagram ∩ U ⊆ discSupport X.diagram U)
    (heq : EqOn X.chart Y.chart (interior U₀)ᶜ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (interior U₀)ᶜ)
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (h1 : EqOn (H 1) Y.chart (diagramSupport Y.diagram))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U₀ →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ X.chart '' U₀ →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U₀, H t q = planeProj x ∧ (q, t) ∈ T.support))
    (hmov : IsMorseMovie N k X Y E (F.homologyMap k)) :
    IsShapedMovie N k U (X.chart '' U) X Y E := by
  have hrim : rimPoints X.diagram U ⊆ (interior U₀)ᶜ :=
    rimPoints_subset.trans (compl_subset_compl.2 (interior_mono hsub))
  obtain ⟨T', G, hG, hGF, φ, ψ, hφ⟩ := hlev.exists_enlarge h hA hsub hd
  obtain ⟨-, hTsub⟩ := isCompact_support_of_isFlatMap hlev.isMap
  refine ⟨heq.mono hrim, T', d, G, hG.isMap, ?_, ?_⟩
  · rw [flatShadow_enlarge hlev hA.1.convex hsub htouch hout h0 hrest hin]
    refine isShaped_moved hφ hH (fun t ht => (hout t ht).mono hrim)
      (fun x hx => hx.elim (fun hx => (hTsub hx).2) fun hx => hx.2) ?_ ?_
    · rintro ⟨q, t⟩ (hx | hx) (ht : t = 0)
      · exact h0 ((mem_ends_of_mem hTsub hout h0 h1 hin hx).1 ht)
      · exact hout 0 ⟨le_rfl, zero_le_one⟩ (rimPoints_subset hx.1.2)
    · rintro ⟨q, t⟩ (hx | hx) (ht : t = 1)
      · exact h1 ((mem_ends_of_mem hTsub hout h0 h1 hin hx).2 ht)
      · exact (hout 1 ⟨zero_le_one, le_rfl⟩ (rimPoints_subset hx.1.2)).trans
          (heq (rimPoints_subset hx.1.2))
  · rwa [homologyMap_eq_of_toFun_eq hGF]

/-- **A carried stretch is a shaped step**: over any `V` that the placement gives the points of
the diagram in `U`, the map of the constant isotopy is that of the product over the segments in
the disc, and the placements, which keep the picture off the interior, carry the product onto the
points of the cobordism over `V`. -/
theorem isShapedMovie_of_carried {X : DrawnLink} {n : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hd : Draws X.diagram K h₁}
    {E : Knot.LinkCobordism X.link K}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {V : Set (ℝ × ℝ)}
    (hA : AgreeOutside X.diagram X.diagram U X.diagram.numCrossings)
    (htouch : diagramSupport X.diagram ∩ U ⊆ discSupport X.diagram U)
    (hV : ∀ q ∈ diagramSupport X.diagram, (X.chart q ∈ V ↔ q ∈ U))
    (htr : IsTracedBy X ⟨X.diagram, X.uncoloured, X.apart, n, K, h₁, hd⟩ E Φ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) X.chart (diagramSupport X.diagram \ interior U))
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (h1 : EqOn (H 1) h₁ (diagramSupport X.diagram))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ V →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    IsShapedMovie N k U V X ⟨X.diagram, X.uncoloured, X.apart, n, K, h₁, hd⟩ E := by
  obtain ⟨hU, hUc, hint, hDu, -, hfit, -⟩ := id hA
  obtain ⟨T, hT, hsupp⟩ := exists_isFlatMap_product N hU hUc hint hDu hfit rfl
  obtain ⟨F₀, hF₀, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  have hdisc : discSupport X.diagram U ⊆ diagramSupport X.diagram ∩ U := fun q hq => by
    obtain ⟨x, ⟨e, he, rfl⟩, hqx⟩ := mem_iUnion₂.1 hq
    exact ⟨mem_iUnion.2 ⟨e, hqx⟩, hU.convex.segment_subset he.1 he.2 hqx⟩
  have hclosed : IsClosed (diagramSupport X.diagram) := isClosed_iUnion_of_finite fun e => by
    rw [← convexHull_pair]
    exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)
  have hrim : rimPoints X.diagram U ⊆ diagramSupport X.diagram \ interior U := fun q hq =>
    ⟨closure_minimal sdiff_subset hclosed hq, rimPoints_subset hq⟩
  -- over `V` are the carried points of the disc
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ diagramSupport X.diagram,
      (H t q ∈ V ↔ q ∈ U) := by
    intro t ht q hq
    refine ⟨fun hy => by_contra fun hn => hn ?_, fun hqU => by_contra fun hn => ?_⟩
    · rw [hout t ht ⟨hq, fun h' => hn (interior_subset h')⟩] at hy
      exact (hV q hq).1 hy
    · obtain ⟨p, hp, hpy⟩ : H t q ∈ planeProj '' (Φ t).carrier :=
        Placement.image_support (hdraw t ht) ▸ mem_image_of_mem _ hq
      have hlink := (hrest t ht p (hpy ▸ hn)).1 ((htr.2 t ht p).2 hp)
      obtain ⟨q', hq', e⟩ : planeProj p ∈ X.chart '' diagramSupport X.diagram :=
        Placement.image_support X.draws ▸ mem_image_of_mem _ hlink
      have hq'U : q' ∉ U := fun h' => hn (hpy ▸ e ▸ (hV q' hq').2 h')
      have := hout t ht ⟨hq', fun h' => hq'U (interior_subset h')⟩
      exact hq'U ((H t).injective (this.trans (e.trans hpy)) ▸ hqU)
  refine ⟨fun q hq => ?_, T, 0, FoamKom.identity N X.diagram, hT, ?_, ?_⟩
  · exact (hout 1 ⟨zero_le_one, le_rfl⟩ (hrim hq)).symm.trans (h1 (hrim hq).1)
  · have hshadow : flatShadow (X := X)
        (Y := ⟨X.diagram, X.uncoloured, X.apart, n, K, h₁, hd⟩) E V =
        movedPoint H '' T.support := by
      rw [hsupp]
      ext ⟨y, t⟩
      constructor
      · rintro ⟨ht, hy, p, hp, hE⟩
        simp only at ht hy hp hE
        obtain ⟨q, hq, rfl⟩ : y ∈ H t '' diagramSupport X.diagram :=
          hp ▸ Placement.image_support (hdraw t ht) ▸ mem_image_of_mem _ ((htr.2 t ht p).1 hE)
        exact ⟨(q, t), ⟨htouch ⟨hq, (hmem t ht q hq).1 hy⟩, ht⟩, rfl⟩
      · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp only at hq hs
        obtain ⟨p, hp, hpy⟩ : H s q ∈ planeProj '' (Φ s).carrier :=
          Placement.image_support (hdraw s hs) ▸ mem_image_of_mem _ (hdisc hq).1
        exact ⟨hs, (hmem s hs q (hdisc hq).1).2 (hdisc hq).2, p, hpy, (htr.2 s hs p).2 hp⟩
    rw [hshadow]
    refine isShaped_of_levels hH (fun t ht => (hout t ht).mono hrim) (fun x hx => ?_)
      (fun x hx _ => ?_) fun x hx _ => ?_ <;> rw [hsupp] at hx
    exacts [hx.2, h0 (hdisc hx.1).1, h1 (hdisc hx.1).1]
  · refine .planar ⟨PlaneIsotopy.refl, Equiv.refl _, F₀, Φ, H, hF₀.isIsotopyMap,
      homologyMap_eq_of_toFun_eq fun i => (hid i).symm, htr, hH, hdraw, h0, fun x hx => ?_⟩
      (Knot.LinkCobordism.SameFrames.refl E).isotopicB
    show H 1 x = h₁ x
    refine h1 ?_
    rcases hx with ⟨e, rfl⟩ | hx
    · exact mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩
    · obtain ⟨e, _, hxe⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨e, hxe⟩

end FloerLinks.EventValues

end
