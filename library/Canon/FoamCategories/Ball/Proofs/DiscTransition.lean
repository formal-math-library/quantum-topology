/-
The transition between two drawings of one slice that are adapted to a column.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.Lemmas.FloerLinks.Adapted.GluedChart
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Fitted
import Canon.Lemmas.FloerLinks.SameLink.Matching
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CutSupport

/-!
# Transitions inside a disc

Two drawings of one slice that are adapted to a column with the same marks differ by a
homeomorphism of the plane that fixes everything off the interior of the disc.  The passage from
the chart of the first to that of the second keeps the disc and fixes the points of the picture
over its rim and the crossings outside, so after a correction along the rim, away from the
picture, it may be continued by the identity.  Outside, a free point of the picture and the place
that the second chart gives it are on one free arc, as both charts have the same marks there.

## Main results

* `FloerLinks.LocalMaps.exists_discTransition`: the homeomorphism.
-/

noncomputable section

open Set Filter Topology GlFoam FoamCat Canon.LinkCobordism
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat (discFun mem_frontier_iff_discFun mem_interior_iff_discFun)
open FloerLinks.TraceMatching (freeSupport)
open FloerLinks.SameLink (point overParam underParam MatchesCrossings)
open scoped Manifold

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

section Pieces

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- The point at the two parameters of a crossing is its point. -/
theorem isCrossPoint_overParam (c : Fin D.numCrossings) :
    Placement.IsCrossPoint D c (point D (D.overEdge c) (overParam D c)) :=
  ⟨SameLink.mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (SameLink.overParam_mem c), rfl⟩, by
    rw [SameLink.point_overParam]
    exact SameLink.mem_segment_iff.2
      ⟨_, Ioo_subset_Icc_self (SameLink.underParam_mem c), rfl⟩⟩

/-- The crossings numbered from `m` on are those with their point in the interior of the disc. -/
theorem mem_interior_iff_of_isCrossPoint (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m)
    {c : Fin D.numCrossings} {p : ℝ × ℝ} (hp : Placement.IsCrossPoint D c p) :
    p ∈ interior U ↔ m ≤ (c : ℕ) := by
  refine ⟨fun hi => not_lt.1 fun hlt => eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c hlt) p
    ⟨segment_subset_convexHull (by simp [corners]) (by simp [corners]) hp.1, hi⟩, fun hm => ?_⟩
  obtain ⟨q, hq, h₀, h₁, -⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hp hq
  exact hU.openSegment_subset (hfit.2.2.2 c hm).1.1 (hfit.2.2.2 c hm).1.2 (D.tail_ne_head _)
    (mem_openSegment_of_ne_left_right (Ne.symm h₀) (Ne.symm h₁) hp.1)

/-- Segments with one tail are one segment. -/
theorem eq_of_tail_eq {e e' : Fin D.numEdges} (h : D.tail e = D.tail e') : e = e' := by
  obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
  exact (D.existsUnique_next q).unique hq.symm (h.symm.trans hq.symm)

/-- A free point outside of one of two diagrams that agree outside is free in the other. -/
theorem mem_freeSupport_of_agreeOutside (hag : AgreeOutside D D' U m) {x : ℝ × ℝ}
    (hx : x ∈ freeSupport D) (hxU : x ∉ U) : x ∈ freeSupport D' := by
  obtain ⟨hU, -, -, -, -, hfit, hfit', -, hcross⟩ := id hag
  obtain ⟨e, he⟩ := mem_iUnion.1 hx.1
  have hout : ¬InDisc D U e := fun hin => hxU (hU.convex.segment_subset hin.1 hin.2 he)
  obtain ⟨e', -, ht, hh⟩ := hag.exists_not_inDisc hout
  refine ⟨mem_iUnion.2 ⟨e', ht ▸ hh ▸ he⟩, fun c' hc' => ?_⟩
  have hlt : (c' : ℕ) < m := not_le.1 fun hle =>
    hxU (interior_subset ((mem_interior_iff_of_isCrossPoint hU hfit' hc').2 hle))
  obtain ⟨a, b, a', b'⟩ := hcross ⟨c', hlt.trans_le hfit.1⟩ c' rfl hlt
  refine hx.2 ⟨c', hlt.trans_le hfit.1⟩ ⟨?_, ?_⟩
  · rw [a, b]
    exact hc'.1
  · rw [a', b']
    exact hc'.2

/-- A map that respects crossings takes free points to free points. -/
theorem mem_freeSupport_of_matchesCrossings {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (himg : g '' diagramSupport D = diagramSupport D') (hσ : MatchesCrossings D D' g σ)
    {x : ℝ × ℝ} (hx : x ∈ freeSupport D) : g x ∈ freeSupport D' := by
  refine ⟨himg ▸ mem_image_of_mem g hx.1, fun c' hc' => ?_⟩
  obtain ⟨c, rfl⟩ := σ.surjective c'
  obtain ⟨hu, ho⟩ := hσ c _ _ (SameLink.point_overParam c)
  rw [g.injective (Placement.crossPoint_unique hc' ⟨ho.self_of_nhds, hu⟩)] at hx
  exact hx.2 c (isCrossPoint_overParam c)

/-- Over a point where both charts place a segment outside, the two drawings have one point of
the link on it. -/
theorem lift_eq {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    {comp' : Fin D'.numEdges → Fin n} {u' : Fin D'.numEdges → ℝ → ℝ}
    (H : DrawingCode.IsTracing D L k comp u) (H' : DrawingCode.IsTracing D' L k' comp' u')
    (hag : AgreeOutside D D' U m) {e : Fin D.numEdges} {e' : Fin D'.numEdges}
    (hout : ¬InDisc D U e) (ht : D.tail e = D'.tail e') (hh : D.head e = D'.head e') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hk : k (point D e s) = k' (point D e s)) :
    L (comp e) (u e s) = L (comp' e') (u' e' s) := by
  obtain ⟨-, -, -, -, -, hfit, hfit', -, hcross⟩ := id hag
  have hpt : point D' e' s = point D e s := by rw [point, point, ht, hh]
  have hmem : ∀ {i θ}, L i θ ∈ L.carrier := fun {i θ} => mem_iUnion.2 ⟨i, θ, rfl⟩
  have hy : planeProj (L (comp' e') (u' e' s)) = planeProj (L (comp e) (u e s)) := by
    rw [H'.proj e' s hs, H.proj e s hs]
    exact (congrArg k' hpt).trans hk.symm
  by_contra hne
  obtain ⟨c, hc, hs', hcp⟩ := H.exists_crossing_of_isDouble hs
    ⟨hmem, _, hmem, Ne.symm hne, hy⟩
  have hlt : (c : ℕ) < m := not_le.1 fun hle => by
    rcases hc with hc | hc
    exacts [hout (hc ▸ (hfit.2.2.2 c hle).1), hout (hc ▸ (hfit.2.2.2 c hle).2)]
  obtain ⟨a, b, a', b'⟩ := hcross c ⟨c, hlt.trans_le hfit'.1⟩ rfl hlt
  set c' : Fin D'.numCrossings := ⟨c, hlt.trans_le hfit'.1⟩
  change Placement.IsCrossPoint D c (point D e s) at hcp
  have hcp' : Placement.IsCrossPoint D' c' (point D e s) := by
    refine ⟨?_, ?_⟩
    · rw [← a, ← b]
      exact hcp.1
    · rw [← a', ← b']
      exact hcp.2
  -- the four points of the link
  have hso := Placement.crossPoint_unique hcp (isCrossPoint_overParam c)
  have hso' := Placement.crossPoint_unique hcp' (isCrossPoint_overParam c')
  have hoI := Ioo_subset_Icc_self (SameLink.overParam_mem c)
  have huI := Ioo_subset_Icc_self (SameLink.underParam_mem c)
  have hoI' := Ioo_subset_Icc_self (SameLink.overParam_mem c')
  have huI' := Ioo_subset_Icc_self (SameLink.underParam_mem c')
  set P := k (point D e s) with hP
  set xo := L (comp (D.overEdge c)) (u (D.overEdge c) (overParam D c))
  set xu := L (comp (D.underEdge c)) (u (D.underEdge c) (underParam D c))
  set xo' := L (comp' (D'.overEdge c')) (u' (D'.overEdge c') (overParam D' c'))
  set xu' := L (comp' (D'.underEdge c')) (u' (D'.underEdge c') (underParam D' c'))
  have h₁ : xu 2 < xo 2 := H.over c _ hoI _ huI (SameLink.point_overParam c)
  have h₂ : xu' 2 < xo' 2 := H'.over c' _ hoI' _ huI' (SameLink.point_overParam c')
  have e₁ : planeProj xo = P := (H.proj _ _ hoI).trans (congrArg k hso.symm)
  have e₂ : planeProj xu = P := (H.proj _ _ huI).trans
    (congrArg k ((SameLink.point_overParam c).symm.trans hso.symm))
  have e₃ : planeProj xo' = P := ((H'.proj _ _ hoI').trans (congrArg k' hso'.symm)).trans hk.symm
  have e₄ : planeProj xu' = P := ((H'.proj _ _ huI').trans
    (congrArg k' ((SameLink.point_overParam c').symm.trans hso'.symm))).trans hk.symm
  have hxy : xo ≠ xu := fun h => h₁.ne (by rw [h])
  have hd : ∀ z, z ∈ L.carrier → planeProj z = P → z = xo ∨ z = xu := fun z hz hzP =>
    DrawingCode.eq_or_eq_of_double H.draws.2.1 hmem hmem hz hxy (e₁.trans e₂.symm)
      (e₁.trans hzP.symm)
  have ho : xo' = xo := (hd xo' hmem e₃).resolve_right fun h => by
    rcases hd xu' hmem e₄ with h' | h' <;> rw [h, h'] at h₂
    exacts [lt_asymm h₁ h₂, lt_irrefl _ h₂]
  have hu : xu' = xu := (hd xu' hmem e₄).resolve_left fun h => by
    rw [h, ho] at h₂
    exact lt_irrefl _ h₂
  rcases hc with rfl | rfl
  · obtain rfl : D'.overEdge c' = e' := eq_of_tail_eq (a.symm.trans ht)
    obtain rfl := SameLink.point_injective _ hso
    exact hne (ho.symm.trans (by rw [SameLink.point_injective _ (hpt.trans hso')]))
  · obtain rfl : D'.underEdge c' = e' := eq_of_tail_eq (a'.symm.trans ht)
    obtain rfl := SameLink.point_injective _ (hso.trans (SameLink.point_overParam c))
    exact hne (hu.symm.trans (by
      rw [SameLink.point_injective _ ((hpt.trans hso').trans (SameLink.point_overParam c'))]))

/-- Points of a line that stays in a set are joined there. -/
theorem joinedIn_of_interval {F : Set (ℝ × ℝ)} {g : ℝ → ℝ × ℝ} (hg : Continuous g) {a b v : ℝ}
    (hF : ∀ w ∈ Icc a b, g w ∈ F) (hv : v ∈ Icc a b) : JoinedIn F (g a) (g v) :=
  (((convex_Icc a b).isPathConnected ⟨v, hv⟩).image hg |>.joinedIn _
    (mem_image_of_mem g (left_mem_Icc.2 (hv.1.trans hv.2))) _ (mem_image_of_mem g hv)).mono
      (image_subset_iff.2 hF)

end Pieces

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y W : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {t : ℝ}
  {A B : Drawn W.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}

/-- A point of the picture on the rim, or a double point off the disc, is the place of an end. -/
theorem exists_holeAt_eq (hS : K.Section t W) {i : Fin W.link.numComponents} {s : ℝ}
    (h : W.link.shadow i s ∈ frontier (Canon.roundDisc c r) ∨
      W.link.shadow i s ∉ Canon.roundDisc c r ∧
        ∃ j s', W.link.shadow i s = W.link.shadow j s' ∧ W.link.curve i s ≠ W.link.curve j s') :
    ∃ x : Σ i, Fin (K.numEnds i), planeProj (K.holeAt t x.1 x.2).1 = W.link.shadow i s := by
  have hp := hS.isPiece
  have hr := hp.proper.hole_radius_pos _ c r (K.regionAt_hole_disc t)
  rcases h with h | ⟨hout, j, s', hsh, hne⟩
  · have hlist := hp.isHoleList (Fin.castAdd K.numOutside 0)
    rw [K.regionAt_hole_disc] at hlist
    obtain ⟨j, hj⟩ := hlist.2.1 i s (sub_eq_zero.1 ((mem_frontier_iff_discFun hr.ne').1 h))
    exact ⟨⟨_, j⟩, congrArg planeProj hj⟩
  · have hbig := W.drawing.shadow_mem_of_cut hp hS.isFilling hS.cut hS.crossingPoint_cut
      hS.circleSet_cut i s
    obtain ⟨l, hl⟩ : ∃ l, W.link.shadow i s ∈ ((K.regionAt t).hole l).carrier := by
      by_contra hno
      exact hne (hp.simple i j s s' ⟨hbig, fun hu => hno (mem_iUnion.1 hu)⟩ hsh)
    induction l using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [K.regionAt_hole_disc] at hl
      exact absurd hl hout
    | right x =>
      have hlist := hp.isHoleList (Fin.natAdd 1 x)
      rw [K.regionAt_hole_outside] at hl hlist
      obtain ⟨h4, u, w, _, -, hw, -, -, -, -, he⟩ := hlist
      refine ⟨⟨Fin.natAdd 1 x, ⟨0, show 0 < K.numEnds (Fin.natAdd 1 x) by omega⟩⟩, ?_⟩
      rw [he]
      exact hw.trans (show W.link.shadow i s = _ from hl).symm

variable (h : SectionsAdapted K t t A B o ρ m)
include h

/-- Both charts put one point at the place of an end. -/
theorem symm_eq (x : Σ i, Fin (K.numEnds i)) :
    A.chart.symm (planeProj (K.holeAt t x.1 x.2).1) =
      B.chart.symm (planeProj (K.holeAt t x.1 x.2).1) :=
  (B.chart.symm_apply_eq.2 (h.end_eq x).symm).symm

/-- The passage between the charts keeps the disc. -/
theorem image_symm_trans :
    A.chart.trans B.chart.symm '' Canon.roundDisc o ρ = Canon.roundDisc o ρ := by
  show (B.chart.symm ∘ A.chart) '' _ = _
  rw [image_comp, h.chart_disc, ← h.chart_disc', ← image_comp, B.chart.symm_comp_self, image_id]

variable (hS : K.Section t W)
include hS

/-- The picture over the rim is in one place in both drawings. -/
theorem symm_trans_of_frontier {x : ℝ × ℝ} (hx : x ∈ diagramSupport A.diagram)
    (hx' : x ∈ frontier (Canon.roundDisc o ρ)) : B.chart.symm (A.chart x) = x := by
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing A.draws
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  obtain ⟨s, hs, rfl⟩ := SameLink.mem_segment_iff.1 he
  have hP := H.proj e s hs
  obtain ⟨y, hy⟩ := exists_holeAt_eq hS (i := comp e) (s := (2 * Real.pi)⁻¹ * u e s) (.inl (by
    show planeProj (Knot.Link.ofPeriodOne W.link (Equiv.refl _) (comp e) (u e s)) ∈ _
    rw [hP, ← h.chart_disc, ← A.chart.image_frontier]
    exact mem_image_of_mem _ hx'))
  have hy' : planeProj (K.holeAt t y.1 y.2).1 = A.chart (point A.diagram e s) := hy.trans hP
  rw [← hy', ← symm_eq h y, hy', A.chart.symm_apply_apply]

/-- **Outside the disc both charts put a free point on one free arc.** -/
theorem joinedIn_of_notMem {x : ℝ × ℝ} (hx : x ∈ freeSupport A.diagram)
    (hxU : x ∉ Canon.roundDisc o ρ) :
    JoinedIn (freeSupport B.diagram) x (B.chart.symm (A.chart x)) := by
  set L := Knot.Link.ofPeriodOne W.link (Equiv.refl _) with hL
  set U := Canon.roundDisc o ρ with hUdef
  set k := A.chart
  set k' := B.chart
  have hπ := Real.two_pi_pos
  have hag := h.agree
  obtain ⟨hU, hUc, -⟩ := id hag
  obtain ⟨-, himgτ, σ, hσ⟩ := SameLink.exists_matchesCrossings A.draws B.draws
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing A.draws
  obtain ⟨comp', u', H'⟩ := DrawingCode.exists_isTracing B.draws
  obtain ⟨e, he⟩ := mem_iUnion.1 hx.1
  obtain ⟨s, hs, rfl⟩ := SameLink.mem_segment_iff.1 he
  set i := comp e
  set θ₀ := u e s
  set g : ℝ → ℝ × ℝ := fun v => k.symm (planeProj (L i v)) with hgdef
  set f : ℝ → ℝ × ℝ := fun v => k'.symm (planeProj (L i v)) with hfdef
  have hproj : Continuous fun v => planeProj (L i v) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (L.contDiff i).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (L.contDiff i).continuous)
  have hgc : Continuous g := k.symm.continuous.comp hproj
  have hfc : Continuous f := k'.symm.continuous.comp hproj
  have hg₀ : g θ₀ = point A.diagram e s := by
    show k.symm _ = _
    rw [H.proj e s hs, Homeomorph.symm_apply_apply]
    rfl
  have hgf : ∀ v, f v = k.trans k'.symm (g v) := fun v => by simp [hgdef, hfdef]
  -- the stretch without crossings off the disc
  set C := range fun x => point A.diagram (A.diagram.overEdge x) (overParam A.diagram x)
  have hfree : ∀ v, g v ∉ C → g v ∈ freeSupport A.diagram := fun v hv => by
    refine ⟨?_, fun x hx' => hv ⟨x, Placement.crossPoint_unique (isCrossPoint_overParam x) hx'⟩⟩
    obtain ⟨e', s', hs', he'⟩ := H.cover i v
    refine mem_iUnion.2 ⟨e', SameLink.mem_segment_iff.2 ⟨s', hs', ?_⟩⟩
    show _ = k.symm _
    rw [he', H.proj e' s' hs', Homeomorph.symm_apply_apply]
    rfl
  have hline : ∀ {w}, θ₀ ≤ w → (∀ v ∈ Icc θ₀ w, g v ∉ U ∧ g v ∉ C) →
      JoinedIn (freeSupport B.diagram) (g θ₀) (g w) ∧
        JoinedIn (freeSupport B.diagram) (f θ₀) (f w) := fun {w} hle hw =>
    ⟨joinedIn_of_interval hgc
      (fun v hv => mem_freeSupport_of_agreeOutside hag (hfree v (hw v hv).2) (hw v hv).1)
      (right_mem_Icc.2 hle),
    joinedIn_of_interval hfc
      (fun v hv => by
        rw [hgf]
        exact mem_freeSupport_of_matchesCrossings himgτ hσ (hfree v (hw v hv).2))
      (right_mem_Icc.2 hle)⟩
  have hτ₀ : B.chart.symm (A.chart (point A.diagram e s)) = f θ₀ := by
    rw [hgf, hg₀]
    rfl
  rw [hτ₀, ← hg₀]
  set Z := Icc θ₀ (θ₀ + 2 * Real.pi) ∩ {v | g v ∈ U ∪ C}
  have hZc : IsClosed Z := isClosed_Icc.inter
    ((hUc.isClosed.union (finite_range _).isClosed).preimage hgc)
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · -- a circle outside
    have hno : ∀ v ∈ Icc θ₀ (θ₀ + 2 * Real.pi), g v ∉ U ∧ g v ∉ C := fun v hv =>
      not_or.1 fun hv' => eq_empty_iff_forall_notMem.1 hZ v ⟨hv, hv'⟩
    have hper : Function.Periodic g (2 * Real.pi) := fun v => by
      simp only [hgdef, L.periodic i v]
    have hall : ∀ v, g v ∉ U ∧ g v ∉ C := fun v => by
      obtain ⟨w, hw, e'⟩ := hper.exists_mem_Ico hπ v θ₀
      rw [e']
      exact hno w (Ico_subset_Icc_self hw)
    have hp := hS.isPiece
    have hv : ∀ q, planeProj (L i (2 * Real.pi * q)) = W.link.shadow i q := fun q => by
      rw [hL, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hπ.ne']
      rfl
    have hint : ∀ q, W.link.shadow i q ∈ (K.regionAt t).interior := fun q => by
      refine ⟨W.drawing.shadow_mem_of_cut hp hS.isFilling hS.cut hS.crossingPoint_cut
        hS.circleSet_cut i q, fun hu => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hu
      induction l using Fin.addCases with
      | left z =>
        obtain rfl := Subsingleton.elim z 0
        rw [K.regionAt_hole_disc] at hl
        refine (hall (2 * Real.pi * q)).1 (k.injective.mem_set_image.1 ?_)
        rw [h.chart_disc, k.apply_symm_apply, hv]
        exact hl
      | right x =>
        have hlist := hp.isHoleList (Fin.natAdd 1 x)
        rw [K.regionAt_hole_outside] at hl hlist
        obtain ⟨-, p, w, _, hu', hw', hlt, -⟩ := hlist
        have hmem : ∀ j s', W.link.curve j s' ∈ L.carrier := fun j s' =>
          mem_iUnion.2 ⟨j, 2 * Real.pi * s', by
            rw [hL, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hπ.ne']
            rfl⟩
        obtain ⟨x', hx'⟩ := Placement.exists_crossPoint_of_double A.draws (hmem p.1 p.2)
          (hmem w.1 w.2) (fun e' => hlt.ne (by rw [e'])) (hu'.trans hw'.symm)
        refine (hall (2 * Real.pi * q)).2 ⟨x', ?_⟩
        refine Placement.crossPoint_unique (isCrossPoint_overParam x') ?_
        show Placement.IsCrossPoint A.diagram x' (k.symm _)
        rwa [hv, show W.link.shadow i q = _ from hl, ← hu']
    obtain ⟨q, hq⟩ : range (W.link.curve i) ∈ range (K.circleAt t) := by
      rw [hp.range_circle]
      exact ⟨i, rfl, hint⟩
    have hmem : k' (g θ₀) ∈ planeProj '' K.circleAt t q := by
      rw [← h.circle_eq q]
      refine mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ?_))
      rw [hq]
      exact ⟨_, rfl⟩
    rw [hq] at hmem
    obtain ⟨_, ⟨v, rfl⟩, hv'⟩ := hmem
    have hfper : Function.Periodic f (2 * Real.pi) := fun v => by
      simp only [hfdef, L.periodic i v]
    obtain ⟨v₁, hv₁, e₁⟩ := hfper.exists_mem_Ico hπ (2 * Real.pi * v) θ₀
    have hge : g θ₀ = f v₁ := by
      rw [← e₁]
      show g θ₀ = k'.symm _
      rw [hv, show W.link.shadow i v = planeProj (W.link.curve i v) from rfl, hv',
        k'.symm_apply_apply]
    rw [hge]
    exact (hline hv₁.1 fun v hv => hno v ⟨hv.1, hv.2.trans hv₁.2.le⟩).2.symm
  -- the first crossing or point on the rim
  set θ₁ := sInf Z
  obtain ⟨⟨hθ₀, hθ₂⟩, hθ₁⟩ : θ₁ ∈ Z := hZc.csInf_mem hZ ⟨θ₀, fun v hv => hv.1.1⟩
  have hlt : θ₀ < θ₁ := hθ₀.lt_of_ne fun h' => by
    rw [← h'] at hθ₁
    rcases hθ₁ with h'' | ⟨x, hx'⟩
    · exact hxU (hg₀ ▸ h'')
    · exact hx.2 x (hg₀ ▸ hx' ▸ isCrossPoint_overParam x)
  have hbefore : ∀ v ∈ Ico θ₀ θ₁, g v ∉ U ∧ g v ∉ C := fun v hv => not_or.1 fun hv' =>
    hv.2.not_ge (csInf_le ⟨θ₀, fun w hw => hw.1.1⟩ ⟨⟨hv.1, hv.2.le.trans hθ₂⟩, hv'⟩)
  have hfix : k.symm (planeProj (L i θ₁)) = k'.symm (planeProj (L i θ₁)) := by
    have hsh : planeProj (L i θ₁) = W.link.shadow i ((2 * Real.pi)⁻¹ * θ₁) := rfl
    obtain ⟨y, hy⟩ := exists_holeAt_eq hS (i := i) (s := (2 * Real.pi)⁻¹ * θ₁) (by
      rw [← hsh, ← k.apply_symm_apply (planeProj (L i θ₁)), ← h.chart_disc]
      by_cases hθU : g θ₁ ∈ U
      · refine .inl ?_
        rw [← k.image_frontier]
        refine mem_image_of_mem _ ⟨subset_closure hθU, fun hi => ?_⟩
        obtain ⟨v, hv₁, hv₂⟩ := Filter.nonempty_of_mem (inter_mem
          (nhdsWithin_le_nhds (s := Iio θ₁)
            (hgc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)))
          (Ico_mem_nhdsLT hlt))
        exact (hbefore v hv₂).1 (interior_subset hv₁)
      refine .inr ⟨fun hm => hθU ((k.injective.mem_set_image).1 hm), ?_⟩
      obtain ⟨x, hx'⟩ := hθ₁.resolve_left hθU
      obtain ⟨p, hp, q, hq, hne, ep, eq⟩ := Placement.isDouble_crossPoint A.draws
        (isCrossPoint_overParam x)
      rw [show point A.diagram (A.diagram.overEdge x) (overParam A.diagram x) = g θ₁ from hx',
        k.apply_symm_apply] at ep eq
      obtain ⟨y, hy, hyne, ey⟩ : ∃ y ∈ L.carrier, y ≠ L i θ₁ ∧
          planeProj y = planeProj (L i θ₁) := by
        by_cases hpi : p = L i θ₁
        exacts [⟨q, hq, fun e' => hne (hpi.trans e'.symm), eq⟩, ⟨p, hp, hpi, ep⟩]
      obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hy
      refine ⟨j, (2 * Real.pi)⁻¹ * v, ?_, hyne.symm⟩
      rw [k.apply_symm_apply]
      exact ey.symm)
    rw [hsh, ← hy]
    exact symm_eq h y
  -- the segment that comes to it
  obtain ⟨e₁, s₁, hs₁, he₁⟩ : ∃ e₁, ∃ s₁ ∈ Ioc (0 : ℝ) 1, L i θ₁ = L (comp e₁) (u e₁ s₁) := by
    obtain ⟨e₁, s₁, hs₁, he₁⟩ := H.cover i θ₁
    rcases hs₁.1.eq_or_lt with rfl | hpos
    · obtain ⟨p, hp, -⟩ := A.diagram.existsUnique_prev e₁
      exact ⟨p, 1, right_mem_Ioc.2 one_pos, he₁.trans (H.next p e₁ hp.symm)⟩
    · exact ⟨e₁, s₁, ⟨hpos, hs₁.2⟩, he₁⟩
  obtain ⟨hi, n₁, hn₁⟩ := L.injective he₁
  set z := n₁ * (2 * Real.pi) with hz
  -- a point before it on that segment
  have hsI := Ioc_subset_Icc_self hs₁
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hrA : max (u e₁ 0) (θ₀ - z) ∈ Icc (u e₁ 0) (u e₁ s₁) :=
    ⟨le_max_left _ _, max_le ((H.strictMonoOn e₁).monotoneOn h0I hsI hsI.1) (by linarith)⟩
  obtain ⟨sA, hsA, hsA'⟩ := H.exists_param e₁ h0I hsI hsI.1 hrA
  have hsA₁ : sA < s₁ := hsA.2.lt_of_ne fun e' => by
    rw [e'] at hsA'
    rcases max_choice (u e₁ 0) (θ₀ - z) with hm | hm <;> rw [hm] at hsA'
    · exact ((H.strictMonoOn e₁) h0I hsI hs₁.1).ne hsA'.symm
    · linarith
  have hgA : ∀ v ∈ Icc (0 : ℝ) 1, g (u e₁ v + z) = point A.diagram e₁ v := fun v hv => by
    show k.symm _ = _
    rw [hi, hz, (L.periodic (comp e₁)).int_mul n₁ (u e₁ v), H.proj e₁ v hv,
      Homeomorph.symm_apply_apply]
    rfl
  have hA₀ : θ₀ ≤ u e₁ sA + z ∧ u e₁ sA + z < θ₁ := by
    have := le_max_right (u e₁ 0) (θ₀ - z)
    have := (H.strictMonoOn e₁) ⟨hsA.1, hsA.2.trans hsI.2⟩ hsI hsA₁
    constructor <;> linarith
  have hout : ¬InDisc A.diagram U e₁ := fun hin => (hbefore _ hA₀).1
    (hgA sA ⟨hsA.1, hsA.2.trans hsI.2⟩ ▸ hU.convex.segment_subset hin.1 hin.2
      (SameLink.mem_segment_iff.2 ⟨sA, ⟨hsA.1, hsA.2.trans hsI.2⟩, rfl⟩))
  -- the same segment in the second drawing
  obtain ⟨e₂, -, ht, hh⟩ := hag.exists_not_inDisc hout
  have hzk : k (point A.diagram e₁ s₁) = k' (point A.diagram e₁ s₁) := by
    rw [← hgA s₁ hsI, show u e₁ s₁ + z = θ₁ by linarith]
    show k (k.symm _) = k' (k.symm _)
    rw [k.apply_symm_apply, hfix, k'.apply_symm_apply]
  obtain ⟨hi', n₂, hn₂⟩ := L.injective (he₁.trans (lift_eq H H' hag hout ht hh hsI hzk))
  set z' := n₂ * (2 * Real.pi) with hz'
  have hrB : max (u' e₂ 0) (θ₀ - z') ∈ Icc (u' e₂ 0) (u' e₂ s₁) :=
    ⟨le_max_left _ _, max_le ((H'.strictMonoOn e₂).monotoneOn h0I hsI hsI.1) (by linarith)⟩
  obtain ⟨sB, hsB, hsB'⟩ := H'.exists_param e₂ h0I hsI hsI.1 hrB
  have hsB₁ : sB < s₁ := hsB.2.lt_of_ne fun e' => by
    rw [e'] at hsB'
    rcases max_choice (u' e₂ 0) (θ₀ - z') with hm | hm <;> rw [hm] at hsB'
    · exact ((H'.strictMonoOn e₂) h0I hsI hs₁.1).ne hsB'.symm
    · linarith
  -- both sides meet there
  set v := max sA sB
  have hv₁ : v < s₁ := max_lt hsA₁ hsB₁
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hsA.1.trans (le_max_left _ _), hv₁.le.trans hsI.2⟩
  have hfB : f (u' e₂ v + z') = point A.diagram e₁ v := by
    show k'.symm _ = _
    rw [hi', hz', (L.periodic (comp' e₂)).int_mul n₂ (u' e₂ v), H'.proj e₂ v hvI,
      Homeomorph.symm_apply_apply, point, ht, hh]
  have hA₁ : θ₀ ≤ u e₁ v + z ∧ u e₁ v + z < θ₁ := by
    have := (H.strictMonoOn e₁).monotoneOn ⟨hsA.1, hsA.2.trans hsI.2⟩ hvI (le_max_left sA sB)
    have := (H.strictMonoOn e₁) hvI hsI hv₁
    constructor <;> linarith [hA₀.1]
  have hB₁ : θ₀ ≤ u' e₂ v + z' ∧ u' e₂ v + z' < θ₁ := by
    have := (H'.strictMonoOn e₂).monotoneOn ⟨hsB.1, hsB.2.trans hsI.2⟩ hvI (le_max_right sA sB)
    have := (H'.strictMonoOn e₂) hvI hsI hv₁
    have := le_max_right (u' e₂ 0) (θ₀ - z')
    constructor <;> linarith
  have h₁ := (hline hA₁.1 fun w hw => hbefore w ⟨hw.1, hw.2.trans_lt hA₁.2⟩).1
  have h₂ := (hline hB₁.1 fun w hw => hbefore w ⟨hw.1, hw.2.trans_lt hB₁.2⟩).2
  rw [hgA v hvI] at h₁
  rw [hfB] at h₂
  exact h₁.trans h₂.symm

omit h hS in
/-- An angle on the rim that sends some marks to themselves may be chosen to fix them. -/
theorem exists_fixingAngle (hρ : ρ ≠ 0) {ι : Type} (θ : ι → ℝ) {φ : ℝ → ℝ} (hc : Continuous φ)
    (hm : StrictMono φ) (ht : ∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi)
    (hθ : ∀ l, circlePlanePoint o ρ (φ (θ l)) = circlePlanePoint o ρ (θ l)) :
    ∃ φ' : ℝ → ℝ, Continuous φ' ∧ StrictMono φ' ∧
      (∀ x, φ' (x + 2 * Real.pi) = φ' x + 2 * Real.pi) ∧
      (∀ x, circlePlanePoint o ρ (φ' x) = circlePlanePoint o ρ (φ x)) ∧
      ∀ l, φ' (θ l) = θ l := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨l₀⟩⟩
  · exact ⟨φ, hc, hm, ht, fun _ => rfl, isEmptyElim⟩
  obtain ⟨n₀, hn₀⟩ := Adapted.exists_turns hρ (hθ l₀)
  have hper : Function.Periodic (fun x => φ x - x) (2 * Real.pi) := fun x => by
    simp only [ht]
    ring
  refine ⟨fun x => φ x - n₀ * (2 * Real.pi), hc.sub continuous_const,
    fun x y hxy => sub_lt_sub_right (hm hxy) _, fun x => by simp only [ht]; ring,
    fun x => ?_, fun l => ?_⟩
  · rw [circlePlanePoint, circlePlanePoint, Real.cos_sub_int_mul_two_pi,
      Real.sin_sub_int_mul_two_pi]
  obtain ⟨n₁, hn₁⟩ := Adapted.exists_turns hρ (hθ l)
  -- the displacement varies by less than a turn
  obtain ⟨y, ⟨hy, hy'⟩, e⟩ := hper.exists_mem_Ico Real.two_pi_pos (θ l) (θ l₀)
  have h₁ := hm.monotone hy
  have h₂ := hm hy'
  rw [ht] at h₂
  have hlo : ((n₁ - n₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) < 0 := by
    push_cast
    linarith
  have hhi : 0 < ((n₁ - n₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  have hπ := Real.two_pi_pos
  have a₁ : ((n₁ - n₀ - 1 : ℤ) : ℝ) < 0 := by nlinarith
  have a₂ : (0 : ℝ) < ((n₁ - n₀ + 1 : ℤ) : ℝ) := by nlinarith
  obtain rfl : n₁ = n₀ := by
    have b₁ : n₁ - n₀ - 1 < 0 := by exact_mod_cast a₁
    have b₂ : 0 < n₁ - n₀ + 1 := by exact_mod_cast a₂
    omega
  linarith

/-- The passage between the charts, corrected along the rim and continued by the identity. -/
theorem exists_corrected : ∃ G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
    (∀ x ∉ interior (Canon.roundDisc o ρ), G x = x) ∧
      ∀ x ∈ diagramSupport A.diagram, x ∈ Canon.roundDisc o ρ →
        G x = B.chart.symm (A.chart x) := by
  set U := Canon.roundDisc o ρ
  set D := A.diagram
  have hρ := h.radius_pos
  have hag := h.agree
  obtain ⟨hU, hUc, hUne, -, -, hfit, -⟩ := id hag
  obtain ⟨hiso, -⟩ := SameLink.exists_matchesCrossings A.draws B.draws
  set τ := A.chart.trans B.chart.symm
  have hτU : τ '' U = U := image_symm_trans h
  have hrim : ∀ z ∈ diagramSupport D, z ∈ frontier U → τ z = z := fun z hz hz' =>
    symm_trans_of_frontier h hS hz hz'
  -- the correction along the rim
  obtain ⟨φ₀, hφ₀c, hφ₀m, hφ₀t, hφ₀⟩ := Adapted.exists_rimLift hiso hρ hρ hτU
  let M := {z : ℝ × ℝ | z ∈ frontier U ∧
    ∃ e, InDisc D U e ∧ z ∈ ({D.tail e, D.head e} : Set (ℝ × ℝ))}
  have hM : M.Finite :=
    (finite_iUnion fun e => ({D.tail e, D.head e} : Set (ℝ × ℝ)).toFinite).subset fun z hz => by
      obtain ⟨-, e, -, he⟩ := hz
      exact mem_iUnion.2 ⟨e, he⟩
  have : Finite M := hM.to_subtype
  choose θ hθ using fun x : M =>
    Adapted.exists_angle hρ ((mem_frontier_iff_discFun hρ.ne').1 x.2.1)
  obtain ⟨φ, hφc, hφm, hφt, hφe, hφθ⟩ := exists_fixingAngle (o := o) hρ.ne' θ hφ₀c hφ₀m hφ₀t
    fun l => by
      obtain ⟨hl, e, -, he⟩ := l.2
      rw [← hφ₀, hθ]
      exact hrim _ (mem_iUnion.2 ⟨e, segment_pair_subset he⟩) hl
  obtain ⟨ψ, hψm, hψt, hφψ⟩ := Adapted.exists_angleInverse hφc hφm hφt
  have hψc : Continuous ψ := hψm.monotone.continuous_of_surjective fun x =>
    ⟨φ x, hφm.injective (hφψ _)⟩
  obtain ⟨ε, hε, hbound⟩ := Adapted.exists_rimBound (κ := {f // InDisc D U f}) hρ
    (fun f => D.tail f.1) (fun f => D.head f.1) (fun f => D.tail_ne_head f.1) fun f v hv h0 =>
      ((mem_interior_iff_discFun hρ.ne').1 (hU.openSegment_subset f.2.1 f.2.2
        (D.tail_ne_head f.1) (lineMap_mem_openSegment ℝ _ _ hv))).ne h0
  obtain ⟨K', hKrim, hKS, -, hKU⟩ := Adapted.exists_rimCorrection hρ θ (η := ψ) hψc hψm hψt
    (fun l => hφm.injective ((hφψ _).trans (hφθ l).symm))
    (S := ⋃ f : {f // InDisc D U f}, segment ℝ (D.tail f.1) (D.head f.1)) (κ := 0)
    (pow_pos hρ 2) hε fun z hz => by
      obtain ⟨f, hf⟩ := mem_iUnion.1 hz
      rcases hbound f z hf with h' | ⟨w, hw, h0, h'⟩
      · exact .inl h'
      · refine .inr ⟨⟨w, (mem_frontier_iff_discFun hρ.ne').2 h0, f.1, f.2, hw⟩, ?_⟩
        rwa [hθ]
  obtain ⟨G, -, hGU, hGout, -⟩ := Adapted.exists_gluedChart hUc hU.convex hUne
    (H := Homeomorph.refl _) (g := K'.trans τ) ⟨PlaneIsotopy.refl, fun _ => rfl⟩
    (fun z hz => by
      obtain ⟨x, rfl⟩ := Adapted.exists_angle hρ ((mem_frontier_iff_discFun hρ.ne').1 hz)
      show τ (K' _) = _
      rw [hKrim, hφ₀, ← hφe, hφψ]
      rfl)
    (by
      show (τ ∘ K') '' U = id '' U
      rw [image_comp, image_id, show K' '' U = U from hKU, hτU])
  have hout : ∀ z ∉ interior U, G z = z := fun z hz => hGout hz
  refine ⟨G, hout, fun z hz hzU => ?_⟩
  by_cases hzi : z ∈ interior U
  · obtain ⟨e, he⟩ := mem_iUnion.1 hz
    have heD : InDisc D U e := by_contra fun hn =>
      notMem_interior_of_not_inDisc hfit hn he hzi
    rw [hGU hzU]
    exact congrArg τ (hKS z (mem_iUnion.2 ⟨⟨e, heD⟩, he⟩))
  · rw [hout z hzi]
    exact (hrim z hz ⟨subset_closure hzU, hzi⟩).symm

/-- **The second diagram is drawn under the first chart** moved back by such a homeomorphism. -/
theorem draws_symm_trans {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hout : ∀ x ∉ interior (Canon.roundDisc o ρ), G x = x)
    (hin : ∀ x ∈ diagramSupport A.diagram, x ∈ Canon.roundDisc o ρ →
      G x = B.chart.symm (A.chart x)) :
    Draws B.diagram (Knot.Link.ofPeriodOne W.link (Equiv.refl _)) (G.symm.trans A.chart) := by
  set U := Canon.roundDisc o ρ with hUdef
  set D := A.diagram
  set D' := B.diagram
  have hag := h.agree
  obtain ⟨hU, hUc, hUne, -, -, hfit, hfit', -, hcross⟩ := id hag
  obtain ⟨-, himgτ, -⟩ := SameLink.exists_matchesCrossings A.draws B.draws
  set τ := A.chart.trans B.chart.symm
  have hτU : τ '' U = U := image_symm_trans h
  have hGsymm : ∀ z ∉ interior U, G.symm z = z := fun z hz =>
    G.symm_apply_eq.2 (hout z hz).symm
  have hGi : ∃ ψ : PlaneIsotopy, ∀ z, ψ.toFun 1 z = G.symm z := by
    obtain ⟨F, hF, hFU, hFout, -⟩ := Adapted.exists_gluedChart hUc hU.convex hUne
      (H := Homeomorph.refl _) (g := G.symm) ⟨PlaneIsotopy.refl, fun _ => rfl⟩
      (fun z hz => hGsymm z hz.2) (by
        show G.symm '' U = id '' U
        rw [image_id, G.image_symm]
        exact Set.ext fun z => ⟨fun hz => by_contra fun hn =>
            hn (hout z (fun hi => hn (interior_subset hi)) ▸ (hz : G z ∈ U)),
          fun hz => by_contra fun hn => hn (show G z ∈ U from
            (G.injective (hout (G z) fun hi =>
              hn (show G z ∈ U from interior_subset hi))).symm ▸ hz)⟩)
    obtain ⟨ψ', hψ'⟩ := hF
    refine ⟨ψ', fun z => (hψ' z).trans ?_⟩
    by_cases hz : z ∈ U
    · exact hFU hz
    · have hzi : z ∉ interior U := fun hi => hz (interior_subset hi)
      exact (hFout hzi).trans (hGsymm z hzi).symm
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing A.draws
  obtain ⟨comp', u', H'⟩ := DrawingCode.exists_isTracing B.draws
  set L := Knot.Link.ofPeriodOne W.link (Equiv.refl _)
  have hex : ∀ f : Fin D'.numEdges, ¬InDisc D' U f →
      ∃ e, ¬InDisc D U e ∧ D.tail e = D'.tail f ∧ D.head e = D'.head f := fun f hf => by
    obtain ⟨e, he, ht, hh⟩ := hag.symm.exists_not_inDisc hf
    exact ⟨e, he, ht.symm, hh.symm⟩
  choose E hE hEt hEh using hex
  classical
  let compG : Fin D'.numEdges → Fin W.link.numComponents := fun f =>
    if hf : InDisc D' U f then comp' f else comp (E f hf)
  let uG : Fin D'.numEdges → ℝ → ℝ := fun f =>
    if hf : InDisc D' U f then u' f else u (E f hf)
  have hpt : ∀ f (hf : ¬InDisc D' U f) v, point D (E f hf) v = point D' f v := fun f hf v => by
    rw [point, point, hEt f hf, hEh f hf]
  have hgo : ∀ f, ¬InDisc D' U f → ∀ v ∈ Icc (0 : ℝ) 1,
      G.symm (point D' f v) = point D' f v := fun f hf v hv =>
    hGsymm _ (notMem_interior_of_not_inDisc hfit' hf (SameLink.mem_segment_iff.2 ⟨v, hv, rfl⟩))
  -- at the rim the two readings agree
  have hagree : ∀ f, ¬InDisc D' U f → ∀ v ∈ Icc (0 : ℝ) 1, point D' f v ∈ U →
      L (compG f) (uG f v) = L (comp' f) (u' f v) := fun f hf v hv hvU => by
    simp only [compG, uG, dif_neg hf]
    refine lift_eq H H' hag (hE f hf) (hEt f hf) (hEh f hf) hv ?_
    have hfix := symm_trans_of_frontier h hS (x := point D (E f hf) v)
      (mem_iUnion.2 ⟨_, SameLink.mem_segment_iff.2 ⟨v, hv, rfl⟩⟩)
      ⟨subset_closure (by rwa [hpt]), notMem_interior_of_not_inDisc hfit (hE f hf)
        (SameLink.mem_segment_iff.2 ⟨v, hv, rfl⟩)⟩
    exact B.chart.symm_apply_eq.1 hfix
  have hsegU : ∀ f, InDisc D' U f → ∀ v ∈ Icc (0 : ℝ) 1, point D' f v ∈ U := fun f hf v hv =>
    hU.convex.segment_subset hf.1 hf.2 (SameLink.mem_segment_iff.2 ⟨v, hv, rfl⟩)
  have hin' : ∀ f, InDisc D' U f → L (compG f) = L (comp' f) ∧ uG f = u' f := fun f hf => by
    simp [compG, uG, hf]
  refine ⟨Adapted.exists_planeIsotopy_trans hGi A.draws.1, B.draws.2.1, compG, uG,
    fun f => ?_, fun f f' hff' => ?_, fun i v => ?_, fun x v hv v' hv' heq => ?_⟩
  · by_cases hf : InDisc D' U f
    · simp only [compG, uG, dif_pos hf]
      refine ⟨H'.continuousOn f, H'.strictMonoOn f, fun v hv => ?_⟩
      rw [H'.proj f v hv]
      show B.chart (point D' f v) = A.chart (G.symm (point D' f v))
      obtain ⟨z, hz, hzy⟩ := himgτ.symm.subset
        (mem_iUnion.2 ⟨f, SameLink.mem_segment_iff.2 ⟨v, hv, rfl⟩⟩ :
          point D' f v ∈ diagramSupport D')
      have hzU : z ∈ U := τ.injective.mem_set_image.1 (hτU.symm ▸ hzy.symm ▸ hsegU f hf v hv)
      rw [← hzy, show τ z = G z from (hin z hz hzU).symm, G.symm_apply_apply, hin z hz hzU,
        B.chart.apply_symm_apply]
    · simp only [compG, uG, dif_neg hf]
      refine ⟨H.continuousOn _, H.strictMonoOn _, fun v hv => ?_⟩
      rw [H.proj _ v hv]
      show A.chart (point D _ v) = A.chart (G.symm (point D' f v))
      rw [hpt, hgo f hf v hv]
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    by_cases hf : InDisc D' U f <;> by_cases hf' : InDisc D' U f'
    · rw [(hin' f hf).1, (hin' f hf).2, (hin' f' hf').1, (hin' f' hf').2]
      exact H'.next f f' hff'
    · rw [(hin' f hf).1, (hin' f hf).2, hagree f' hf' 0 h0 (by
        rw [SameLink.point_zero, hff']
        exact hf.2)]
      exact H'.next f f' hff'
    · rw [(hin' f' hf').1, (hin' f' hf').2, hagree f hf 1 h1 (by
        rw [SameLink.point_one, ← hff']
        exact hf'.1)]
      exact H'.next f f' hff'
    · simp only [compG, uG, dif_neg hf, dif_neg hf']
      exact H.next _ _ (by rw [hEt, hEh, hff'])
  · obtain ⟨e, s, hs, he⟩ := H.cover i v
    by_cases hn : InDisc D U e
    · obtain ⟨f, s', hs', he'⟩ := H'.cover i v
      refine ⟨f, s', hs', he'.trans ?_⟩
      by_cases hf : InDisc D' U f
      · rw [(hin' f hf).1, (hin' f hf).2]
      refine (hagree f hf s' hs' (B.chart.injective.mem_set_image.1 ?_)).symm
      rw [show B.chart (point D' f s') = _ from (H'.proj f s' hs').symm, ← he', he, H.proj e s hs,
        hUdef, h.chart_disc', ← h.chart_disc]
      exact mem_image_of_mem _
        (hU.convex.segment_subset hn.1 hn.2 (SameLink.mem_segment_iff.2 ⟨s, hs, rfl⟩))
    · obtain ⟨f, hf, ht, -⟩ := hag.exists_not_inDisc hn
      replace hf : ¬InDisc D' U f := hf
      refine ⟨f, s, hs, ?_⟩
      simp only [compG, uG, dif_neg hf]
      rwa [eq_of_tail_eq ((hEt f hf).trans ht.symm)]
  · rcases lt_or_ge (x : ℕ) m with hlt | hge
    · have hlt' := hlt.trans_le hfit.1
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hcross ⟨x, hlt'⟩ x rfl hlt
      have hno : ∀ f, (f = D'.overEdge x ∨ f = D'.underEdge x) → ¬InDisc D' U f := by
        intro f hf hn
        obtain ⟨y, hy, h₀, h₁, h₂, h₃⟩ := Placement.exists_crossPoint x
        refine absurd ((mem_interior_iff_of_isCrossPoint hU hfit' hy).1
          (hU.openSegment_subset hn.1 hn.2 (D'.tail_ne_head f) ?_)) hlt.not_ge
        rcases hf with rfl | rfl
        exacts [mem_openSegment_of_ne_left_right h₀.symm h₁.symm hy.1,
          mem_openSegment_of_ne_left_right h₂.symm h₃.symm hy.2]
      have ho := hno _ (.inl rfl)
      have hu := hno _ (.inr rfl)
      have eo : E _ ho = D.overEdge ⟨x, hlt'⟩ := eq_of_tail_eq ((hEt _ ho).trans e₁.symm)
      have eu : E _ hu = D.underEdge ⟨x, hlt'⟩ := eq_of_tail_eq ((hEt _ hu).trans e₃.symm)
      simp only [compG, uG, dif_neg ho, dif_neg hu]
      rw [eo, eu]
      refine H.over _ v hv v' hv' ?_
      rwa [e₁, e₂, e₃, e₄]
    · obtain ⟨ho, hu⟩ := hfit'.2.2.2 x hge
      rw [(hin' _ ho).1, (hin' _ ho).2, (hin' _ hu).1, (hin' _ hu).2]
      exact H'.over x v hv v' hv' heq

/-- **The transition between two drawings in a disc.**  Two drawings of one slice adapted to a
column with the same marks differ by a homeomorphism that fixes all off the interior of the disc,
matching crossings and drawing the second diagram under the first chart; a free point and its
place in the second drawing lie on one free arc. -/
theorem exists_discTransition :
    ∃ G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x ∉ interior (Canon.roundDisc o ρ), G x = x) ∧
      G '' diagramSupport A.diagram = diagramSupport B.diagram ∧
      (∃ σ, MatchesCrossings A.diagram B.diagram G σ) ∧
      (∀ x ∈ freeSupport A.diagram,
        JoinedIn (freeSupport B.diagram) (G x) (B.chart.symm (A.chart x))) ∧
      Draws B.diagram (Knot.Link.ofPeriodOne W.link (Equiv.refl _)) (G.symm.trans A.chart) := by
  obtain ⟨G, hout, hin⟩ := exists_corrected h hS
  have hdraw := draws_symm_trans h hS hout hin
  obtain ⟨-, himgτ, σ₀, hσ₀⟩ := SameLink.exists_matchesCrossings A.draws B.draws
  obtain ⟨-, himgG, σ, hσ⟩ := SameLink.exists_matchesCrossings A.draws hdraw
  have hGeq : A.chart.trans (G.symm.trans A.chart).symm = G :=
    Homeomorph.ext fun z => congrArg G (A.chart.symm_apply_apply z)
  rw [hGeq] at himgG hσ
  refine ⟨G, hout, himgG, ⟨σ, hσ⟩, fun x hx => ?_, hdraw⟩
  by_cases hxU : x ∈ Canon.roundDisc o ρ
  · rw [hin x hx.1 hxU]
    exact JoinedIn.refl (mem_freeSupport_of_matchesCrossings himgτ hσ₀ hx)
  · rw [hout x fun hi => hxU (interior_subset hi)]
    exact joinedIn_of_notMem h hS hx hxU

end FloerLinks.LocalMaps

end
