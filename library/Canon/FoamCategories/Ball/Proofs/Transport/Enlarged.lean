/-
Pairs of drawings enlarged to the outsides of another pair.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.Assembly
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedDrawing

/-!
# Enlarged pairs

Two pairs of drawings have concentric discs, and outside the smaller the passage from the first
drawing of a link to the second is one for the two links.  The same polylines then enlarge both
drawings of the first pair, and the enlarged pair is changed alike: a point between the discs is
joined along its polyline to points outside the larger disc.

## Main results

* `FloerLinks.LocalMaps.hasEnlargedPairs`: **pairs enlarge.**
* `FloerLinks.LocalMaps.hasTransport`, `hasSelfTransport`: **transports.**
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.Adapted
open FloerLinks.Enlarging (arcFrom joinedIn_arcFrom segment_subset_arcFrom)
open FloerLinks.TraceMatching (freeSupport)
open FloerLinks.OuterPassing (IsAlike)

noncomputable section

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

/-- A free point at which a segment ends is joined along it to free points near by. -/
theorem exists_free_near {D : DrawnDiagram} {e : Fin D.numEdges} {z : ℝ × ℝ}
    (hz : z ∈ freeSupport D) (hze : z = D.tail e ∨ z = D.head e) :
    ∃ w ∈ segment ℝ (D.tail e) (D.head e), w ≠ D.tail e ∧ w ≠ D.head e ∧
      segment ℝ z w ⊆ freeSupport D := by
  -- the crossing points are finitely many
  set S : Set (ℝ × ℝ) := ⋃ x : Fin D.numCrossings, {p | Placement.IsCrossPoint D x p}
  have hS : S.Finite := finite_iUnion fun x =>
    Set.Subsingleton.finite fun p hp q hq => Placement.crossPoint_unique hp hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl z fun h => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 h
    exact hz.2 x hx
  have hzs : z ∈ segment ℝ (D.tail e) (D.head e) := by
    rcases hze with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  -- a point towards the other end
  set b := if z = D.tail e then D.head e else D.tail e with hb
  have hzb : z ≠ b := by
    rcases hze with rfl | rfl
    · simpa [hb] using D.tail_ne_head e
    · simp [hb, (D.tail_ne_head e).symm]
  obtain ⟨s, hs, hs1, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * ‖b - z‖ < δ := by
    refine ⟨min (1 / 2) (δ / (2 * (‖b - z‖ + 1))), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (b - z)]
  set w := lineMap z b s with hw
  have hwseg : w ∈ segment ℝ (D.tail e) (D.head e) := by
    refine (convex_segment _ _).segment_subset hzs ?_
      ((segment_eq_image_lineMap ℝ z b).symm.subset ⟨s, ⟨hs.le, hs1.le⟩, rfl⟩)
    rw [hb]
    split <;> simp [left_mem_segment, right_mem_segment]
  have hne : w ≠ z ∧ w ≠ b := by
    refine ⟨fun h => hs.ne' ?_, fun h => hs1.ne ?_⟩
    · exact AffineMap.lineMap_injective ℝ hzb (by rw [← hw, h, AffineMap.lineMap_apply_zero])
    · exact AffineMap.lineMap_injective ℝ hzb (by rw [← hw, h, AffineMap.lineMap_apply_one])
  obtain ⟨hwt, hwh⟩ : w ≠ D.tail e ∧ w ≠ D.head e := by
    rcases hze with rfl | rfl
    · exact ⟨hne.1, by simpa [hb] using hne.2⟩
    · exact ⟨by simpa [hb, (D.tail_ne_head e).symm] using hne.2, hne.1⟩
  refine ⟨w, hwseg, hwt, hwh, fun p hp => ⟨mem_iUnion.2
    ⟨e, (convex_segment _ _).segment_subset hzs hwseg hp⟩, fun x hx => ?_⟩⟩
  refine hball ((convex_ball z δ).segment_subset (Metric.mem_ball_self hδ) ?_ hp)
    (mem_iUnion.2 ⟨x, hx⟩)
  rw [Metric.mem_ball, dist_eq_norm, hw, AffineMap.lineMap_apply_module']
  rwa [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le]

variable {L L' : Canon.Link} {o c : ℝ × ℝ} {ρ₀ ρ r : ℝ} {m₀ m : ℕ} {A A' : Drawn L}
  {B B' : Drawn L'}

/-- Diagrams with the same segments outside a disc have the same rim points and the same of them
where segments start. -/
theorem rim_points_iff {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)}
    (h : {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} =
      {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)}) (z : ℝ × ℝ) :
    ((∃ e, ¬InDisc D U e ∧ (z = D.tail e ∨ z = D.head e)) →
        ∃ e, ¬InDisc D' U e ∧ (z = D'.tail e ∨ z = D'.head e)) ∧
      ((∃ e, ¬InDisc D U e ∧ D.tail e = z) → ∃ e, ¬InDisc D' U e ∧ D'.tail e = z) := by
  have key : ∀ e, ¬InDisc D U e → ∃ e', ¬InDisc D' U e' ∧ D'.tail e' = D.tail e ∧
      D'.head e' = D.head e := fun e he => by
    obtain ⟨e', he', hx⟩ := h.subset ⟨e, he, rfl⟩
    exact ⟨e', he', (congrArg Prod.fst hx).symm, (congrArg Prod.snd hx).symm⟩
  refine ⟨fun ⟨e, he, hz⟩ => ?_, fun ⟨e, he, hz⟩ => ?_⟩ <;> obtain ⟨e', he', ht, hh⟩ := key e he
  · exact ⟨e', he', by rw [ht, hh]; exact hz⟩
  · exact ⟨e', he', ht.trans hz⟩

/-- **Pairs enlarge.** -/
theorem hasEnlargedPairs : HasEnlargedPairs := by
  intro L L' hL hL' c o r ρ₀ ρ m₀ m A A' B B' hcr hcr' hρ₀ hlt hAB hAB' hA hB hA' hB' heq
  classical
  -- a name for each disc
  set U₀ := Canon.roundDisc o ρ₀ with hU₀
  set U := Canon.roundDisc o ρ with hU
  have hfitA := hAB.2.2.2.2.2.1
  have hfitB := hAB.2.2.2.2.2.2.1
  have hfitA' := hAB'.2.2.2.2.2.1
  have hfitB' := hAB'.2.2.2.2.2.2.1
  set φ := A.chart.trans A'.chart.symm with hφ
  have hφU : φ '' U₀ = U := by
    rw [hφ, show ⇑(A.chart.trans A'.chart.symm) = ⇑A'.chart.symm ∘ ⇑A.chart from rfl, image_comp,
      hA, ← hA', ← image_comp, A'.chart.symm_comp_self, image_id]
  -- the points of the rim where segments outside end, with the polylines
  set R : Set (ℝ × ℝ) := {z | z ∈ U₀ ∧
    ∃ e, ¬InDisc A.diagram U₀ e ∧ (z = A.diagram.tail e ∨ z = A.diagram.head e)} with hR
  have hRfin : R.Finite :=
    ((finite_range A.diagram.tail).union (finite_range A.diagram.head)).subset
    fun z ⟨_, e, _, hz⟩ => hz.imp (fun h => ⟨e, h.symm⟩) fun h => ⟨e, h.symm⟩
  have := hRfin.to_subtype
  have hRfr : ∀ z ∈ R, z ∈ U₀ ∧ z ∉ interior U₀ := fun z ⟨hz, e, he, hze⟩ =>
    ⟨hz, notMem_interior_of_not_inDisc hfitA he (by
      rcases hze with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _])⟩
  obtain ⟨n, rad, v, hv, hvend⟩ := Transport.exists_polylines (o := o) hρ₀ hlt (f := φ)
    (SameLink.exists_matchesCrossings A.draws A'.draws).1 hφU (p := ((↑) : R → ℝ × ℝ))
    (fun i => by
      rw [(isCompact_roundDisc o ρ₀).isClosed.frontier_eq]
      exact hRfr _ i.2)
    Subtype.val_injective
  set fwd : R → Bool := fun i => decide (∃ e, ¬InDisc A.diagram U₀ e ∧ A.diagram.tail e = i.1)
    with hfwd
  have hout : {x | ∃ e, ¬InDisc A.diagram U₀ e ∧ x = (A.diagram.tail e, A.diagram.head e)} =
      {x | ∃ e, ¬InDisc B.diagram U₀ e ∧ x = (B.diagram.tail e, B.diagram.head e)} :=
    hAB.2.2.2.2.2.2.2.1
  have hlA : RimLines A A' o ρ₀ n v fwd := by
    refine ⟨fun x => ?_, fun i => ?_, fun i => ?_⟩
    · simp only [(hvend _).1]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    · rw [(hvend i).1, hfwd]
      exact decide_eq_true_iff
    · rw [(hvend i).2, (hvend i).1]
      rfl
  have hlB : RimLines B B' o ρ₀ n v fwd := by
    refine ⟨fun x => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hlA.start_iff x]
      exact and_congr_right fun _ =>
        ⟨(rim_points_iff hout x).1, (rim_points_iff hout.symm x).1⟩
    · rw [hlA.fwd_iff i]
      exact ⟨(rim_points_iff hout _).2, (rim_points_iff hout.symm _).2⟩
    · rw [hlA.end_eq i]
      exact heq fun h => (hRfr _ i.2).2 ((hvend i).1 ▸ h)
  obtain ⟨A₁, hagA, hrimA, heqA, himgA, hfitA₁, hinA, hsetA, hcpA, hjA, harcA, hgA⟩ :=
    exists_enlargedDrawing hL hcr hρ₀ hlt hfitA hA hfitA' hA' hv hlA
  obtain ⟨B₁, hagB, hrimB, heqB, himgB, hfitB₁, hinB, hsetB, hcpB, hjB, harcB, hgB⟩ :=
    exists_enlargedDrawing hL' hcr' hρ₀ hlt hfitB hB hfitB' hB' hv hlB
  have hag₁ : AgreeOutside A₁.diagram B₁.diagram U m := hagA.symm.trans (hAB'.trans hagB)
  have hag₀ : AgreeOutside A₁.diagram B₁.diagram U₀ m :=
    ⟨strictConvex_roundDisc o ρ₀, isCompact_roundDisc o ρ₀, hAB.2.2.1, A₁.uncoloured,
      B₁.uncoloured, hfitA₁, hfitB₁,
      hsetA.trans ((congrArg (· ∪ _) hAB'.2.2.2.2.2.2.2.1).trans hsetB.symm),
      hag₁.2.2.2.2.2.2.2.2⟩
  refine ⟨A₁, B₁, hagA, hagB, hag₁, hrimA, hrimB, heqA, heqB, himgA, himgB,
    ⟨hAB, hag₀, hinA, hinB, hcpA, hcpB, hjA, hjB, fun x hx => ?_, fun y hy hyU₀ => ?_⟩⟩
  · rw [hgA hx, hgB hx]
    exact heq hx
  have hj := joins_of_rimLines hcr hfitA hA hρ₀ hlt hfitA' hA' hv hlA
  -- the origin of a free point outside the large disc
  have hfrom : ∀ y ∈ freeSupport A₁.diagram, y ∉ U → ∃ z ∈ freeSupport A.diagram, z ∉ U₀ ∧
      A.chart.trans A₁.chart.symm z = y := fun y hy hyU => by
    obtain ⟨z, hz, e⟩ := (OuterPassing.image_freeSupport A A₁).superset hy
    refine ⟨z, hz, fun hzU => hyU ?_, e⟩
    rw [← e]
    show A₁.chart.symm (A.chart z) ∈ U
    rw [← A₁.chart.injective.mem_set_image, A₁.chart.apply_symm_apply]
    exact (hA.trans himgA.symm).subset (mem_image_of_mem A.chart hzU)
  by_cases hyU : y ∈ U
  swap
  · obtain ⟨z, hz, hzU, rfl⟩ := hfrom y hy hyU
    exact ⟨z, hz, hzU, .refl hy, .refl (mem_freeSupport_of_agreeOutside hag₀ hy hyU₀)⟩
  -- the polyline through the point
  obtain ⟨i, hyi⟩ : ∃ i, y ∈ arcFrom v n i 0 := by
    obtain ⟨e, hye⟩ := mem_iUnion.1 hy.1
    have he₀ : ¬InDisc A₁.diagram U₀ e := fun h =>
      hyU₀ ((strictConvex_roundDisc o ρ₀).convex.segment_subset h.1 h.2 hye)
    rcases hsetA.subset ⟨e, he₀, rfl⟩ with ⟨d, hd, hde⟩ | ⟨a, ha⟩
    · obtain ⟨ht, hh⟩ : A₁.diagram.tail e = A'.diagram.tail d ∧
          A₁.diagram.head e = A'.diagram.head d := ⟨congrArg Prod.fst hde, congrArg Prod.snd hde⟩
      rw [ht, hh] at hye
      rcases hj.outer_rim d hd y hye hyU with rfl | rfl
      · obtain ⟨i, -, hi⟩ := hj.outer_tail d hd hyU
        exact ⟨i, hi ▸ Enlarging.end_mem_arcFrom i 0⟩
      · obtain ⟨i, -, hi⟩ := hj.outer_head d hd hyU
        exact ⟨i, hi ▸ Enlarging.end_mem_arcFrom i 0⟩
    · refine ⟨a.1, segment_subset_arcFrom (Nat.zero_le _) a.2.2 ?_⟩
      rw [← Enlarging.Joins.segment_ends (fwd := fwd) a, ha]
      exact hye
  -- and a point past its end
  obtain ⟨d, hd, hdz⟩ : ∃ d, ¬InDisc A₁.diagram U d ∧
      (v i n = A₁.diagram.tail d ∨ v i n = A₁.diagram.head d) := by
    obtain ⟨d', hd', hz⟩ : ∃ d', ¬InDisc A'.diagram U d' ∧
        (v i n = A'.diagram.tail d' ∨ v i n = A'.diagram.head d') := by
      cases hf : fwd i
      · exact (hj.outer_end i hf).imp fun _ h => ⟨h.1, .inr h.2.symm⟩
      · exact (hj.outer_start i hf).imp fun _ h => ⟨h.1, .inl h.2.symm⟩
    obtain ⟨d, hd, ht, hh⟩ := hagA.exists_not_inDisc hd'
    exact ⟨d, hd, hz.imp (fun h => h.trans ht) fun h => h.trans hh⟩
  have hzU : v i n ∈ U := by
    rw [hlA.end_eq, ← hφU]
    exact ⟨v i 0, ((hlA.start_iff _).1 ⟨i, rfl⟩).1, rfl⟩
  have hzfree := harcA i (Enlarging.end_mem_arcFrom i 0)
  obtain ⟨w, hw, hwt, hwh, hseg⟩ := exists_free_near hzfree hdz
  have hfitA₁' := hagA.2.2.2.2.2.2.1
  have hwU : w ∉ U := fun hwU => by
    rcases mem_ends_of_not_inDisc A₁.draws hcr himgA hfitA₁' hd hw hwU with h | h
    exacts [hwt h, hwh h]
  have hwfree : w ∈ freeSupport A₁.diagram := hseg (right_mem_segment ℝ _ _)
  obtain ⟨z, hz, hzU₀, e⟩ := hfrom w hwfree hwU
  have hzseg : v i n ∈ segment ℝ (A₁.diagram.tail d) (A₁.diagram.head d) := by
    rcases hdz with h | h <;> rw [h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hsegB : segment ℝ (v i n) w ⊆ freeSupport B₁.diagram := fun p hp =>
    mem_freeSupport_of_agreeOutside hag₀ (hseg hp) fun hpU => by
      have hpU' : p ∈ interior U := hj.subset hpU
      exact notMem_interior_of_not_inDisc hfitA₁' hd
        ((convex_segment _ _).segment_subset hzseg hw hp) hpU'
  have hjoin : ∀ {T : Set (ℝ × ℝ)}, arcFrom v n i 0 ⊆ T → segment ℝ (v i n) w ⊆ T →
      JoinedIn T w y := fun {T} h₁ h₂ =>
    ((((convex_segment (v i n) w).isPathConnected ⟨w, right_mem_segment ℝ _ _⟩).joinedIn _
      (right_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)).mono h₂).trans
        ((joinedIn_arcFrom hyi).symm.mono h₁)
  exact ⟨z, hz, hzU₀, e ▸ hjoin (harcA i) hseg, e ▸ hjoin (harcB i) hsegB⟩

variable {N : ℕ} (hN : 2 ≤ N) (hC : HasComparisons N) (hT : HasTangleAlgebra N)
  (hL : HasLocalComparisons N)
include hN hC hT hL

/-- **Transport between sections.** -/
theorem hasTransport : HasTransport N :=
  hasTransport_of_enlarged hN hC hT hL hasEnlargedPairs

/-- **Transport over one slice.** -/
theorem hasSelfTransport : HasSelfTransport N :=
  hasSelfTransport_of_enlarged hN hC hT hL hasEnlargedPairs

end FloerLinks.LocalMaps

end
