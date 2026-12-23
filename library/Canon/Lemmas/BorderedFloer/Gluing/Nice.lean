/-
The diagram glued from two nice bordered diagrams is nice.
-/
import Canon.Lemmas.BorderedFloer.Gluing.CornerCount
import Canon.Lemmas.BorderedFloer.Gluing.RectangleRegion

/-!
# Niceness of the glued diagram

A region that misses the basepoint and comes near neither puncture is a region of one piece.
Otherwise it contains a rectangle of the first diagram at its puncture; the neck leads from it to
the rectangle of the second diagram between the same ends, and the two form one square.

## Main results

* `BorderedFloer.Gluing.piece_region`: a region of a piece away from the puncture.
* `BorderedFloer.Gluing.isNiceDiagram_gluedDiagram`: niceness.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3

noncomputable section

namespace BorderedFloer.Gluing

section

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A region of a piece away from the chart at the puncture is a region of the surface. -/
theorem piece_region {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph H.Surface Y) {L U : Set Y}
    (hsrc : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), x ∈ e.source)
    (hL : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ L ↔ x ∈ H.alphaSet))
    (hU : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), (e x ∈ U ↔ x ∈ H.betaSet)) {x : H.Surface}
    (hx : x ∉ H.alphaSet ∪ H.betaSet)
    (hd : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) H.endChart.source) :
    connectedComponentIn (L ∪ U)ᶜ (e x) = e '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ∧
      Nonempty (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ≃ₜ
        e '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  have hout : ∀ z ∈ closure R, z ∉ H.endChart.symm '' ball 0 (1 / 2) := fun z hz =>
    notMem_disc H (disjoint_left.1 (hd.closure_left H.endChart.open_source) hz)
      (ball_subset_ball (by norm_num))
  have hR : R ⊆ e.source := fun z hz => hsrc z (hout z (subset_closure hz))
  refine ⟨?_, ⟨e.homeomorphOfImageSubsetSource hR rfl⟩⟩
  have hiff : ∀ z ∈ closure R, (e z ∈ L ∪ U ↔ z ∈ H.alphaSet ∪ H.betaSet) := fun z hz =>
    or_congr (hL z (hout z hz)) (hU z (hout z hz))
  have hsub : e '' R ⊆ (L ∪ U)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ h
    exact connectedComponentIn_subset _ _ hz ((hiff z (subset_closure hz)).1 h)
  have hmem : e x ∈ e '' R := ⟨x, mem_connectedComponentIn hx, rfl⟩
  refine subset_antisymm ?_
    ((isPreconnected_connectedComponentIn.image _ (e.continuousOn.mono hR)).subset_connectedComponentIn
      hmem hsub)
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (e.isOpen_image_of_subset_source (isOpen_region H x) hR)
    ⟨e x, mem_connectedComponentIn (hsub hmem), hmem⟩ fun p hp => ?_
  have hK : IsClosed (e '' closure R) :=
    (isClosed_closure.isCompact.image_of_continuousOn
      (e.continuousOn.mono fun z hz => hsrc z (hout z hz))).isClosed
  obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono subset_closure) hK hp.1
  exact ⟨z, mem_region_of_mem_closure H
    (fun h => connectedComponentIn_subset _ _ hp.2 ((hiff z hz).2 h)) hz, rfl⟩

/-- A point between two neighbouring rays is off the curves. -/
theorem endPoint_notMem {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    endPoint H q q' s t ∉ H.alphaSet ∪ H.betaSet := by
  intro h
  have hn := norm_neckAt (θ := (1 - s) * H.angle q + s * H.angle q') ht.1.le
  have hz : (t : ℂ) *
      Complex.exp ((((1 - s) * H.angle q + s * H.angle q' : ℝ) : ℂ) * Complex.I) ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact ht.1.ne hn
  obtain ⟨r, hr⟩ := (DomainFiniteness.symm_mem_curves_iff H
    (mem_ball_zero_iff.2 (hn.trans_lt ht.2)) hz).1 h
  rw [hn] at hr
  exact convex_comb_ne H.angle_spec.1 hq hs r (eq_of_exp_eq
    (convex_comb_mem (H.angle_spec.2 q) (H.angle_spec.2 q') ⟨hs.1.le, hs.2.le⟩)
    (H.angle_spec.2 r) (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.1.ne') hr))

/-- A rectangle at the puncture contains one polar point between two ends only if it is the
rectangle of these ends. -/
theorem eq_of_endPoint_mem {q q' r r' : Fin (4 * k)} (hq : q'.val = q.val + 1)
    (hr : r'.val = r.val + 1) {R : Set H.Surface} (hR : IsEndRectangle H r r' R) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) (h : endPoint H q q' s t ∈ R) :
    r = q ∧ r' = q' := by
  obtain ⟨g, -, -, rfl, e⟩ := hR
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hg⟩ := h
  rcases le_or_gt b (3 / 4) with hb' | hb'
  · rw [(e a ha b hb).1 hb'] at hg
    have h1 := congrArg H.endChart hg
    rw [(endPoint_spec H r r' a ⟨hb.1.le, by linarith⟩).2,
      (endPoint_spec H q q' s ⟨ht.1.le, by linarith [ht.2]⟩).2] at h1
    have hbt : b = t := by
      have := congrArg norm h1
      rwa [norm_neckAt hb.1.le, norm_neckAt ht.1.le] at this
    subst hbt
    have := convex_comb_injective H.angle_spec.1 hr hq ha hs (eq_of_exp_eq
      (convex_comb_mem (H.angle_spec.2 r) (H.angle_spec.2 r') ⟨ha.1.le, ha.2.le⟩)
      (convex_comb_mem (H.angle_spec.2 q) (H.angle_spec.2 q') ⟨hs.1.le, hs.2.le⟩)
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hb.1.ne') h1))
    exact ⟨this, Fin.ext (by rw [hr, hq, this])⟩
  · exact absurd (hg ▸ ⟨_, mem_closedBall_zero_iff.2 ((norm_neckAt ht.1.le).trans_le ht.2), rfl⟩)
      ((e a ha b hb).2 hb')

/-- The middle of a rectangle at the puncture. -/
theorem endPoint_mem {q q' : Fin (4 * k)} {R : Set H.Surface} (hR : IsEndRectangle H q q' R) :
    endPoint H q q' (1 / 2) (1 / 2) ∈ R := by
  obtain ⟨g, -, -, rfl, e⟩ := hR
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨(1 / 2, 1 / 2), ⟨hh, hh⟩, (e _ hh _ hh).1 (by norm_num)⟩

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- A region of the glued diagram without the basepoint is in neither piece in the direction of
the basepoint. -/
theorem disjoint_baseRay {y : GluedSurface H₁ H₂}
    (hb : gluedBasepoint H₁ H₂ ∉ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y) :
    (∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), left H₁ H₂ x ∈ connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y →
      Disjoint (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ x) H₁.baseRay) ∧
    ∀ x ∉ H₂.endChart.symm '' ball 0 (1 / 2), right H₁ H₂ x ∈ connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ y →
      Disjoint (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ x) H₂.baseRay := by
  set O := (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ
  have hline : ∀ r ∈ Ioo (1 / 16 : ℝ) 1, neckAt H₁ H₂ r 0 ∉ connectedComponentIn O y := by
    intro r hr h
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq (neckAt_zero_mem_component H₁ H₂ hr)]
      at hb
    exact hb (mem_connectedComponentIn (by
      rw [mem_compl_iff, mem_union, not_or]
      exact ⟨(isPreconnected_compl_lowerCircle H₁ H₂).2, (isPreconnected_compl_upperCircle H₁ H₂).2⟩))
  refine ⟨fun x hx h => disjoint_left.2 ?_, fun x hx h => disjoint_left.2 ?_⟩
  · rintro z hz ⟨r, hr, rfl⟩
    have hoff : x ∉ H₁.alphaSet ∪ H₁.betaSet := fun ha => connectedComponentIn_subset _ _ h
      (ha.imp (left_mem_lower_iff H₁ H₂ hx).2 (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hx)).2)
    have := push_mem_component H₁ (left H₁ H₂) (fun _ h => mem_piece H₁ H₂ h)
      (fun _ h => left_mem_lower_iff H₁ H₂ h)
      (fun _ h => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ h)) hoff hz
    rw [radialPush_of_notMem H₁ hx, ← connectedComponentIn_eq h, radialPush_real H₁ hr] at this
    refine hline (max r (1 / 2)) ⟨lt_max_of_lt_right (by norm_num), max_lt hr.2 (by norm_num)⟩ ?_
    rwa [neckAt, show ((max r (1 / 2) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) =
      ((max r (1 / 2) : ℝ) : ℂ) by simp]
  · rintro z hz ⟨r, hr, rfl⟩
    have hoff : x ∉ H₂.alphaSet ∪ H₂.betaSet := fun ha => connectedComponentIn_subset _ _ h
      (ha.imp (right_mem_lower_iff H₁ H₂ hx).2
        (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hx)).2)
    have := push_mem_component H₂ (right H₁ H₂) (fun _ h => mem_piece' H₁ H₂ h)
      (fun _ h => right_mem_lower_iff H₁ H₂ h)
      (fun _ h => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ h)) hoff hz
    have hs : max r (1 / 2) ∈ Ico (1 / 2 : ℝ) 1 :=
      ⟨le_max_right _ _, max_lt hr.2 (by norm_num)⟩
    rw [radialPush_of_notMem H₂ hx, ← connectedComponentIn_eq h, radialPush_real H₂ hr,
      right_real_eq_neckAt H₁ H₂ ⟨by linarith [hs.1], hs.2⟩] at this
    refine hline _ ⟨?_, ?_⟩ this
    · rw [lt_div_iff₀ (by linarith [hs.1])]; linarith [hs.2]
    · rw [div_lt_one (by linarith [hs.1])]; linarith [hs.1]

/-- **The diagram glued from two nice bordered diagrams is nice.** -/
theorem isNiceDiagram_gluedDiagram (hd : 0 < H₁.genus + H₂.genus) (h₁ : IsNiceBordered H₁)
    (h₂ : IsNiceBordered H₂) :
    IsNiceDiagram (univ : Set (gluedDiagram H₁ H₂ hd).Surface) (gluedDiagram H₁ H₂ hd).lower
      (gluedDiagram H₁ H₂ hd).upper (range (gluedDiagram H₁ H₂ hd).w) := by
  set L := circleSet (lowerCircle H₁ H₂) with hLdef
  set U := circleSet (upperCircle H₁ H₂) with hUdef
  suffices ∀ y ∉ L ∪ U, gluedBasepoint H₁ H₂ ∉ connectedComponentIn (L ∪ U)ᶜ y →
      IsPolygonRegion univ L U 2 (connectedComponentIn (L ∪ U)ᶜ y) ∨
        IsPolygonRegion univ L U 4 (connectedComponentIn (L ∪ U)ᶜ y) by
    have hl : circleSet (gluedDiagram H₁ H₂ hd).lower = L := circleSet_comp _ (lowerIndex H₁ H₂)
    have hu : circleSet (gluedDiagram H₁ H₂ hd).upper = U := circleSet_comp _ (upperIndex H₁ H₂)
    intro y hy hdisj
    rw [hl, hu, ← compl_eq_univ_sdiff] at hdisj hy ⊢
    exact this y hy fun h => disjoint_left.1 hdisj h ⟨(0 : Fin 1), rfl⟩
  intro y hy hb
  obtain ⟨c, hc, hcount⟩ := exists_glued_corners H₁ H₂ h₁.1 h₂.1
  set R := connectedComponentIn (L ∪ U)ᶜ y with hR
  -- a region with a disc and a corner count is a polygon
  have hpoly : ∀ n₁ n₂ : ℕ, (n₁ + n₂ = 2 ∨ n₁ + n₂ = 4) → Nonempty (R ≃ₜ ball (0 : ℂ) 1) →
      {d : (L ∩ U : Set (GluedSurface H₁ H₂)) × ZMod 4 | cornerSet (c d.1) d.2 ⊆ R}.encard =
        (n₁ + n₂ : ℕ) →
      IsPolygonRegion univ L U 2 R ∨ IsPolygonRegion univ L U 4 R := by
    intro n₁ n₂ hn hhom henc
    have hreg : ∃ p ∈ univ \ (L ∪ U), R = connectedComponentIn (univ \ (L ∪ U)) p :=
      ⟨y, ⟨mem_univ _, hy⟩, by rw [← compl_eq_univ_sdiff]⟩
    rcases hn with h | h <;> rw [h] at henc
    exacts [.inl ⟨hreg, hhom, c, hc, henc⟩, .inr ⟨hreg, hhom, c, hc, henc⟩]
  obtain ⟨hray₁, hray₂⟩ := disjoint_baseRay H₁ H₂ hb
  have hneck : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 2), ∀ θ, neckAt H₁ H₂ r θ ∈ R →
      ∃ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), left H₁ H₂ x ∈ R := by
    intro r hr θ h
    obtain ⟨θ₀, hθ₀, he⟩ := exists_neck_angle H₁ H₂ r θ
    rw [← he] at h
    obtain ⟨θ', hθ'⟩ :=
      exists_neck_path H₁ H₂ hr hθ₀ fun h' => connectedComponentIn_subset _ _ h (.inl h')
    rw [← hLdef, ← hUdef, ← connectedComponentIn_eq h] at hθ'
    exact ⟨_, halfPoint_notMem H₁ θ', hθ'⟩
  have hz₁ : connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ H₁.puncture = ∅ :=
    connectedComponentIn_eq_empty fun h => h (.inl (.inl (.inl rfl)))
  have hz₂ : connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ H₂.puncture = ∅ :=
    connectedComponentIn_eq_empty fun h => h (.inl (.inl (.inl rfl)))
  by_cases hcase : ∃ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), left H₁ H₂ x ∈ R
  · obtain ⟨x, hx, hxR⟩ := hcase
    have hoff : x ∉ H₁.alphaSet ∪ H₁.betaSet := fun ha => connectedComponentIn_subset _ _ hxR
      (ha.imp (left_mem_lower_iff H₁ H₂ hx).2 (left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hx)).2)
    have hRx : R = connectedComponentIn (L ∪ U)ᶜ (left H₁ H₂ x) := connectedComponentIn_eq hxR
    rcases h₁.2 x hoff (hray₁ x hx hxR) with ⟨hdis, ⟨φ⟩, hn⟩ | ⟨q, q', hq, hrect, hn⟩
    · obtain ⟨heq, ⟨ψ⟩⟩ := piece_region H₁ (left H₁ H₂) (fun _ h => mem_piece H₁ H₂ h)
        (fun _ h => left_mem_lower_iff H₁ H₂ h)
        (fun _ h => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ h)) hoff hdis
      have hR' := hRx.trans heq
      obtain ⟨n, hn2, hn⟩ : ∃ n, (n + 0 = 2 ∨ n + 0 = 4) ∧ HasCorners H₁.alphaSet H₁.betaSet n
          (connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ x) := by
        rcases hn with h | h
        exacts [⟨2, .inl rfl, h⟩, ⟨4, .inr rfl, h⟩]
      refine hpoly n 0 hn2 ⟨(Homeomorph.setCongr hR').trans (ψ.symm.trans φ)⟩ (hcount y x
        H₂.puncture ?_ ?_ n 0 hn ?_)
      · intro z hz
        show left H₁ H₂ z ∈ R ↔ _
        rw [hR']
        refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
        rintro ⟨z', hz', he⟩
        exact (left H₁ H₂).injOn (mem_piece H₁ H₂ (notMem_disc H₁ (disjoint_left.1 hdis hz')
          (ball_subset_ball (by norm_num)))) (mem_piece H₁ H₂ hz) he ▸ hz'
      · intro z hz
        show right H₁ H₂ z ∈ R ↔ _
        rw [hR', hz₂]
        refine iff_of_false ?_ (notMem_empty z)
        rintro ⟨z', hz', he⟩
        exact left_ne_right H₁ H₂ (disjoint_left.1 hdis hz') (mem_piece' H₁ H₂ hz) he
      · rw [hz₂]; exact hasCorners_empty _ _
    · -- the neck leads to the middle of the rectangle of the same ends
      have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      set P := endPoint H₁ q q' (1 / 2) (1 / 2) with hP
      have hPd : P ∉ H₁.endChart.symm '' ball 0 (1 / 2) := halfPoint_notMem H₁ _
      have hPR : left H₁ H₂ P ∈ R := by
        have := push_mem_component H₁ (left H₁ H₂) (fun _ h => mem_piece H₁ H₂ h)
          (fun _ h => left_mem_lower_iff H₁ H₂ h)
          (fun _ h => left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ h)) hoff (endPoint_mem H₁ hrect)
        rwa [radialPush_of_notMem H₁ hx, radialPush_of_notMem H₁ hPd, ← hRx] at this
      have hrev : q.rev.val = q'.rev.val + 1 := by simp [Fin.val_rev]; omega
      set Z := endPoint H₂ q'.rev q.rev (1 / 2) (1 / 2) with hZ
      have hZd : Z ∉ H₂.endChart.symm '' ball 0 (1 / 2) := halfPoint_notMem H₂ _
      have hZoff := endPoint_notMem H₂ hrev hh hh
      set f := stripAngle H₁ H₂ q q' (1 / 2)
      have hf : Continuous f := (continuous_const.mul (contDiff_neckAngle H₁ H₂ q).continuous).add
        (continuous_const.mul (contDiff_neckAngle H₁ H₂ q').continuous)
      have h8 : neckAt H₁ H₂ (1 / 8) (f (1 / 8)) = right H₁ H₂ Z := by
        rw [neckAt_eq_right H₁ H₂ q q' (1 / 2) ⟨by norm_num, by norm_num⟩, hZ]
        norm_num
      have hZR : right H₁ H₂ Z ∈ R := by
        have hpath := ((isPreconnected_Icc (a := (1 / 8 : ℝ)) (b := 1 / 2)).image _
          ((continuousOn_neckAt H₁ H₂ hf).mono fun r hr =>
            ⟨by linarith [hr.1], by linarith [hr.2]⟩)).subset_connectedComponentIn
          (F := (L ∪ U)ᶜ) ⟨1 / 2, right_mem_Icc.2 (by norm_num),
            neckAt_eq_left H₁ H₂ q q' (1 / 2) (by norm_num)⟩ ?_
            ⟨1 / 8, left_mem_Icc.2 (by norm_num), h8⟩
        · rwa [← hP, ← connectedComponentIn_eq hPR] at hpath
        rintro _ ⟨r, hr, rfl⟩
        rcases hr.1.eq_or_lt with rfl | hr8
        · simp only [h8]
          exact fun h => hZoff (h.imp (right_mem_lower_iff H₁ H₂ hZd).1
            (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hZd)).1)
        rintro (h | h)
        · exact neckAt_notMem_lower H₁ H₂ ⟨hr8, hr.2⟩
            (Ioo_subset_Ioc_self (stripAngle_mem H₁ H₂ q q' ⟨hh.1.le, hh.2.le⟩ r))
            (convex_comb_ne (neckAngle_strictAnti H₁ H₂ r) hq hh) h
        · obtain ⟨j, hj⟩ := mem_iUnion.1 ((left_mem_upper_iff H₁ H₂
            (neckAt_mem H₁ H₂ ⟨by linarith, by linarith [hr.2]⟩)).1 h)
          exact disjoint_left.1 (H₁.circle_spec.1 j).2 hj (H₁.endChart.map_target
            (mem_endChart_target H₁ ((norm_neckAt (by linarith)).trans_lt (by linarith [hr.2]))))
      rcases h₂.2 Z hZoff (hray₂ Z hZd hZR) with ⟨hdis, -, -⟩ | ⟨r, r', hr, hrect', hn'⟩
      · exact absurd (endPoint_spec H₂ q'.rev q.rev (1 / 2) ⟨by norm_num, by norm_num⟩).1
          (disjoint_left.1 hdis (mem_connectedComponentIn hZoff))
      obtain ⟨rfl, rfl⟩ := eq_of_endPoint_mem H₂ hrev hr hrect' hh ⟨by norm_num, by norm_num⟩
        (mem_connectedComponentIn hZoff)
      obtain ⟨G, hG, ⟨φ⟩, hGl, hGr⟩ := exists_glued_rectangle hq hrect hrect' rfl rfl
      have hRG : R = G := hRx.trans (hG _ ((hGl x hx).2 (mem_connectedComponentIn hoff)))
      exact hpoly 2 2 (.inr rfl) ⟨(Homeomorph.setCongr hRG).trans φ⟩
        (hcount y x Z (fun z hz => by show left H₁ H₂ z ∈ R ↔ _; rw [hRG]; exact hGl z hz)
          (fun z hz => by show right H₁ H₂ z ∈ R ↔ _; rw [hRG]; exact hGr z hz) 2 2 hn hn')
  · have hno : ∀ r ∈ Icc (1 / 8 : ℝ) (1 / 2), ∀ θ, neckAt H₁ H₂ r θ ∉ R := fun r hr θ h =>
      hcase (hneck r hr θ h)
    rcases exists_outer_or_neck H₁ H₂ y with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩ | ⟨r, hr, θ, -, hxy⟩
    · exact absurd ⟨x, hx, hxy ▸ mem_connectedComponentIn hy⟩ hcase
    swap
    · exact absurd (hxy ▸ mem_connectedComponentIn hy) (hno r (Ioo_subset_Icc_self hr) θ)
    have hxR : right H₁ H₂ x ∈ R := hxy ▸ mem_connectedComponentIn hy
    have hoff : x ∉ H₂.alphaSet ∪ H₂.betaSet := fun ha => connectedComponentIn_subset _ _ hxR
      (ha.imp (right_mem_lower_iff H₁ H₂ hx).2
        (right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hx)).2)
    have hRx : R = connectedComponentIn (L ∪ U)ᶜ (right H₁ H₂ x) := connectedComponentIn_eq hxR
    rcases h₂.2 x hoff (hray₂ x hx hxR) with ⟨hdis, ⟨φ⟩, hn⟩ | ⟨q, q', hq, hrect, -⟩
    · obtain ⟨heq, ⟨ψ⟩⟩ := piece_region H₂ (right H₁ H₂) (fun _ h => mem_piece' H₁ H₂ h)
        (fun _ h => right_mem_lower_iff H₁ H₂ h)
        (fun _ h => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ h)) hoff hdis
      have hR' := hRx.trans heq
      obtain ⟨n, hn2, hn⟩ : ∃ n, (0 + n = 2 ∨ 0 + n = 4) ∧ HasCorners H₂.alphaSet H₂.betaSet n
          (connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ x) := by
        rcases hn with h | h
        exacts [⟨2, .inl rfl, h⟩, ⟨4, .inr rfl, h⟩]
      refine hpoly 0 n hn2 ⟨(Homeomorph.setCongr hR').trans (ψ.symm.trans φ)⟩ (hcount y
        H₁.puncture x ?_ ?_ 0 n ?_ hn)
      · intro z hz
        rw [hz₁]
        exact iff_of_false (fun h => hcase ⟨z, hz, h⟩) (notMem_empty z)
      · intro z hz
        show right H₁ H₂ z ∈ R ↔ _
        rw [hR']
        refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
        rintro ⟨z', hz', he⟩
        exact (right H₁ H₂).injOn (mem_piece' H₁ H₂ (notMem_disc H₂ (disjoint_left.1 hdis hz')
          (ball_subset_ball (by norm_num)))) (mem_piece' H₁ H₂ hz) he ▸ hz'
      · rw [hz₁]; exact hasCorners_empty _ _
    · -- a rectangle of the second diagram comes to the neck
      have hP : endPoint H₂ q q' (1 / 2) (1 / 2) ∉ H₂.endChart.symm '' ball 0 (1 / 2) :=
        halfPoint_notMem H₂ _
      have := push_mem_component H₂ (right H₁ H₂) (fun _ h => mem_piece' H₁ H₂ h)
        (fun _ h => right_mem_lower_iff H₁ H₂ h)
        (fun _ h => right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ h)) hoff (endPoint_mem H₂ hrect)
      rw [radialPush_of_notMem H₂ hx, radialPush_of_notMem H₂ hP, ← hRx] at this
      refine absurd this ?_
      set α := (1 - 1 / 2) * H₂.angle q + 1 / 2 * H₂.angle q' with hα
      have h8 : neckAt H₁ H₂ (1 / 8) (-α) = right H₁ H₂ (endPoint H₂ q q' (1 / 2) (1 / 2)) := by
        rw [neckAt, left_symm_eq_right H₁ H₂
          (z := ((1 / 8 : ℝ) : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I))
          (by rw [norm_neckAt (by norm_num)]; norm_num)
          (by rw [norm_neckAt (by norm_num)]; norm_num), endPoint, ← hα, Complex.ofReal_neg,
          neg_mul, Complex.exp_neg]
        congr 2
        push_cast
        field_simp
        norm_num
      rw [← h8]
      exact hno _ ⟨le_rfl, by norm_num⟩ _

end BorderedFloer.Gluing
