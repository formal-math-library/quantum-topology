/-
The finger model of a finger disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerBigons
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling

/-!
# The finger model of a finger disc

The index formula gives the classes of the half moon, the tip and the lens index one, and the
first two are empty bigons.  So a finger disc whose leftmost part is in the region of an old
basepoint and whose tip has Euler measure one half is a finger model.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.isEmptyPolygon_piece`: the two empty bigons.
* `FloerAnalysis.BP.IsFingerDisc.exists_isFingerModel`: the finger model.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer
open scoped Manifold

noncomputable section

namespace FloerAnalysis.BP.IsFingerDisc

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ} {j : Fin D.k}

/-- The points of an old generator are crossings off the disc and off the new circles. -/
theorem old_point_spec (h : IsFingerDisc D R φ O) (t : D.Generator) {p : D.Surface}
    (hp : p ∈ SymmetricProductSpace.points (t : SymmetricProductSpace D.Surface D.d)) :
    p ∈ circleSet h.pairData.addPair.lower ∩ circleSet h.pairData.addPair.upper ∧
      p ∉ range h.pairData.a ∩ range h.pairData.b ∧ p ∉ φ '' closedBall (0 : ℂ) 2 := by
  obtain ⟨k, hk⟩ := mem_iUnion_of_mem_points t.2.1 hp
  obtain ⟨k', hk'⟩ := mem_iUnion_of_mem_points t.2.2 hp
  refine ⟨⟨?_, ?_⟩, fun hab => ?_, h.notMem_points t hp⟩
  · rw [h.pairData.circleSet_lower]
    exact Or.inr (mem_iUnion.2 ⟨k, hk⟩)
  · rw [h.pairData.circleSet_upper]
    exact Or.inr (mem_iUnion.2 ⟨k', hk'⟩)
  · exact disjoint_left.1 h.pairData.disjoint_new.1 hab.1 (Or.inl (mem_iUnion.2 ⟨k, hk⟩))

/-- The point measure of a piece at a generator is `1 / 4`. -/
theorem pointMeasure_piece (h : IsFingerDisc D R φ O)
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ))) (t : D.Generator)
    (u : ↥(range h.pairData.a ∩ range h.pairData.b)) :
    pointMeasure (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' A).indicator 1)
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), (u : D.Surface))) = 1 / 4 := by
  rw [pointMeasure, points_appendPoint, Multiset.map_cons, Multiset.sum_cons,
    h.pointMeasureAt_common hF u.2 hA, Multiset.sum_eq_zero, add_zero]
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
  obtain ⟨hcr, hab, hout⟩ := h.old_point_spec t hp
  obtain ⟨hHL, htip, -⟩ := h.pointMeasureAt_other hcr hab
  rcases hA with rfl | rfl | rfl
  exacts [hHL _ (Or.inl rfl), htip hout, hHL _ (Or.inr rfl)]

/-- A class with the indicator of a piece of Euler measure one half as domain has index one. -/
theorem hasClass_piece (h : IsFingerDisc D R φ O)
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ)))
    (he : eulerMeasure (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' A).indicator 1) = 1 / 2)
    (t : D.Generator) (u v : ↥(range h.pairData.a ∩ range h.pairData.b))
    (hc : ∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
        (torus (range ∘ h.pairData.addPair.upper)) (h.pairData.generatorEquiv (t, u)).1
        (h.pairData.generatorEquiv (t, v)).1,
      IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
        ((φ '' A).indicator 1)) :
    HasClass h.pairData.addPair
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), (u : D.Surface)))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), (v : D.Surface)))
      ((φ '' A).indicator 1) 1 := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨⟨μ, hμ, -⟩, hformula⟩ := hasIndexFormula h.pairData.addPair
    (h.pairData.generatorEquiv (t, u)) (h.pairData.generatorEquiv (t, v)) c
  have hval := hformula μ _ hμ hc
  have m₁ : pointMeasure (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' A).indicator 1) (h.pairData.generatorEquiv (t, u)).1 = 1 / 4 :=
    h.pointMeasure_piece hF hA t u
  have m₂ : pointMeasure (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' A).indicator 1) (h.pairData.generatorEquiv (t, v)).1 = 1 / 4 :=
    h.pointMeasure_piece hF hA t v
  rw [he, m₁, m₂] at hval
  obtain rfl : μ = 1 := by
    norm_num at hval
    exact hval
  exact ⟨c, hc, hμ⟩

/-- **The half moon and the tip are empty bigons** from one common point to the other. -/
theorem isEmptyPolygon_piece (h : IsFingerDisc D R φ O)
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip} : Set (Set ℂ))) (t : D.Generator)
    (u v : ↥(range h.pairData.a ∩ range h.pairData.b))
    (hc : ∃ c : WhitneyClass (torus (range ∘ h.pairData.addPair.lower))
        (torus (range ∘ h.pairData.addPair.upper)) (h.pairData.generatorEquiv (t, u)).1
        (h.pairData.generatorEquiv (t, v)).1,
      IsDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) c
        ((φ '' A).indicator 1)) :
    IsPolygonDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) 1
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), (u : D.Surface)))
      (appendPoint ((t : SymmetricProductSpace D.Surface D.d), (v : D.Surface)))
      ((φ '' A).indicator 1) := by
  classical
  have hA3 : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ)) :=
    hA.imp_right fun e => Or.inl e
  obtain ⟨E, K, hcE, hiE, hop, hcl, hG, hK, hK2, hAK, hKA⟩ : ∃ (E : ℂ → ℂ) (K : Set ℂ),
      ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧ E '' ball 0 1 = A ∧
        E '' closedBall 0 1 = K ∧ IsOpen A ∧ IsCompact K ∧ K ⊆ closedBall (0 : ℂ) 2 ∧ A ⊆ K ∧
        K \ A ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1 := by
    rcases hA with rfl | rfl
    · obtain ⟨E, a, b, c, d, -⟩ := exists_halfMoon_disc
      exact ⟨E, _, a, b, c, d, piece_closures _ (Or.inl rfl)⟩
    · obtain ⟨E, a, b, c, d, -⟩ := exists_fingerTip_disc
      exact ⟨E, _, a, b, c, d, piece_closures _ (Or.inr (Or.inl rfl))⟩
  obtain ⟨hinter, hne⟩ := h.range_inter_eq
  have hE2 : ∀ ξ ∈ closedBall (0 : ℂ) 1, E ξ ∈ closedBall (0 : ℂ) 2 := fun ξ hξ =>
    hK2 (hcl ▸ mem_image_of_mem E hξ)
  have hdisc := h.closure_level_piece hcE hop hcl hK2 hG
  refine ⟨hc, fun p _ => ?_, ?_, ?_, fun p hp => ?_, fun p hp hint => ?_⟩
  · by_cases e : p ∈ φ '' A <;> simp [e]
  · rw [hdisc, ← hcl, ← image_comp]
    exact nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1)
      (h.isDisc.contMDiffOn.continuousOn.comp hcE fun ξ hξ => h.subset (hE2 ξ hξ))
      ((h.isDisc.injOn.mono h.subset).comp hiE hE2) subset_rfl
  · rw [show ((2 * 1 : ℕ) : ℕ∞) = 2 from rfl, ← Set.encard_pair hne, ← hinter]
    congr 1
    ext p
    refine ⟨fun ⟨hp, hm⟩ => ?_, fun hp => ⟨(isCrossing_iff h.pairData.addPair).2
      ⟨mem_iUnion.2 ⟨0, hp.1⟩, mem_iUnion.2 ⟨0, hp.2⟩⟩, h.pointMeasureAt_common hF hp hA3⟩⟩
    by_contra hab
    obtain ⟨hHL, hout, hin⟩ :=
      h.pointMeasureAt_other ((isCrossing_iff h.pairData.addPair).1 hp) hab
    rcases hA with rfl | rfl
    · rw [hHL _ (Or.inl rfl)] at hm
      norm_num at hm
    · by_cases h2 : p ∈ φ '' closedBall (0 : ℂ) 2
      · rw [hin h2] at hm
        norm_num at hm
      · rw [hout h2] at hm
        norm_num at hm
  · by_cases hab : p ∈ range h.pairData.a ∩ range h.pairData.b
    · rw [h.pointMeasureAt_common hF hab hA3]
      norm_num
    obtain ⟨hHL, hout, hin⟩ :=
      h.pointMeasureAt_other ((isCrossing_iff h.pairData.addPair).1 hp) hab
    rcases hA with rfl | rfl
    · rw [hHL _ (Or.inl rfl)]
      norm_num
    · by_cases h2 : p ∈ φ '' closedBall (0 : ℂ) 2
      · rw [hin h2]
        norm_num
      · rw [hout h2]
        norm_num
  · rw [hdisc] at hint
    have hp' : p ∈ φ '' K := interior_subset hint
    simp only [points_appendPoint, Multiset.mem_cons] at hp
    have hold : p ∈ SymmetricProductSpace.points (t : SymmetricProductSpace D.Surface D.d) →
        False := fun ht => h.notMem_points t ht (image_mono hK2 hp')
    have hcommon : p ∈ range h.pairData.a ∩ range h.pairData.b := by
      rcases hp with (rfl | hp) | (rfl | hp)
      exacts [u.2, (hold hp).elim, v.2, (hold hp).elim]
    obtain ⟨c, hch, -, -, h2, -⟩ := hF.quarters p hcommon
    obtain ⟨e, het, he0, -, hes⟩ := exists_chart_of_isCrossingChart_univ hch
    obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 ((e.continuousAt_symm
      (by simp [het] : (0 : ℂ) ∈ e.target)).preimage_mem_nhds
        (he0.symm ▸ mem_interior_iff_mem_nhds.1 hint))
    obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball 2 hr
    have hzK : e.symm z ∈ φ '' K := hrK hzr
    have hz2 : e.symm z ∈ cornerSet c 2 := hes 2 ▸ mem_image_of_mem _ hz
    have hw := h2 hz2
    have hreg := eq_on_regions (D := h.pairData.addPair) (h.eventually_indicator_pieces hA3)
    have hv := hreg (D.w j) (connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩) _ hw
    have hwA : D.w j ∉ φ '' A := fun hm => hF.w_notMem j (by
      rcases hA with rfl | rfl
      exacts [Or.inl hm, Or.inr hm])
    rw [indicator_of_notMem hwA, indicator_apply_eq_zero] at hv
    have hzoff : e.symm z ∈
        (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ :=
      connectedComponentIn_subset _ _ hw
    have hdiff := (h.closure_piece hK hK2 hAK hKA).2
    exact hzoff (by
      rw [h.pairData.circleSet_lower, h.pairData.circleSet_upper]
      exact (hdiff ⟨hzK, fun hm => absurd (hv hm) one_ne_zero⟩).imp Or.inl Or.inl)

/-- Every old region that meets the tip has points outside the half moon and the tip. -/
theorem exists_outside_pieces (h : IsFingerDisc D R φ O) {x : D.Surface}
    (hx : x ∉ PairData.old (D := D)) :
    ∃ y ∈ connectedComponentIn (PairData.old (D := D))ᶜ x,
      y ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper ∧
        y ∉ φ '' halfMoon ∪ φ '' fingerTip := by
  by_contra hcon
  push Not at hcon
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set C := connectedComponentIn (PairData.old (D := D))ᶜ x
  set K := φ '' closedBall (0 : ℂ) 2
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).isClosed
  have hupper : ∀ y ∈ K, y ∉ circleSet D.upper := fun y hy hu =>
    disjoint_left.1 h.avoids hy (Or.inl (Or.inl hu))
  have hCK : C ⊆ K := fun y hy => by
    by_cases hcirc : y ∈ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper
    · have hyO : y ∉ PairData.old (D := D) := connectedComponentIn_subset _ _ hy
      rw [h.pairData.circleSet_lower, h.pairData.circleSet_upper] at hcirc
      rcases hcirc with (e | e) | (e | e)
      · rw [show range h.pairData.a = φ '' sphere (-(1 / 2)) 1 from range_discCircle φ _] at e
        exact image_mono (ball_half_subset (by simp)).2.1 e
      · exact absurd (Or.inl e) hyO
      · rw [show range h.pairData.b = φ '' sphere (1 / 2) 1 from range_discCircle φ _] at e
        exact image_mono (ball_half_subset (by simp)).2.1 e
      · exact absurd (Or.inr e) hyO
    · exact (hcon y hy hcirc).elim (fun e => image_mono pieces_subset.1 e)
        fun e => image_mono pieces_subset.2.1 e
  have hopen : IsOpen C := (PairData.isClosed_old (D := D)).isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hxL : x ∉ circleSet D.lower := fun e => hx (Or.inl e)
  have hsub : connectedComponentIn (circleSet D.lower)ᶜ x ⊆ C := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
      (isClosed_closure (s := C)).isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (subset_closure hy))
      (fun y hy => ?_) ⟨x, mem_connectedComponentIn hxL, hxC⟩
    by_cases hyc : y ∈ closure C
    · have hyO : y ∈ (PairData.old (D := D))ᶜ := fun e =>
        e.elim (connectedComponentIn_subset _ _ hy) (hupper y (closure_minimal hCK hK hyc))
      have hyn : connectedComponentIn (PairData.old (D := D))ᶜ y ∈ 𝓝 y :=
        (PairData.isClosed_old (D := D)).isOpen_compl.connectedComponentIn.mem_nhds
          (mem_connectedComponentIn hyO)
      obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.1 hyc _ hyn
      refine Or.inl ?_
      rw [show C = connectedComponentIn (PairData.old (D := D))ᶜ y from
        (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hz).symm]
      exact mem_connectedComponentIn hyO
    · exact Or.inr hyc
  obtain ⟨m, hm, -⟩ := D.lower_component x hxL
  exact disjoint_left.1 h.avoids (hCK (hsub hm)) (Or.inl (Or.inr ⟨m, rfl⟩))

/-- **The finger model of a finger disc**, with its two empty bigons. -/
theorem exists_isFingerModel (h : IsFingerDisc D R φ O)
    (hj : φ (-(9 / 5)) ∈ connectedComponentIn
      (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ (D.w j))
    (heul : eulerMeasure (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' fingerTip).indicator 1) = 1 / 2) :
    ∃ x₀ y₀, h.pairData.IsFingerModel (φ '' halfMoon) (φ '' fingerTip) (φ '' lensSet) j x₀ y₀ ∧
      ∀ t : D.Generator, ∀ G ∈ ({φ '' halfMoon, φ '' fingerTip} : Set (Set D.Surface)),
        IsPolygonDomain (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) 1
          (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
          (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (G.indicator 1) := by
  have hF := h.isFinger hj
  obtain ⟨x, y, hinter, hne, hdir⟩ := h.exists_oriented_bigons hF
  obtain ⟨s1, s2, s3, -⟩ := pieces_subset
  have hinj := h.isDisc.injOn.mono h.subset
  have hl1 := (ball_half_subset (c := -(1 / 2)) (by simp)).2.2
  have hHoff : ∀ w ∈ halfMoon, φ w ∉
      circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper :=
    fun w hw => h.notMem_circles (Or.inl hw)
  have hLoff : ∀ w ∈ lensSet, φ w ∉
      circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper :=
    fun w hw => h.notMem_circles (Or.inr (Or.inl hw))
  have eH := h.eulerMeasure_piece hF (Or.inl rfl) hHoff fun p hp hab =>
    (h.pointMeasureAt_other hp hab).1 _ (Or.inl rfl)
  have eL := h.eulerMeasure_piece hF (Or.inr (Or.inr rfl)) hLoff fun p hp hab =>
    (h.pointMeasureAt_other hp hab).1 _ (Or.inr rfl)
  refine ⟨x, y, ⟨hF, hinter, hne, ?_, ?_, ?_, fun m hm => ?_, ?_,
    fun z hz _ => h.exists_outside_pieces hz,
    fun t => h.hasClass_piece hF (Or.inl rfl) eH t x y ((hdir t).1 _ (Or.inl rfl)),
    fun t => h.hasClass_piece hF (Or.inr (Or.inl rfl)) heul t x y ((hdir t).1 _ (Or.inr rfl)),
    fun t => h.hasClass_piece hF (Or.inr (Or.inr rfl)) eL t y x (hdir t).2⟩, ?_⟩
  · exact pieces_open.2.2.2.1.image φ (h.isDisc.contMDiffOn.continuousOn.mono (s1.trans h.subset))
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ (hl | hu)
    · exact h.notMem_lower_of_left
        (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw.1)) hl
    · exact disjoint_left.1 h.avoids (mem_image_of_mem φ (s1 hw)) (Or.inl (Or.inl hu))
  · exact ⟨0, ⟨by rw [mem_ball_iff_norm, zero_sub, norm_neg]; norm_num,
      by rw [mem_ball_iff_norm, zero_sub, norm_neg]; norm_num⟩, rfl⟩
  · exact disjoint_left.1 h.avoids (image_mono s3 hm) (Or.inl (Or.inr ⟨m, rfl⟩))
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ (hm | hm)
    · exact ((hinj.mem_image_iff s1 (s3 hw)).1 hm).2 (ball_subset_closedBall hw.2)
    · exact ((hinj.mem_image_iff s2 (s3 hw)).1 hm).2 (ball_subset_closedBall hw.1)
  · rintro t G (rfl | rfl)
    exacts [h.isEmptyPolygon_piece hF (Or.inl rfl) t x y ((hdir t).1 _ (Or.inl rfl)),
      h.isEmptyPolygon_piece hF (Or.inr rfl) t x y ((hdir t).1 _ (Or.inr rfl))]

end FloerAnalysis.BP.IsFingerDisc
