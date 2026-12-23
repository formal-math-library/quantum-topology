/-
Two fingers turn a round pair into a belt pair.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.ArcSubstitute
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltPair
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltBigon
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersArcs
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersDrag
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersMove

/-!
# From a round pair to a belt pair

An ambient isotopy that fixes all marked points, all old upper circles and the lower circle of a
round pair gives its upper circle two fingers, which end near further points on its two sides.  Then
the pair is a belt pair.

## Main definitions

* `ComparisonTheorems.HatHomology.marks`: the marked points.

## Main results

* `ComparisonTheorems.HatHomology.exists_isFingered`: the two fingers.
* `ComparisonTheorems.HatHomology.exists_isBeltPair`: the belt pair.
-/

open Set Metric Topology Filter Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy

variable {D : PointedDiagram} {Z : Set D.Surface} {P : PairData D} {φ : ℂ → D.Surface}

/-- The marked points of a round pair: the basepoints and the further points. -/
abbrev marks (P : PairData D) (Z : Set D.Surface) : Set D.Surface :=
  insert P.p (range D.w ∪ Z)

namespace IsRoundPair

/-- The ring of a round pair holds only two marked points. -/
theorem eq_or_eq_of_mem_marks (h : IsRoundPair Z P φ) {v : ℂ} (hv : v ∈ ball (0 : ℂ) 2 \ {0})
    (hm : φ v ∈ marks P Z) : v = 1 ∨ v = -1 := by
  obtain ⟨-, -, -, -, hZ, hw⟩ := h.mem_iff hv
  rcases hm with hm | ⟨m, hm⟩ | hm
  · rw [h.p_eq] at hm
    exact Or.inl (h.isRing.injOn ⟨ball_subset_closedBall hv.1, hv.2⟩ (by simp) hm)
  · exact Or.inr (hw m hm.symm)
  · exact absurd hm hZ

/-- A point of a finger's goal. -/
theorem exists_goal {q z : D.Surface} {Q : Set ℂ} {M : Set D.Surface} (hM : M.Finite)
    (hQ : IsClosed (φ '' Q)) (hz : z ∈ (upperSide P q \ φ '' Q) \ circleSet D.lower) :
    ∃ g ∈ connectedComponentIn ((upperSide P q \ φ '' Q) \ circleSet D.lower) z,
      g ∈ (upperSide P q \ φ '' Q) \ M ∧ g ∉ circleSet D.lower := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hF : IsOpen (range P.b ∪ ⋃ i, range (D.upper i))ᶜ :=
    (P.isClosed_range.2.union (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)
      ).isOpen_compl
  have hl : IsClosed (circleSet D.lower) :=
    isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1
  have ho : IsOpen (connectedComponentIn ((upperSide P q \ φ '' Q) \ circleSet D.lower) z) :=
    ((hF.connectedComponentIn.sdiff hQ).sdiff hl).connectedComponentIn
  obtain ⟨g, hg, hgM⟩ := (dense_compl_of_finite 𝓘(ℝ, ℂ) hM).inter_open_nonempty _ ho
    ⟨z, mem_connectedComponentIn hz⟩
  have hg' := connectedComponentIn_subset _ _ hg
  exact ⟨g, hg, ⟨hg'.1, hgM⟩, hg'.2⟩

end IsRoundPair

/-- **The two fingers of a round pair.**  They end near points of `Z` on the two sides of the upper
circle. -/
theorem exists_isFingered (h : IsRoundPair Z P φ) (hZ : Z.Finite)
    (hZl : ∀ z ∈ Z, z ∉ circleSet D.lower) :
    ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) (leftPlace P φ (marks P Z) ∪ rightPlace P φ (marks P Z))ᶜ)
      (P' : PairData D), IsFingered P P' φ (marks P Z) (A.map 1).toHomeomorph ∧
      (∃ z ∈ Z, z ∈ upperSide P (φ 1) ∧ A.map 1 (P.b (-1)) ∈ connectedComponentIn
        ((upperSide P (φ 1) \ φ '' (closedBall (1 / 2) 1 \ ball (-(1 / 2)) 1)) \
          circleSet D.lower) z) ∧
      ∃ z ∈ Z, z ∈ upperSide P (φ (-1)) ∧ A.map 1 (P.b 1) ∈ connectedComponentIn
        ((upperSide P (φ (-1)) \ φ '' (closedBall (-(1 / 2)) 1 \ ball (1 / 2) 1)) \
          circleSet D.lower) z := by
  have hM : (marks P Z).Finite := ((finite_range D.w).union hZ).insert _
  have hMφ := fun v (hv : v ∈ ball (0 : ℂ) 2 \ {0}) hm => h.eq_or_eq_of_mem_marks hv hm
  obtain ⟨⟨hVo, hVc⟩, hWo, hWc⟩ := h.isPreconnected_places hM hMφ
  have hVW := h.disjoint_places (marks P Z)
  have hring : ball (0 : ℂ) 2 \ {0} ⊆ closedBall 0 2 \ {0} :=
    sdiff_subset_sdiff_left ball_subset_closedBall
  -- the goals of the fingers
  have hgoal : ∀ {ε : ℂ} {Q : Set ℂ}, (ε = 1 ∨ ε = -1) → IsCompact Q → Q ⊆ ball (0 : ℂ) 2 \ {0} →
      ∃ z ∈ Z, z ∈ upperSide P (φ ε) ∧ ∃ g ∈ connectedComponentIn
        ((upperSide P (φ ε) \ φ '' Q) \ circleSet D.lower) z,
          g ∈ (upperSide P (φ ε) \ φ '' Q) \ marks P Z ∧ g ∉ circleSet D.lower := by
    intro ε Q hε hQ hQφ
    obtain ⟨z, hz, hzε⟩ := h.exists_mem ε hε
    refine ⟨z, hz, hzε, IsRoundPair.exists_goal hM (hQ.image_of_continuousOn
      (h.isRing.continuousOn.mono (hQφ.trans hring))).isClosed ⟨⟨hzε, ?_⟩, hZl z hz⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact (h.mem_iff (hQφ hv)).2.2.2.2.1 hz
  obtain ⟨z₁, hz₁, hz₁', g₁, hg₁, hg₁V, hg₁l⟩ := hgoal (Or.inl rfl)
    IsFingerDisc.closed_pieces.1.2 closed_pieces_subset.1
  obtain ⟨z₂, hz₂, hz₂', g₂, hg₂, hg₂W, hg₂l⟩ := hgoal (Or.inr rfl)
    IsFingerDisc.closed_pieces.1.1 closed_pieces_subset.2
  -- the fingers
  have hends : (1 / 2 + ((-1 : Circle) : ℂ)) ∈ leftBox ∧
      (1 / 2 + ((1 : Circle) : ℂ)) ∈ rightBox := by
    norm_num [leftBox, rightBox, Complex.mem_reProdIm]
  obtain ⟨A, hA₁, hA₂, hAt⟩ := exists_two_fingers D.lower_isSmoothEmbedding P.b_isSmoothEmbedding
    (fun i => disjoint_left.2 fun x hx ⟨u, hu⟩ => (h.mem_iff (h.b_apply u).2.2).2.2.1
      (mem_iUnion.2 ⟨i, (h.b_apply u).1 ▸ hu ▸ hx⟩)) hVo hWo hVc hWc hVW
    (x := P.b (-1)) (y := P.b 1) (Or.inr ⟨_, hends.1, (h.b_apply (-1)).1.symm⟩)
    (Or.inr ⟨_, hends.2, (h.b_apply 1).1.symm⟩) (Or.inl hg₁V) (Or.inl hg₂W)
    (fun i hi => hg₁l (mem_iUnion.2 ⟨i, hi⟩)) fun i hi => hg₂l (mem_iUnion.2 ⟨i, hi⟩)
  have hfix : ∀ x, (x ∈ marks P Z ∨ (x ∈ ⋃ i, range (D.upper i)) ∨ x ∈ range P.a) →
      A.map 1 x = x := fun x hx => A.map_eq_self 1 x (h.notMem_places hMφ hx)
  have hat : ∀ s t, P.a s = (A.map 1 ∘ P.b) t →
      (conj (velocity P.a s) * velocity (A.map 1 ∘ P.b) t).im ≠ 0 := by
    intro s t hst
    have hst' : P.a s = P.b t :=
      (A.map 1).injective ((hfix _ (Or.inr (Or.inr ⟨s, rfl⟩))).trans hst)
    obtain ⟨h1, h2, h3⟩ := h.b_apply t
    have ht : |(t : ℂ).re| < 7 / 8 := by
      have h4 := mem_discs_iff.1.2.2.1 h2
      have h5 := mem_discs_iff.2.2.2.1 ((h.mem_iff h3).1.1 ⟨s, hst'.trans h1⟩)
      have h6 : (1 / 2 + t : ℂ).re = 0 := by nlinarith
      norm_num at h6
      rw [show (t : ℂ).re = -(1 / 2) by linarith]
      norm_num [abs_lt]
    have hev : ∀ᶠ u : Circle in 𝓝 t, (A.map 1 ∘ P.b) u = P.b u := by
      filter_upwards [(Complex.continuous_re.comp
        continuous_subtype_val).abs.continuousAt.eventually (gt_mem_nhds ht)] with u hu
      exact A.map_eq_self 1 _ (h.b_notMem_places hu)
    rw [BorderedFloer.velocity_congr_of_eventuallyEq hev]
    exact P.transverse s t hst'
  obtain ⟨P', ha, hb, hp⟩ := exists_movedPair P (A.map 1) (isDiagramFamily_upper D) D.crosses
    (fun j => (EqOn.image_eq_self fun x hx => hfix x (Or.inr (Or.inl (mem_iUnion.2 ⟨j, hx⟩)))).symm)
    (hfix _ (Or.inl (Or.inl rfl)))
    (fun m => hfix _ (Or.inl (Or.inr (Or.inl ⟨m, rfl⟩)))) P.a_disjoint_upper hat hAt
  refine ⟨A, P', ⟨ha, hb, hp, fun x hx => A.map_eq_self 1 x hx,
    fun x hx => map_mem_of_mem hVo hWo hVW A hx 1, fun x hx => ?_⟩,
    ⟨z₁, hz₁, hz₁', hA₁ ▸ hg₁⟩, z₂, hz₂, hz₂', hA₂ ▸ hg₂⟩
  exact map_mem_of_mem hWo hVo hVW.symm (A.restrict (by rw [union_comm])) hx 1

/-- **The belt pair.**  An isotopy that moves only points of the two places turns a round pair into
a belt pair. -/
theorem exists_isBeltPair (h : IsRoundPair Z P φ) (hZ : Z.Finite)
    (hZl : ∀ z ∈ Z, z ∉ circleSet D.lower) {W : Set D.Surface} (hW : φ (-1) ∈ W) :
    ∃ (A : AmbientIsotopy 𝓘(ℝ, ℂ) (leftPlace P φ (marks P Z) ∪ rightPlace P φ (marks P Z))ᶜ)
      (P' : PairData D), P'.a = P.a ∧ P'.b = A.map 1 ∘ P.b ∧ P'.p = P.p ∧ IsBeltPair P' Z W := by
  have hM := fun v (hv : v ∈ ball (0 : ℂ) 2 \ {0}) hm => h.eq_or_eq_of_mem_marks hv hm
  have hZM : Z ⊆ marks P Z := fun z hz => Or.inr (Or.inr hz)
  have h1M : φ 1 ∈ marks P Z := Or.inl h.p_eq.symm
  have h2M : φ (-1) ∈ marks P Z := Or.inr (Or.inl h.mem_range_w)
  obtain ⟨A, P', hf, ⟨z₁, hz₁, hz₁', hg₁⟩, z₂, hz₂, hz₂', hg₂⟩ := exists_isFingered h hZ hZl
  refine ⟨A, P', hf.a_eq, hf.b_eq, hf.p_eq, ⟨fun z hz hn => ?_, fun x hx => ?_,
    fun s t hst hs ht σ hσ => hf.sides h hM hZM h1M h2M hz₁ hz₂ hz₁' hz₂' hg₁ hg₂ hst hs ht hσ,
    h.exists_bigon (A.map 1).continuous (A.map 1).injective hf.a_eq hf.b_eq hf.p_eq fun q hq =>
      A.map_eq_self 1 q (h.notMem_places hM ?_)⟩⟩
  · refine hn.elim (fun hn => ?_) (IsFingered.apply_mem h hf hM (hZM hz)).2
    rw [hf.a_eq, h.a_eq, range_discCircle] at hn
    obtain ⟨v, hv, rfl⟩ := hn
    exact (h.mem_iff (sphere_subset_ring (by simp) hv)).2.2.2.2.1 hz
  · obtain ⟨c, hc, h0, h2⟩ := hf.quarters h hx
    obtain ⟨j, hj⟩ := h.mem_range_w
    exact ⟨c, j, hj ▸ hW, hc, by rwa [hf.p_eq, h.p_eq], by rwa [hj]⟩
  · rcases hq with hq | ((hq | hq) | hq) | hq
    exacts [Or.inl (Or.inl hq), Or.inr (Or.inr hq), Or.inr (Or.inl hq), Or.inl (Or.inr (Or.inl hq)),
      Or.inl (Or.inr (Or.inr hq))]

end ComparisonTheorems.HatHomology
