/-
The centre of the charts of maps near a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.EndCharts
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Readings

/-!
# Centres

Maps near a curve are read as differences from a centre: a map that is the curve away from the
punctures at the two ends, constant near each of them, smooth off east infinity and with the
boundary conditions of the curve.  Such maps exist as near the curve as wanted: near a crossing a
smooth cut-off scales the reading in a flat chart, which keeps both axes.  The reading of the curve
along a centre is then smooth up to the edges, real on them and decays exponentially at the ends.

## Main definitions

* `BorderedFloer.Strips.IsCentre`: centres.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_isCentre`: existence.
* `BorderedFloer.Strips.SourceCover.exists_nhds_fibreReading`: maps near the curve have small
  readings.
* `BorderedFloer.Strips.IsCentre.contDiffOn_reading`, `BorderedFloer.Strips.IsCentre.reading_real`,
  `BorderedFloer.Strips.IsCentre.exists_reading_bounds`: the reading of the curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

/-- The map `u₀` is a centre of the curve `u` for the cover `C`. -/
structure IsCentre (C : SourceCover H u v Pm Pp E r) (u₀ : X → H.Surface) : Prop where
  /-- It is continuous. -/
  continuous : Continuous u₀
  /-- It is smooth off east infinity. -/
  smooth : ∀ p ∉ E, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u₀ p
  /-- Exactly east infinity goes to the puncture. -/
  eq_puncture_iff : ∀ p, u₀ p = H.puncture ↔ p ∈ E
  /-- Near a puncture at the ends it is constant. -/
  eventually_const : ∀ q ∈ Pm ∪ Pp, ∀ᶠ p in 𝓝 q, u₀ p = u q
  /-- In the charts at east infinity it is the curve. -/
  eqOn_east : ∀ i, (C.nbhd i ∩ E).Nonempty → EqOn u₀ u (C.nbhd i)
  /-- It keeps the lower set. -/
  mem_alpha : ∀ p, u p ∈ H.alphaSet → u₀ p ∈ H.alphaSet
  /-- It keeps the upper set. -/
  mem_beta : ∀ p, u p ∈ H.betaSet → u₀ p ∈ H.betaSet

/-- A vector with one component has the length of the component. -/
theorem norm_scalarEquiv_symm (z : ℂ) : ‖scalarEquiv.symm z‖ = ‖z‖ := by
  simpa [norm_mul, norm_frame] using (norm_frame_mul 1 (scalarEquiv.symm z)).symm

/-- **Near maps have small readings.**  Over the charts away from east infinity the values of a
map near the curve stay in compact parts of the reading charts, where the reading of the curve
along it is small. -/
theorem SourceCover.exists_nhds_fibreReading (C : SourceCover H u v Pm Pp E r) (e : FlatSystem H)
    {η : ℝ} (hη : 0 < η) :
    ∃ (W : Set (H.Surface × H.Surface)) (K : Fin C.size → Set H.Surface), IsOpen W ∧
      (∀ a, (a, a) ∈ W) ∧ ∀ i, Disjoint (C.nbhd i) E → IsCompact (K i) ∧
        K i ⊆ (C.readingChart i).source ∧ ∀ (u₀ : X → H.Surface), ∀ p ∈ C.nbhd i,
          (u₀ p, u p) ∈ W → u p ∈ K i ∧ u₀ p ∈ K i ∧ (u₀ p, u p) ∈ e.domain ∧
            ‖C.readingChart i (u₀ p) - C.readingChart i (u p)‖ < η ∧
            ‖C.fibreReading e u₀ i p (u p)‖ < η := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : LocallyCompactSpace H.Surface := ChartedSpace.locallyCompactSpace ℂ H.Surface
  have key : ∀ i, ∃ (O : Set (H.Surface × H.Surface)) (K : Set H.Surface), IsOpen O ∧
      (∀ a, (a, a) ∈ O) ∧ (Disjoint (C.nbhd i) E → IsCompact K ∧
        K ⊆ (C.readingChart i).source ∧ ∀ (u₀ : X → H.Surface), ∀ p ∈ C.nbhd i,
          (u₀ p, u p) ∈ O → u p ∈ K ∧ u₀ p ∈ K ∧ (u₀ p, u p) ∈ e.domain ∧
            ‖C.readingChart i (u₀ p) - C.readingChart i (u p)‖ < η ∧
            ‖C.fibreReading e u₀ i p (u p)‖ < η) := fun i => by
    by_cases hi : Disjoint (C.nbhd i) E
    · obtain ⟨K₀, hK₀, hK₀b, hu⟩ := C.exists_readingCompact hi
      set b := C.readingChart i with hb
      have hflat : IsFlatChart H b := C.isFlatChart_readingChart hi
      obtain ⟨K, hK, hK₀K, hKb⟩ := exists_compact_between hK₀ b.open_source hK₀b
      set S : Set (H.Surface × H.Surface) := e.domain ∩ interior K ×ˢ b.source with hS
      have hSo : IsOpen S := e.isOpen_domain.inter (isOpen_interior.prod b.open_source)
      set F := fun w : H.Surface × H.Surface =>
        max ‖b w.1 - b w.2‖ ‖flatDifference e b w.1 w.2‖
      have hF : ContinuousOn F S := by
        refine ContinuousOn.sup ?_ ?_
        · exact ((b.continuousOn.comp continuous_fst.continuousOn
            fun w hw => hKb (interior_subset hw.2.1)).sub
            (b.continuousOn.comp continuous_snd.continuousOn fun w hw => hw.2.2)).norm
        · exact (((e.contMDiffOn_flatDifference hflat.smooth).continuousOn).mono
            fun w hw => ⟨hw.1, hKb (interior_subset hw.2.1), mem_univ _⟩).norm
      refine ⟨Prod.snd ⁻¹' K₀ᶜ ∪ S ∩ F ⁻¹' Iio η, K,
        (hK₀.isClosed.isOpen_compl.preimage continuous_snd).union
          (hF.isOpen_inter_preimage hSo isOpen_Iio), fun a => ?_,
        fun _ => ⟨hK, hKb, fun u₀ p hp h => ?_⟩⟩
      · by_cases ha : a ∈ K₀
        · exact .inr ⟨⟨e.diag_mem_domain fun h => hflat.puncture_notMem (h ▸ hK₀b ha),
            hK₀K ha, hK₀b ha⟩, by simp [F, e.flatDifference_self, hη]⟩
        · exact .inl ha
      · obtain ⟨⟨hd, hin, -⟩, hlt⟩ := h.resolve_left (not_not.2 (hu hp))
        refine ⟨interior_subset (hK₀K (hu hp)), interior_subset hin, hd,
          (le_max_left _ _).trans_lt hlt, ?_⟩
        rw [SourceCover.fibreReading, norm_scalarEquiv_symm, SourceCover.readingFactor, if_pos hi,
          norm_mul, norm_inv, norm_frame, inv_one, one_mul, ← hb]
        exact (le_max_right _ _).trans_lt hlt
    · exact ⟨univ, ∅, isOpen_univ, fun a => trivial, fun h => absurd h hi⟩
  choose O K hO hdiag hmain using key
  exact ⟨⋂ i, O i, K, isOpen_iInter_of_finite hO, fun a => mem_iInter.2 fun i => hdiag i a,
    fun i hi => ⟨(hmain i hi).1, (hmain i hi).2.1, fun u₀ p hp h =>
      (hmain i hi).2.2 u₀ p hp (mem_iInter.1 h i)⟩⟩

variable {V : Set H.Surface} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- A puncture at the ends goes to a crossing. -/
theorem IsSimpleCurve.mem_crossing (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ Pm ∪ Pp) : u q ∈ H.alphaSet ∧ u q ∈ H.betaSet := by
  rcases hq with hm | hp
  · have h1 := x.2.1 (h.asymptotic.1.2.subset (mem_image_of_mem u hm))
    exact ⟨h1.1.1, h1.2⟩
  · have h1 := y.2.1 (h.asymptotic.2.2.subset (mem_image_of_mem u hp))
    exact ⟨h1.1.1, h1.2⟩

/-- **Centres exist**, as near the curve as wanted, and equal to it except where both are in a
given neighbourhood `G` of the values at the punctures at the ends. -/
theorem IsSimpleCurve.exists_isCentre
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (C : SourceCover H u v Pm Pp E r) (hr : r < 1)
    {W : Set (H.Surface × H.Surface)} (hW : IsOpen W) (hdiag : ∀ a, (a, a) ∈ W)
    {G : Set H.Surface} (hG : IsOpen G) (hGx : ∀ q ∈ Pm ∪ Pp, u q ∈ G) :
    ∃ u₀ : X → H.Surface, IsCentre C u₀ ∧ (∀ p, (u₀ p, u p) ∈ W) ∧
      ∀ p, u₀ =ᶠ[𝓝 p] u ∨ u p ∈ G ∧ u₀ p ∈ G := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  -- the compact part of the chart at the puncture, which the crossings avoid
  set L : Set H.Surface := H.endChart.symm '' closedBall 0 r
  have hrt : closedBall (0 : ℂ) r ⊆ H.endChart.target :=
    H.endChart_spec.2.2.1 ▸ closedBall_subset_ball hr
  have hL : IsClosed L := ((isCompact_closedBall _ _).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono hrt)).isClosed
  -- the data at a puncture
  have hfin : (Pm ∪ Pp).Finite := h.punctures.1.subset subset_union_left
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have : LocallyCompactSpace X := inferInstance
  have key : ∀ q : ↥(Pm ∪ Pp), ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (N t : Set X)
      (f : C^∞⟮𝓡∂ 2, X; 𝓘(ℝ), ℝ⟯) (ρ : ℝ), IsFlatChart H b ∧ Disjoint b.source L ∧
      (∀ a ∈ b.source, a ∈ H.alphaSet ↔ (b a).im = 0) ∧
      (∀ a ∈ b.source, a ∈ H.betaSet ↔ (b a).re = 0) ∧
      b.symm 0 = u q ∧ ball 0 ρ ⊆ b.target ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ z' ∈ ball (0 : ℂ) ρ, (b.symm z, b.symm z') ∈ W) ∧
      IsOpen N ∧ q.1 ∈ t ∧ IsClosed t ∧ t ⊆ N ∧ N ⊆ U q ∧
      MapsTo u N (b.source ∩ b ⁻¹' ball 0 ρ) ∧
      (∀ᶠ p in 𝓝 q.1, f p = 1) ∧ (∀ p ∉ t, f p = 0) ∧ (∀ p, f p ∈ Icc (0 : ℝ) 1) ∧
      b.source ⊆ G := by
    rintro ⟨q, hq⟩
    obtain ⟨hα, hβ⟩ := h.mem_crossing hq
    have hnot : u q ∉ H.endChart.source := by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj
    have hqL : u q ∈ Lᶜ := by
      rintro ⟨z, hz, he⟩
      exact hnot (he ▸ H.endChart.map_target (hrt hz))
    obtain ⟨b, hqb, hbL, hb⟩ := exists_isFlatChart
      (fun e => hnot (by rw [e]; exact H.endChart_spec.1)) (hL.isOpen_compl.inter hG)
      ⟨hqL, hGx q hq⟩
    have hα' := hb.alpha.resolve_left (not_disjoint_iff.2 ⟨_, hqb, hα⟩)
    have hβ' := hb.beta.resolve_left (not_disjoint_iff.2 ⟨_, hqb, hβ⟩)
    have hb0 : b (u q) = 0 := Complex.ext ((hβ' _ hqb).1 hβ) ((hα' _ hqb).1 hα)
    have h0 : (0 : ℂ) ∈ b.target := hb0 ▸ b.map_source hqb
    obtain ⟨ρ, hρ, hρW⟩ : ∃ ρ > 0, ball ((0 : ℂ), (0 : ℂ)) ρ ⊆
        b.target ×ˢ b.target ∩ (fun z => (b.symm z.1, b.symm z.2)) ⁻¹' W :=
      Metric.isOpen_iff.1 ((b.continuousOn_symm.prodMap b.continuousOn_symm).isOpen_inter_preimage
        (b.open_target.prod b.open_target) hW) _ ⟨⟨h0, h0⟩, hdiag _⟩
    rw [← ball_prod_same] at hρW
    have hN : IsOpen (U q ∩ u ⁻¹' (b.source ∩ b ⁻¹' ball 0 ρ)) := (hU q).2.inter
      ((b.isOpen_inter_preimage isOpen_ball).preimage h.continuous.1)
    obtain ⟨t, ht, hqt, htN⟩ := exists_compact_subset hN
      (show q ∈ U q ∩ u ⁻¹' (b.source ∩ b ⁻¹' ball 0 ρ) from
        ⟨(hU q).1, hqb, by simp [hb0, hρ]⟩)
    obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡∂ 2)
      (n := (⊤ : ℕ∞)) (isClosed_singleton (x := q)) (t := t) (singleton_subset_iff.2 hqt)
    exact ⟨b, _, t, f, ρ, hb, disjoint_left.2 fun a ha => (hbL ha).1, hα', hβ',
      hb0 ▸ b.left_inv hqb,
      fun z hz => (hρW (mk_mem_prod hz (mem_ball_self hρ))).1.1,
      fun z hz z' hz' => (hρW (mk_mem_prod hz hz')).2, hN, interior_subset hqt, ht.isClosed, htN,
      inter_subset_left, fun p hp => hp.2, by simpa using hf1, hf0, hf, fun a ha => (hbL ha).2⟩
  choose b N t f ρ hb hbL hα hβ hb0 hball hpairs hN hqt htc htN hNU huN hf1 hf0 hf hbG using key
  have : Finite ↥(Pm ∪ Pp) := hfin
  have huniq : ∀ {q q' : ↥(Pm ∪ Pp)} {p : X}, p ∈ N q → p ∈ N q' → q = q' := fun {q q' p} hp hp' =>
    by_contra fun hne => disjoint_left.1 (hdisj q.2 q'.2 fun e => hne (Subtype.ext e))
      (hNU q hp) (hNU q' hp')
  set g := fun (q : ↥(Pm ∪ Pp)) (p : X) => (b q).symm ((1 - f q p) • b q (u p))
  set u₀ : X → H.Surface := fun p => if hp : ∃ q, p ∈ N q then g hp.choose p else u p
  have hu₀ : ∀ q, EqOn u₀ (g q) (N q) := fun q p hp => by
    have he : ∃ q, p ∈ N q := ⟨q, hp⟩
    simp only [u₀, dif_pos he, huniq he.choose_spec hp]
  have hball' : ∀ q p, p ∈ N q → (1 - f q p) • b q (u p) ∈ ball (0 : ℂ) (ρ q) := fun q p hp => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hf q p).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hf q p).1)).trans_lt
      (mem_ball_zero_iff.1 (huN q hp).2)
  have hgb : ∀ q p, p ∈ N q → g q p ∈ (b q).source ∧
      b q (g q p) = (1 - f q p) • b q (u p) := fun q p hp =>
    ⟨(b q).map_target (hball q (hball' q p hp)), (b q).right_inv (hball q (hball' q p hp))⟩
  have hoff : EqOn u₀ u (⋂ q, (t q)ᶜ) := fun p hp => by
    by_cases he : ∃ q, p ∈ N q
    · obtain ⟨q, hq⟩ := he
      simp [hu₀ q hq, g, hf0 q p (mem_iInter.1 hp q), (b q).left_inv (huN q hq).1]
    · exact dif_neg he
  have hT : IsOpen (⋂ q, (t q)ᶜ) := isOpen_iInter_of_finite fun q => (htc q).isOpen_compl
  have hcases : ∀ p, p ∈ (⋂ q, (t q)ᶜ) ∨ ∃ q, p ∈ N q := fun p =>
    or_iff_not_imp_left.2 fun hp => by
      simp only [mem_iInter, mem_compl_iff, not_forall, not_not] at hp
      exact hp.imp fun q hq => htN q hq
  have hnotE : ∀ q p, p ∈ N q → p ∉ E := fun q p hp hE =>
    (hb q).puncture_notMem ((h.eq_puncture_iff p).2 hE ▸ (huN q hp).1)
  refine ⟨u₀, ⟨?_, fun p hp => ?_, fun p => ?_, fun q hq => ?_, fun i hi p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩, fun p => ?_, fun p => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    rcases hcases p with hp | ⟨q, hq⟩
    · exact h.continuous.1.continuousAt.congr
        (eventuallyEq_of_mem (hT.mem_nhds hp) hoff).symm
    · refine ContinuousAt.congr ?_ (eventuallyEq_of_mem ((hN q).mem_nhds hq) (hu₀ q)).symm
      exact ContinuousAt.comp (g := (b q).symm)
        ((b q).symm.continuousAt (hball q (hball' q p hq)))
        ((continuousAt_const.sub (f q).contMDiff.continuous.continuousAt).smul
          (((b q).continuousAt (huN q hq).1).comp h.continuous.1.continuousAt))
  · rcases hcases p with hpT | ⟨q, hq⟩
    · refine (h.contMDiffAt_surface hJ ?_).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hT.mem_nhds hpT) hoff)
      rintro (hp' | hp')
      · exact mem_iInter.1 hpT ⟨p, hp'⟩ (hqt ⟨p, hp'⟩)
      · exact hp hp'
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (eventuallyEq_of_mem ((hN q).mem_nhds hq) (hu₀ q))
      by_cases hpq : p = q.1
      · refine (contMDiffAt_const (c := u q.1)).congr_of_eventuallyEq ?_
        rw [hpq]
        filter_upwards [hf1 q] with p' hp'
        simp [g, hp', hb0 q]
      · have hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u p := h.contMDiffAt_surface hJ fun hp' =>
          hp'.elim (fun hP => hpq (congrArg Subtype.val
            (huniq (q := ⟨p, hP⟩) (htN _ (hqt ⟨p, hP⟩)) hq))) hp
        exact (((hb q).smooth_symm.contMDiffAt ((b q).open_target.mem_nhds
          (hball q (hball' q p hq)))).comp p ((contMDiffAt_const.sub
            (f q).contMDiff.contMDiffAt).smul (((hb q).smooth.contMDiffAt
              ((b q).open_source.mem_nhds (huN q hq).1)).comp p hu)))
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rw [hoff hpT, h.eq_puncture_iff]
    · exact iff_of_false (fun he => (hb q).puncture_notMem
        (he ▸ hu₀ q hq ▸ (hgb q p hq).1)) (hnotE q p hq)
  · filter_upwards [(hN ⟨q, hq⟩).mem_nhds (htN _ (hqt ⟨q, hq⟩)), hf1 ⟨q, hq⟩] with p hp hp1
    simp [hu₀ _ hp, g, hp1, hb0]
  · refine hoff (mem_iInter.2 fun q hq => disjoint_left.1 (hbL q) (huN q (htN q hq)).1 ?_)
    obtain ⟨hs, hlt⟩ := C.image_east i hi hp
    exact ⟨_, mem_closedBall_zero_iff.2 (le_of_lt hlt), H.endChart.left_inv hs⟩
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rwa [hoff hpT]
    · rw [hu₀ q hq]
      exact (hα q _ (hgb q p hq).1).2 (by
        simp [(hgb q p hq).2, (hα q _ (huN q hq).1).1 hp])
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rwa [hoff hpT]
    · rw [hu₀ q hq]
      exact (hβ q _ (hgb q p hq).1).2 (by
        simp [(hgb q p hq).2, (hβ q _ (huN q hq).1).1 hp])
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rw [hoff hpT]
      exact hdiag _
    · rw [hu₀ q hq]
      simpa [g, (b q).left_inv (huN q hq).1] using
        hpairs q _ (hball' q p hq) _ (huN q hq).2
  · exact (hcases p).imp (fun hpT => eventuallyEq_of_mem (hT.mem_nhds hpT) hoff)
      fun ⟨q, hq⟩ => ⟨hbG q (huN q hq).1, hu₀ q hq ▸ hbG q (hgb q p hq).1⟩

namespace IsCentre

variable {C : SourceCover H u v Pm Pp E r} {u₀ : X → H.Surface} (hu₀ : IsCentre C u₀)
  {e : FlatSystem H} {i : Fin C.size}
include hu₀

/-- At east infinity the curve reads zero along a centre. -/
theorem reading_east (hi : ¬ Disjoint (C.nbhd i) E) {p : X} (hp : p ∈ C.nbhd i) :
    C.fibreReading e u₀ i p (u p) = 0 := by
  rw [← hu₀.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hi) hp]
  exact SourceCover.fibreReading_self i p

variable [BorderedRiemannSurface X]

/-- **Readings of smooth maps are smooth up to the edges** in the charts away from east
infinity. -/
theorem contDiffOn_reading_of {f : X → H.Surface} (hv : IsStripMap v Pm Pp)
    (hi : Disjoint (C.nbhd i) E) (hf : ∀ p ∈ (C.chart i).source, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f p)
    (hdom : ∀ p ∈ C.nbhd i, u₀ p ∈ (C.readingChart i).source ∧ (u₀ p, f p) ∈ e.domain) :
    ContDiffOn ℝ ∞
      (fun a => C.fibreReading e u₀ i ((C.chart i).invFun (toC a))
        (f ((C.chart i).invFun (toC a)))) (toC ⁻¹' (C.chart i).target) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set π := fun a => (C.chart i).invFun (toC a)
  have hπ : ∀ a ∈ toC ⁻¹' (C.chart i).target, π a ∈ (C.chart i).source := fun a ha =>
    (C.chart i).map_target' ha
  have hπn : ∀ a ∈ toC ⁻¹' (C.chart i).target, π a ∈ C.nbhd i := fun a ha =>
    ((C.source_eq i).subset (hπ a ha)).1
  have hπs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π (toC ⁻¹' (C.chart i).target) :=
    (contMDiffOn_stripChart_symm hv (C.chart i) (C.source_eq i ▸ disjoint_sdiff_left)).comp
      toC.contDiff.contMDiff.contMDiffOn fun a ha => ha
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun a => (u₀ (π a), f (π a))) (toC ⁻¹' (C.chart i).target) := fun a ha =>
    ((hu₀.smooth _ (disjoint_left.1 hi (hπn a ha))).comp_contMDiffWithinAt a (hπs a ha)).prodMk
      ((hf _ (hπ a ha)).comp_contMDiffWithinAt a (hπs a ha))
  have hd := contMDiffOn_iff_contDiffOn.1
    ((e.contMDiffOn_flatDifference (C.isFlatChart_readingChart hi).smooth).comp hpair
      fun a ha => ⟨(hdom _ (hπn a ha)).2, (hdom _ (hπn a ha)).1, mem_univ _⟩)
  have hfr : ContDiff ℝ ∞ fun a : ℝ × ℝ => (frame a.1)⁻¹ :=
    (contDiff_frame.comp contDiff_fst).inv fun a => frame_ne_zero _
  refine (scalarEquiv.symm.contDiff.comp_contDiffOn (hfr.contDiffOn.mul hd)).congr
    fun a ha => ?_
  simp only [SourceCover.fibreReading, SourceCover.readingFactor, if_pos hi,
    Function.comp_apply, π, (C.chart i).right_inv' ha]
  simp [Complex.equivRealProdCLM_symm_apply]

variable (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
  (hnear : Disjoint (C.nbhd i) E → ∀ p ∈ C.nbhd i,
    u₀ p ∈ (C.readingChart i).source ∧ (u₀ p, u p) ∈ e.domain)
include h hnear

/-- **The reading of the curve is smooth up to the edges.** -/
theorem contDiffOn_reading
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ContDiffOn ℝ ∞
      (fun a => C.fibreReading e u₀ i ((C.chart i).invFun (toC a))
        (u ((C.chart i).invFun (toC a)))) (toC ⁻¹' (C.chart i).target) := by
  by_cases hi : Disjoint (C.nbhd i) E
  · refine hu₀.contDiffOn_reading_of h.isStripMap hi (fun p hp => h.contMDiffAt_surface hJ ?_)
      (hnear hi)
    exact fun hp' => hp'.elim ((C.source_eq i).subset hp).2
      (disjoint_left.1 hi ((C.source_eq i).subset hp).1)
  · exact (contDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun a ha =>
      hu₀.reading_east hi ((C.source_eq i).subset ((C.chart i).map_target' ha)).1

omit [BorderedRiemannSurface X] in
/-- **On the edges it is real.** -/
theorem reading_real {p : X} (hp : p ∈ (C.chart i).source) (hb : p ∈ (𝓡∂ 2).boundary X) :
    C.fibreReading e u₀ i p (u p) ∈ CR.realSubspace 1 := by
  obtain ⟨hpn, hpe⟩ := (C.source_eq i).subset hp
  by_cases hi : Disjoint (C.nbhd i) E
  · refine SourceCover.fibreReading_real hb hp (hnear hi p hpn).1 (hnear hi p hpn).2 ?_
    rcases h.boundary p ⟨hb, fun h' => h'.elim hpe (disjoint_left.1 hi hpn)⟩ with h1 | h1
    · exact .inl ⟨h1.1, hu₀.mem_alpha p h1.2, h1.2⟩
    · exact .inr ⟨h1.1, hu₀.mem_beta p h1.2, h1.2⟩
  · rw [hu₀.reading_east hi hpn]
    exact Submodule.zero_mem _

omit hnear h [BorderedRiemannSurface X] in
/-- **At an end** the centre is static, and a map with the value of the curve there whose reading
in the chart decays exponentially reads so along the centre, with its differential within the
strip. -/
theorem exists_reading_bounds_of {f : X → H.Surface} {q : X} (hi : Disjoint (C.nbhd i) E)
    (hq : q ∈ Pm ∪ Pp) (hqi : q ∈ C.nbhd i) (hfq : f q = u q) (hf : ContinuousAt f q)
    (hb0 : C.readingChart i (u q) = 0) {ε : ℝ}
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ (C.chart i).target ∧ (C.chart i).invFun w ∈ N)
    (hbounds : let g := fun a : ℝ × ℝ => C.readingChart i (f ((C.chart i).invFun (toC a)))
      ∃ R : ℝ, ∃ δ > 0, ∃ D : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
        f ((C.chart i).invFun (toC a)) ∈ (C.readingChart i).source ∧
          DifferentiableWithinAt ℝ g HeegaardFloer.strip a ∧
          ‖g a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
          ‖fderivWithin ℝ g HeegaardFloer.strip a‖ ≤ D * Real.exp (-δ * |a.2|)) :
    let π := fun a : ℝ × ℝ => (C.chart i).invFun (toC a)
    let ξ := fun a => C.fibreReading e u₀ i (π a) (f (π a))
    ∃ R : ℝ, ∃ δ > 0, ∃ D : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
      toC a ∈ (C.chart i).target ∧ u₀ (π a) = u q ∧ ‖ξ a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ ξ HeegaardFloer.strip a‖ ≤ D * Real.exp (-δ * |a.2|) := by
  intro π ξ
  set b := C.readingChart i with hb
  have hflat : IsFlatChart H b := C.isFlatChart_readingChart hi
  have hqb : u q ∈ b.source := C.mapsTo_readingChart i hqi
  obtain ⟨R₁, δ, hδ, D, hD⟩ := hbounds
  set g := fun a : ℝ × ℝ => b (f (π a))
  set G : ℂ → ℂ := fun z => flatDifference e b (u q) (b.symm z)
  -- the difference from the crossing in the chart
  set O : Set ℂ := b.target ∩ b.symm ⁻¹' {z | (u q, z) ∈ e.domain}
  have hO : IsOpen O := b.isOpen_inter_preimage_symm
    (e.isOpen_domain.preimage (continuous_const.prodMk continuous_id))
  have hGs : ContDiffOn ℝ ∞ G O := contMDiffOn_iff_contDiffOn.1
    ((e.contMDiffOn_flatDifference hflat.smooth).comp
      (contMDiffOn_const.prodMk (hflat.smooth_symm.mono inter_subset_left))
      fun z hz => ⟨hz.2, hqb, mem_univ _⟩)
  have h0O : (0 : ℂ) ∈ O := ⟨hb0 ▸ b.map_source hqb, by
    show (u q, b.symm 0) ∈ e.domain
    rw [← hb0, b.left_inv hqb]
    exact e.diag_mem_domain fun e' => hflat.puncture_notMem (e' ▸ hqb)⟩
  have hG0 : G 0 = 0 := by
    simp only [G, ← hb0, b.left_inv hqb, e.flatDifference_self]
  obtain ⟨σ, hσ, hσO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds h0O)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) σ).exists_bound_of_continuousOn
    ((hGs.continuousOn_fderiv_of_isOpen hO (by simp)).mono hσO)
  have hGd : ∀ z ∈ closedBall (0 : ℂ) σ, DifferentiableAt ℝ G z := fun z hz =>
    (hGs.contDiffAt (hO.mem_nhds (hσO hz))).differentiableAt (by simp)
  have hGb : ∀ z ∈ closedBall (0 : ℂ) σ, ‖G z‖ ≤ M * ‖z‖ := fun z hz => by
    simpa [hG0] using (convex_closedBall (0 : ℂ) σ).norm_image_sub_le_of_norm_fderiv_le hGd hM
      (mem_closedBall_self hσ.le) hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hσ.le))
  -- the inverse of the frame
  set w := fun s : ℝ => (frame s)⁻¹
  have hw : ContDiff ℝ ∞ w := contDiff_frame.inv frame_ne_zero
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨R₂, hR₂⟩ := hhigh _ (inter_mem (hu₀.eventually_const q hq)
    (hf.preimage_mem_nhds
      ((b.continuousAt (hfq ▸ hqb)).preimage_mem_nhds (closedBall_mem_nhds _ hσ))))
  set S : ℂ →L[ℝ] (Fin 1 → ℂ) := scalarEquiv.symm.toContinuousLinearMap
  refine ⟨max R₁ R₂, δ, hδ, max (M * D) (‖S‖ * ((M + M' * M) * D)), fun a ha haR => ?_⟩
  have hhi : ∀ a ∈ HeegaardFloer.strip, max R₁ R₂ < ε * a.2 → toC a ∈ (C.chart i).target ∧
      u₀ (π a) = u q ∧ g a ∈ closedBall (0 : ℂ) σ ∧
        ξ a = S (w a.1 * G (g a)) := fun a ha haR => by
    obtain ⟨hT, hc0, hgσ⟩ := hR₂ (toC a)
      (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using ha.1)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using (le_max_right _ _).trans_lt haR)
    have hc0 : u₀ (π a) = u q := hc0
    have hgσ : g a ∈ closedBall (0 : ℂ) σ := by rw [← hb0, ← hfq]; exact hgσ
    refine ⟨hT, hc0, hgσ, ?_⟩
    have hbs : f (π a) ∈ b.source := (hD a ha ((le_max_left _ _).trans_lt haR)).1
    have hπ : (C.chart i).toFun (π a) = toC a := (C.chart i).right_inv' hT
    simp only [ξ, SourceCover.fibreReading, SourceCover.readingFactor, if_pos hi, G, g, w, S, ← hb]
    rw [hπ, hc0, b.left_inv hbs]
    simp [Complex.equivRealProdCLM_symm_apply]
  obtain ⟨hT, hc0, hgσ, hξ⟩ := hhi a ha haR
  obtain ⟨-, -, hg, hdg⟩ := hD a ha ((le_max_left _ _).trans_lt haR)
  refine ⟨hT, hc0, ?_, ?_⟩
  · rw [hξ, ContinuousLinearEquiv.coe_coe, norm_scalarEquiv_symm, norm_mul, norm_inv, norm_frame,
      inv_one, one_mul]
    refine ((hGb _ hgσ).trans (mul_le_mul_of_nonneg_left hg hM0)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hu : UniqueDiffWithinAt ℝ HeegaardFloer.strip a :=
      (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ a ha
    have hev : ξ =ᶠ[𝓝[HeegaardFloer.strip] a] fun a => S (w a.1 * G (g a)) := by
      filter_upwards [inter_mem_nhdsWithin HeegaardFloer.strip
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
          {a' : ℝ × ℝ | max R₁ R₂ < ε * a'.2} ∈ 𝓝 a)] with a' ha'
      exact (hhi a' ha'.1 ha'.2).2.2.2
    have hgd : DifferentiableWithinAt ℝ g HeegaardFloer.strip a :=
      (hD a ha ((le_max_left _ _).trans_lt haR)).2.1
    have hw' := ((hw.differentiable (by simp) a.1).hasFDerivAt.comp a
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := a))).hasFDerivWithinAt
        (s := HeegaardFloer.strip)
    have hG' := (hGd _ hgσ).hasFDerivAt.comp_hasFDerivWithinAt a hgd.hasFDerivWithinAt
    have hder := (hw'.fun_mul hG').fderivWithin hu
    have hbound : ‖fderivWithin ℝ (fun a => w a.1 * G (g a)) HeegaardFloer.strip a‖ ≤
        (M + M' * M) * D * Real.exp (-δ * |a.2|) := by
      rw [show fderivWithin ℝ (fun a => w a.1 * G (g a)) HeegaardFloer.strip a = _ from hder]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 : ‖w a.1‖ = 1 := by simp [w, norm_frame]
      have h2 : ‖(fderiv ℝ G (g a)).comp (fderivWithin ℝ g HeegaardFloer.strip a)‖ ≤
          M * (D * Real.exp (-δ * |a.2|)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hM _ hgσ) hdg (norm_nonneg _) hM0)
      have h3 : ‖(fderiv ℝ w a.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ M' :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _))).trans
          (by simpa using hM' a.1 ha.1)
      have h4 : ‖G (g a)‖ ≤ M * (D * Real.exp (-δ * |a.2|)) :=
        (hGb _ hgσ).trans (mul_le_mul_of_nonneg_left hg hM0)
      have h5 := mul_le_mul h4 h3 (norm_nonneg _) ((norm_nonneg _).trans h4)
      simp only [Function.comp_apply, h1, one_mul] at *
      nlinarith
    have hd : DifferentiableWithinAt ℝ (fun a => w a.1 * G (g a)) HeegaardFloer.strip a :=
      (hw'.fun_mul hG').differentiableWithinAt
    rw [hev.fderivWithin_eq_of_mem ha,
      show (fun a => S (w a.1 * G (g a))) = S ∘ fun a => w a.1 * G (g a) from rfl,
      (S.hasFDerivAt.comp_hasFDerivWithinAt a hd.hasFDerivWithinAt).fderivWithin hu]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

omit hnear in
/-- The bounds for the curve itself. -/
theorem exists_reading_bounds
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {q : X}
    (hq : q ∈ Pm ∪ Pp) (hqi : q ∈ C.nbhd i) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ (C.chart i).target ∧ (C.chart i).invFun w ∈ N) :
    let π := fun a : ℝ × ℝ => (C.chart i).invFun (toC a)
    let ξ := fun a => C.fibreReading e u₀ i (π a) (u (π a))
    ∃ R : ℝ, ∃ δ > 0, ∃ D : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
      toC a ∈ (C.chart i).target ∧ u₀ (π a) = u q ∧ ‖ξ a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ ξ HeegaardFloer.strip a‖ ≤ D * Real.exp (-δ * |a.2|) := by
  intro π ξ
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hi : Disjoint (C.nbhd i) E := disjoint_left.2 fun p hp hpE => by
    obtain rfl : p = q := C.puncture_single i ⟨.inr hpE, hp⟩ ⟨.inl hq, hqi⟩
    exact disjoint_left.1 h.punctures.2.2.2 hq hpE
  set b := C.readingChart i with hb
  have hflat : IsFlatChart H b := C.isFlatChart_readingChart hi
  have hc : Disjoint (C.chart i).source (Pm ∪ Pp) := C.source_eq i ▸ disjoint_sdiff_left
  obtain ⟨hb0, ⟨R₁, δ, hδ, D, hD⟩, -⟩ := h.exists_reading_bounds hJ hq (C.chart i) hc
    (C.coord_eq i ⟨q, hqi, h.isStripMap.subset_boundary hq⟩) hε hhigh hflat
    (C.mapsTo_readingChart i hqi)
  obtain ⟨hs, -⟩ := h.reading_equation hJ (C.chart i) hc
    (b.mem_maximalAtlas_of_contMDiffOn hflat.smooth hflat.smooth_symm)
  refine hu₀.exists_reading_bounds_of hi hq hqi rfl h.continuous.1.continuousAt hb0 hhigh
    ⟨R₁, δ, hδ, D, fun a ha haR => ⟨(hD a ha haR).2.1, ?_, (hD a ha haR).2.2⟩⟩
  have hmem : ∀ a' ∈ HeegaardFloer.strip, R₁ < ε * a'.2 →
      toC a' ∈ (C.chart i).target ∧ π a' ∉ E ∧ u (π a') ∈ b.source := fun a' h1 h2 => by
    obtain ⟨h3, h4, -⟩ := hD a' h1 h2
    exact ⟨h3, disjoint_left.1 hi ((C.source_eq i).subset ((C.chart i).map_target' h3)).1, h4⟩
  refine ((hs a (hmem a ha haR)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem_nhdsWithin _
    ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
      {a' : ℝ × ℝ | R₁ < ε * a'.2} ∈ 𝓝 a)) fun a' ha' => hmem a' ha'.1 ha'.2

end IsCentre

end BorderedFloer.Strips
