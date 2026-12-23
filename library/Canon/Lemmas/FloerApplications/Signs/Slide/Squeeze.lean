/-
An arc of the chart of a handleslide cleared of the lower circles.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.HS.SlideCore
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.Manifold.RadialPush

/-!
# Circles squeezed off an arc

A compact set in the interior of a convex body is carried into any open set that meets the
interior by a family of diffeomorphisms supported in the body.  Read through a disc, this moves
every closed set with dense complement off a segment of the disc by an isotopy of the surface
that is supported next to the segment.  In the chart of a handleslide the lower circles so leave
the arc between the old and the kept circle; a witness off the arc stays one.

## Main results

* `FarFloer.Signs.exists_supportedFamily_mapsTo`: squeezes into an open set.
* `FarFloer.Signs.exists_ambientIsotopy_off_segment`: a closed set moved off a segment in a disc.
* `FarFloer.Signs.exists_circles_off_segment`: circles moved off a segment in a disc.
* `FarFloer.Signs.exists_lower_off_slideArc`: lower circles off the arc of a slide.
-/

open Set Function Metric Filter Topology
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A squeeze in a convex body**: a compact part of the interior goes into any open set that
meets the interior. -/
theorem exists_supportedFamily_mapsTo {Q R G : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    (hR : IsCompact R) (hRQ : R ⊆ interior Q) (hG : IsOpen G) {z : E} (hzQ : z ∈ interior Q)
    (hzG : z ∈ G) :
    ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily (interior Q) Θ ∧ MapsTo (Θ 1) R G := by
  set e : E ≃ₜ E := Homeomorph.addRight z
  set Q₀ : Set E := e ⁻¹' Q with hQ₀
  have hint : interior Q₀ = e ⁻¹' interior Q := (e.preimage_interior Q).symm
  have h0 : (0 : E) ∈ interior Q₀ := by
    rw [hint]
    simpa [e] using hzQ
  have hQ₀c : IsCompact Q₀ := e.isCompact_preimage.2 hQc
  have hQ₀v : Convex ℝ Q₀ := hQv.translate_preimage_left z
  -- a neighbourhood of the new origin that goes into `G`, in terms of the gauge
  obtain ⟨r, hr, hrQ⟩ := nhds_basis_closedBall.mem_iff.1
    ((hG.preimage e.continuous).mem_nhds (show (0 : E) ∈ e ⁻¹' G by simpa [e] using hzG))
  obtain ⟨C, hC⟩ := hQ₀c.isBounded.subset_closedBall (0 : E)
  set C' := max C 1
  have hC' : Q₀ ⊆ closedBall 0 C' := hC.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hC'0 : 0 < C' := lt_max_of_lt_right one_pos
  have habs : Absorbent ℝ Q₀ :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h0)
  obtain ⟨T, hT, hTP⟩ := Manifold.exists_supportedFamily_radialPush hQ₀c hQ₀v h0
    (N := (e ⁻¹' R)ᶜ) (P := Q₀ \ closedBall 0 r)
    (e.isCompact_preimage.2 hR).isClosed.isOpen_compl
    (fun y hy hyR => hy.2 (hint ▸ show y ∈ e ⁻¹' interior Q from hRQ hyR))
    sdiff_subset le_rfl zero_lt_one (c := r / C') (div_pos hr hC'0) fun y hy => by
      refine le_trans ?_ (le_gauge_of_subset_closedBall habs hC'0.le hC' (x := y))
      gcongr
      exact (not_le.1 fun h => hy.2 (mem_closedBall_zero_iff.2 h)).le
  have hT' := hT.mono inter_subset_left
  obtain ⟨T', hT's, hinv⟩ := hT'.exists_inverse
  -- the family in the old coordinates
  have hsm : ∀ {F : ℝ → E → E}, ContDiff ℝ ∞ (uncurry F) →
      ContDiff ℝ ∞ (uncurry fun t x => F t (x - z) + z) := fun hF =>
    (hF.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add contDiff_const
  obtain ⟨K₀, hK₀, hK₀s, hid⟩ := hT's.2.2.2
  refine ⟨fun t x => T' t (x - z) + z, ⟨hsm hT's.1, fun x => by simp [hT's.2.1],
    ⟨fun t x => T t (x - z) + z, hsm hT'.1, fun t x => ⟨by simp [(hinv t _).2],
      by simp [(hinv t _).1]⟩⟩, e '' K₀, hK₀.image e.continuous, ?_, fun t x hx => ?_⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hint.subset (hK₀s hy)
  · simp only [hid t (x - z) fun h => hx ⟨x - z, h, by simp [e]⟩, sub_add_cancel]
  · intro x hx
    have hxQ₀ : x - z ∈ interior Q₀ := by
      rw [hint]
      simpa [e] using hRQ hx
    set y := T' 1 (x - z) with hy
    have hyQ : y ∈ Q₀ := interior_subset (hT's.mapsTo 1 hxQ₀)
    by_contra hne
    have hyr : y ∉ closedBall (0 : E) r := fun h => hne (by simpa [e] using hrQ h)
    refine (hTP ⟨y, ⟨hyQ, hyr⟩, rfl⟩).1 ?_
    rw [hy, (hinv 1 _).2]
    simpa [e] using hx

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

/-- **Off a segment**: a closed set with dense complement leaves a segment of a disc by an
isotopy of the surface supported in a given neighbourhood of the segment. -/
theorem exists_ambientIsotopy_off_segment {ψ : ℂ → S} {O N : Set ℂ} (hψ : BP.IsDisc ψ O)
    {p q : ℂ} (hN : IsOpen N) (hpqN : segment ℝ p q ⊆ N) (hNO : N ⊆ O) {A : Set S}
    (hA : IsClosed A) (hAd : Dense Aᶜ) :
    ∃ (U W : Set ℂ) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' W)ᶜ), IsOpen U ∧ segment ℝ p q ⊆ U ∧
      closure U ⊆ W ∧ IsCompact (closure U) ∧ W ⊆ N ∧
      Disjoint (ψ '' closure U) (Φ.map 1 '' A) := by
  have hseg : IsCompact (segment ℝ p q) := by
    rw [← convexHull_pair]
    exact (Set.toFinite ({p, q} : Set ℂ)).isCompact_convexHull ℝ
  obtain ⟨r, hr, hrN⟩ := hseg.exists_cthickening_subset_open hN hpqN
  set Q := cthickening r (segment ℝ p q) with hQ
  set U := thickening (r / 2) (segment ℝ p q) with hU
  have hQint : thickening r (segment ℝ p q) ⊆ interior Q :=
    thickening_subset_interior_cthickening _ _
  have hUQ : closure U ⊆ interior Q :=
    ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' hr (half_lt_self hr) _)).trans hQint
  have hQO : interior Q ⊆ O := interior_subset.trans (hrN.trans hNO)
  have hopen : IsOpen (ψ '' U) := hψ.isOpen_image isOpen_thickening
    ((subset_closure.trans hUQ).trans hQO)
  have hne : (ψ '' U).Nonempty :=
    ⟨ψ p, mem_image_of_mem _ (self_subset_thickening (half_pos hr) _ (left_mem_segment ℝ p q))⟩
  obtain ⟨x, ⟨z, hzU, rfl⟩, hz⟩ := hAd.inter_open_nonempty _ hopen hne
  have hG : IsOpen (O ∩ ψ ⁻¹' Aᶜ) :=
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hA.isOpen_compl
  obtain ⟨Θ, hΘ, hmaps⟩ := exists_supportedFamily_mapsTo (Q := Q) (R := closure U)
    hseg.cthickening ((convex_segment (𝕜 := ℝ) p q).cthickening r)
    hseg.isBounded.thickening.isCompact_closure hUQ hG
    (hUQ (subset_closure hzU)) ⟨hQO (hUQ (subset_closure hzU)), hz⟩
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨Φ, hΦ⟩ := hψ.exists_ambientIsotopy hQO hΘ'
  refine ⟨U, interior Q, Φ, isOpen_thickening, self_subset_thickening (half_pos hr) _, hUQ,
    hseg.isBounded.thickening.isCompact_closure, interior_subset.trans hrN, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨hwO, hwA⟩ := hmaps hw
  have h : Φ.map 1 (ψ (Θ 1 w)) = ψ w := by rw [hΦ 1 _ hwO, (hinv 1 w).1]
  exact hwA (((Φ.map 1).injective (he.trans h.symm)) ▸ hy)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- A segment in the window of a disc has a neighbourhood there that avoids the marks and a closed
set missing it. -/
theorem exists_isOpen_segment {ψ : ℂ → S} {O N W : Set ℂ} (hψ : BP.IsDisc ψ O) {p q : ℂ}
    (hN : IsOpen N) (hW : IsOpen W) (hpqN : segment ℝ p q ⊆ N) (hpqW : segment ℝ p q ⊆ W)
    (hWO : W ⊆ O) {K Q : Set S} (hWK : Disjoint (ψ '' W) K) (hQ : IsClosed Q)
    (hQpq : Disjoint Q (ψ '' segment ℝ p q)) :
    ∃ N' : Set ℂ, IsOpen N' ∧ segment ℝ p q ⊆ N' ∧ N' ⊆ N ∩ W ∧ Disjoint (ψ '' N') (K ∪ Q) := by
  refine ⟨N ∩ W ∩ (O ∩ ψ ⁻¹' Qᶜ), (hN.inter hW).inter
    (hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hQ.isOpen_compl),
    fun x hx => ⟨⟨hpqN hx, hpqW hx⟩, hWO (hpqW hx),
      fun h => disjoint_left.1 hQpq h (mem_image_of_mem _ hx)⟩, inter_subset_left, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨z, ⟨⟨-, hzW⟩, -, hzQ⟩, rfl⟩ h
  exact h.elim (disjoint_left.1 hWK (mem_image_of_mem _ hzW)) hzQ

/-- **Circles leave a segment of a disc**: they are isotopic off a closed set that misses the
disc about the segment to circles in general position off a neighbourhood of the segment. -/
theorem exists_circles_off_segment {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {n : ℕ} {ψ : ℂ → S} {O N : Set ℂ}
    (hψ : BP.IsDisc ψ O) {p q : ℂ} (hN : IsOpen N) (hpqN : segment ℝ p q ⊆ N) (hNO : N ⊆ O)
    {A : Set S} (hA : IsClosed A) (hAN : Disjoint (ψ '' N) A) {a : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (haA : Disjoint A (circleSet a)) {b : Fin n → Circle → S}
    (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ (a' : Fin n → Circle → S) (U : Set ℂ), IsOpen U ∧ segment ℝ p q ⊆ U ∧ closure U ⊆ N ∧
      Disjoint (ψ '' closure U) (circleSet a') ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a' i)) ∧
      (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) ∧
      IsSmoothCircleIsotopy A a a' ∧ CurveFamily.Crosses a' b := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha had
  have hFu : F.union = circleSet a := iUnion_congr hF
  obtain ⟨U, W, Φ, hUo, hsegU, hUW, hUc, hWN, hdis⟩ := exists_ambientIsotopy_off_segment
    hψ hN hpqN hNO (hFu ▸ F.isClosed_union) (hFu ▸ F.dense_compl_union)
  have hfix : A ⊆ (ψ '' W)ᶜ := fun x hx h => disjoint_left.1 hAN (image_mono hWN h) hx
  -- the squeezed circles
  set a₁ : Fin n → Circle → S := fun i u => Φ.map 1 (a i u) with ha₁
  have hemb : ∀ (t : ℝ) i,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => Φ.map t (a i u) :=
    fun t i => (ha i).diffeomorph_comp (Φ.map t)
  have hdisj : ∀ t : ℝ, Pairwise fun i j => Disjoint (range fun u => Φ.map t (a i u))
      (range fun u => Φ.map t (a j u)) := fun t i j hij => by
    simp only [range_comp' (Φ.map t)]
    exact disjoint_image_of_injective (Φ.map t).injective (had hij)
  have hiso₁ : IsSmoothCircleIsotopy A a a₁ := by
    refine ⟨fun i p => Φ.map p.1 (a i p.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((ha i).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun i => by simp [Φ.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun i => ⟨hemb t i, disjoint_left.2 ?_⟩, hdisj t⟩⟩
    rintro _ ⟨u, rfl⟩ hP
    exact disjoint_left.1 haA ((Φ.map t).injective (Φ.map_eq_self t _ (hfix hP)) ▸ hP)
      (mem_iUnion.2 ⟨i, u, rfl⟩)
  -- general position off the arc
  have hZc : IsClosed (A ∪ ψ '' closure U) := hA.union
    (hUc.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono
      ((hUW.trans hWN).trans hNO))).isClosed
  have himg : circleSet a₁ = Φ.map 1 '' circleSet a := by
    simp only [circleSet, image_iUnion, ha₁, range_comp' (Φ.map 1)]
  have ha₁Z : ∀ i, Disjoint (range (a₁ i)) (A ∪ ψ '' closure U) := fun i =>
    ((disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, himg ▸ hdis⟩).mono_right
      (subset_iUnion (fun i => range (a₁ i)) i)).symm
  obtain ⟨a', -, hemb', hdis', -, hiso₂, hcr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate (hemb 1) (hdisj 1) hZc ha₁Z hb
  exact ⟨a', U, hUo, hsegU, hUW.trans hWN,
    (disjoint_of_isotopy hiso₂).mono_left subset_union_right, hemb', hdis',
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂ subset_union_left),
    hcr⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
/-- A segment of the real axis of a disc has a dense complement. -/
theorem dense_compl_realSegment {ψ : ℂ → S} {O : Set ℂ} (h : BP.IsDisc ψ O) {p q : ℝ}
    (hdom : segment ℝ (p : ℂ) q ⊆ O) : Dense (ψ '' segment ℝ (p : ℂ) q)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  rintro x hx
  obtain ⟨z, hz, rfl⟩ := interior_subset hx
  have hreal : segment ℝ (p : ℂ) q ⊆ {w : ℂ | w.im = 0} := by
    rintro _ ⟨s, t, -, -, -, rfl⟩
    simp
  have hO : IsOpen (O ∩ ψ ⁻¹' interior (ψ '' segment ℝ (p : ℂ) q)) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO z ⟨hdom hz, hx⟩
  have hw : z + (r / 2 : ℝ) * Complex.I ∈ ball z r := by
    simp [mem_ball, abs_of_pos hr, hr]
  obtain ⟨hwd, hwi⟩ := hball hw
  obtain ⟨v, hv, he⟩ := interior_subset hwi
  have h1 : v.im = 0 := hreal hv
  have h2 : z.im = 0 := hreal hz
  rw [h.injOn (hdom hv) hwd he] at h1
  simp [h2] at h1
  linarith

/-- The arc of a slide is the part of the real axis between the old and the kept circle. -/
theorem segment_subset_pants (P : PantsShape) :
    segment ℝ (P.oldRight : ℂ) P.keptLeft ⊆ P.pants := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have h1 := P.oldRight_lt
  have hx : s • (P.oldRight : ℂ) + t • (P.keptLeft : ℂ) =
      ((s * P.oldRight + t * P.keptLeft : ℝ) : ℂ) := by
    push_cast [Complex.real_smul]
    rfl
  obtain rfl : s = 1 - t := by linarith
  set x := (1 - t) * P.oldRight + t * P.keptLeft
  have hlo : P.oldRight ≤ x := by nlinarith
  have hhi : x ≤ P.keptLeft := by nlinarith
  rw [hx]
  have := P.outLeft_lt
  have := P.old_lt
  have := P.kept_lt
  have := P.keptRight_lt
  simp only [PantsShape.pants, roundPants, mem_ofPred_eq, roundForm_eq, Complex.ofReal_re,
    Complex.ofReal_im]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

section Slide

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- **The lower circles leave the arc of a slide** by an isotopy off the marks and off a witness
against the cores: they still cross the cores and are still admissible with them. -/
theorem exists_lower_off_slideArc (hK : K.Finite) (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) {a : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (haK : Disjoint K (circleSet a)) {Q : Set D.Surface}
    (hQ : Q.Finite) (hwit : IsCircleWitness (range D.w) Q a B.coreCurve)
    (hQseg : Disjoint Q (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft))
    {N : Set ℂ} (hN : IsOpen N)
    (hsegN : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ N) :
    ∃ (a' : Fin D.d → Circle → D.Surface) (U : Set ℂ), IsOpen U ∧
      segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U ∧ closure U ⊆ N ∩ B.window ∧
      Disjoint (B.chart '' closure U) (circleSet a') ∧ IsDiagramFamily D a' ∧
      IsSmoothCircleIsotopy (K ∪ Q) a a' ∧ CurveFamily.Crosses a' B.coreCurve ∧
      IsCircleWitness (range D.w) Q a' B.coreCurve ∧
      IsAdmissibleDiagram univ a' B.coreCurve (range D.w) := by
  have hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window :=
    (segment_subset_pants B.shape).trans B.pants_subset_window
  obtain ⟨N', hN', hsegN', hN'N, hN'Q⟩ : ∃ N' : Set ℂ, IsOpen N' ∧
      segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ N' ∧ N' ⊆ N ∩ B.window ∧
      Disjoint (B.chart '' N') (K ∪ Q) :=
    exists_isOpen_segment B.isDisc hN B.isOpen_window hsegN hseg B.window_subset B.disjoint_avoid
      hQ.isClosed hQseg
  obtain ⟨a', U, hUo, hsegU, hUN, hdis, hemb', hdis', hiso, hcr⟩ := exists_circles_off_segment
    B.isDisc hN' hsegN' (hN'N.trans (inter_subset_right.trans B.window_subset))
    (hK.union hQ).isClosed hN'Q ha.isSmoothEmbedding ha.disjoint
    (disjoint_union_left.2 ⟨haK, hwit.1.mono subset_union_right subset_union_left⟩)
    (b := B.coreCurve) fun j => (hcore.isSmoothEmbedding j).contMDiff
  have hKQ : IsClosed (K ∪ Q) := (hK.union hQ).isClosed
  have hfam : IsDiagramFamily D a' :=
    ha.move hKQ (hw.trans subset_union_left) hiso hemb' hdis'
  have hwit' : IsCircleWitness (range D.w) Q a' B.coreCurve :=
    (hwit.symm.move hKQ (union_subset_union_left Q hw) hiso).symm
  exact ⟨a', U, hUo, hsegU, hUN.trans hN'N, hdis, hfam, hiso, hcr, hwit',
    isAdmissible_withCircles hfam hcore hcr hwit'⟩

end Slide

end FarFloer.Signs
