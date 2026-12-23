/-
Good bands which are exactly the crossing on the windows.
-/
import Canon.Bridge.Proofs.Skein.Marked.BandChange
import Canon.Bridge.Proofs.Skein.Marked.StripGerm
import Canon.Bridge.Proofs.Skein.Marked.WindowWidth

/-!
# Bands equal to the crossing

A good link whose axis has windows along the cores of a crossing, framed there by the verticals
of the chart, and meets a cube of the chart only in these cores, gives a good link with the same
axis whose bands are the two strips of the crossing on the windows; in the standard ball of the
chart it is exactly the crossing.

## Main result

* `Skein.MarkedBridge.exists_wide_bands`: the bands.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open StripSurgery KRel

/-- A compact cube between the windows and the cube of the cores. -/
def windowBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i, |p i| ≤ 362 / 100}

theorem isCompact_windowBox : IsCompact windowBox := by
  refine ((ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 8)).of_isClosed_subset
    ?_ fun p hp => ?_
  · rw [show windowBox = ⋂ i, {p : EuclideanSpace ℝ (Fin 3) | |p i| ≤ 362 / 100} by
      ext; simp [windowBox]]
    exact isClosed_iInter fun i =>
      isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h : ∀ i, ‖p i‖ ^ 2 ≤ 20 := fun i => by
      rw [Real.norm_eq_abs]
      nlinarith [hp i, abs_nonneg (p i)]
    simp only [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
  {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} {ι : Fin 2 → Fin n ⊕ Fin m} {τ v : Fin 2 → ℝ}

/-- **Bands equal to the crossing on the windows.** -/
theorem exists_wide_bands (o : ManifoldOrientation (𝓡∂ 2) F) (h : IsGoodParam B c a)
    (hT : IsAxis B c a loop arc)
    (h0 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0))
    (hemb : Topology.IsOpenEmbedding φ) (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p))
    (hint : ∀ p, (𝓡∂ 2).IsInteriorPoint (φ p).1)
    (hW : IsWindows φ (curvePoint loop arc) ι τ v)
    (hlines : ∀ k, ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint loop arc k t = φ p → ∃ w X, p = crossStrip w (X, 0))
    (hvert : ∀ w X, |X| ≤ 39 / 10 → ∃ d : ℝ, d ≠ 0 ∧
      curveVector loop arc (ι w) (τ w + v w * X) =
        d • mfderiv (𝓡 3) thickeningModel φ (crossStrip w (X, 0)) Canon.Skein.vertical) :
    ∃ (c' : Fin n → ℝ × ℝ → F × ℝ) (a' : Fin m → ℝ × ℝ → F × ℝ),
      IsGoodParam B c' a' ∧ IsAxis B c' a' loop arc ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a' j (t, 0)) ∧
      (∀ w, ∃ e : ℝ, |e| = 1 ∧ ∀ X s, |X| ≤ 7 / 2 → |s| ≤ 1 →
        Sum.elim c' a' (ι w) (τ w + v w * X, e * s) = φ (crossStrip w (X, s))) ∧
      bandSystemSet c' a' ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  obtain ⟨G, e, ρ, hρ, hρ2, he, hGs, hGper, hGcore, hGtr, hGexact, hGend⟩ :=
    exists_window_germ h hT h0 hemb hsm hbij hint hW hvert
  have hB : ∀ j b, (a j (endTime b, 0)).1 ∈ B := fun j b => by
    rw [← h0 j _ (endTime_mem b)]
    exact hT.1.end_mem j b
  obtain ⟨⟨hbρ, -, -, -⟩, hgoodρ⟩ := isGoodParam_thin h hB hρ hρ2 (e := 0) (fun j => by simp)
  have hGval : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G (Sum.inr j) p = thinArc ρ 0 a j p :=
    fun j p hp hpe => (hGend j p hp hpe).self_of_nhdsWithin hp
  obtain ⟨ε₁, hε₁, -, hloc, heq⟩ := exists_pos_forall_strip_germ hT.1 hGs hGper hGcore hGtr
    (fun j p hp hpe => by rw [hGval j p hp hpe]; exact (hbρ.2.2.2.2.1 j p hp).2 hpe)
    fun j p hp hpe => by
      unfold bandVel
      rw [(hGend j p hp hpe).mfderivWithin_eq (hGval j p hp hpe)]
      exact hgoodρ j p hp hpe
  -- how far a parameter is from the windows
  set D : Fin 2 → Fin n ⊕ Fin m → ℝ → ℝ := fun w k t =>
    if ι w = k then |coord (τ w) (v w) t| - 73 / 20 else 0
  have hDc : ∀ w k, Continuous (D w k) := fun w k => by
    simp only [D]
    split_ifs
    exacts [(continuous_abs_coord (τ w)).sub continuous_const, continuous_const]
  have hDiff : ∀ k t, 0 ≤ min (D 0 k t) (D 1 k t) ↔
      ∀ w, ι w = k → 73 / 20 ≤ |coord (τ w) (v w) t| := by
    intro k t
    rw [le_min_iff, Fin.forall_fin_two]
    refine and_congr ?_ ?_ <;> · simp only [D]; split_ifs with hk <;> simp [hk]
  have hfar : ∀ k, ∀ t ∈ coreDom k, 0 ≤ min (D 0 k t) (D 1 k t) →
      G k (t, 0) ∉ φ '' windowBox := by
    rintro k t ht hd ⟨p, hp, hpe⟩
    rw [hGcore k t ht] at hpe
    obtain ⟨w, X, rfl⟩ := hlines k t ht p (fun i => (hp i).trans_lt (by norm_num)) hpe.symm
    have hX : |X| ≤ 362 / 100 := by simpa using hp (crossAxis w)
    have hX' : |X| ≤ 39 / 10 := hX.trans (by norm_num)
    rw [← hW.core_eq w X hX'] at hpe
    obtain ⟨hk, z, hz, -⟩ :=
      hT.1.eq_of_curvePoint_eq (interior_subset (hW.mem w X hX')) ht hpe
    have hc : coord (τ w) (v w) t = X := by
      rw [hz]
      refine coord_apply (hW.v_ne w) _ ?_ z
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hX' (abs_nonneg _)).trans_lt (hW.short w)
    have := (hDiff k t).1 hd w hk
    rw [hc] at this
    linarith
  obtain ⟨ε₂, hε₂, havoid⟩ := exists_pos_forall_notMem_image (fun k => (hGs k).continuousOn)
    hGper (isCompact_windowBox.image hemb.continuous) (g := fun k t => min (D 0 k t) (D 1 k t))
    (fun k => (hDc 0 k).min (hDc 1 k)) (fun i t => by simp [D, coord_add_one]) hfar
  set ε := min (min ε₁ ε₂) (1 / 2)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hεa : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  set wd : Fin n ⊕ Fin m → ℝ → ℝ := windowWidth ι τ v ε
  have hwd : ∀ k t, wd k t ∈ Icc ε 1 := fun k t => windowWidth_mem (hε1.trans (by norm_num)) k t
  have hwds : ∀ k, ContDiff ℝ ∞ (wd k) := fun k => hW.contDiff_windowWidth k
  set H : Fin n ⊕ Fin m → ℝ × ℝ → F × ℝ := fun k p => G k (p.1, wd k p.1 * p.2) with hH
  set c' : Fin n → ℝ × ℝ → F × ℝ := fun i => H (Sum.inl i)
  set a' : Fin m → ℝ × ℝ → F × ℝ := fun j => H (Sum.inr j)
  have hHs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (H k) (coreDom k ×ˢ univ) := fun k =>
    (hGs k).comp (contDiff_fst.prodMk
      (((hwds k).comp contDiff_fst).mul contDiff_snd)).contMDiff.contMDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hc's : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c' i) := fun i =>
    contMDiffOn_univ.1 ((hHs (Sum.inl i)).mono fun p _ => ⟨mem_univ _, mem_univ _⟩)
  have hH0 : ∀ k, ∀ t ∈ coreDom k, H k (t, 0) = curvePoint loop arc k t := fun k t ht => by
    simp only [H, mul_zero, hGcore k t ht]
  have hu1 : ∀ k t s, |s| ≤ 1 → |wd k t * s| ≤ 1 := fun k t s hs => by
    rw [abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg s) hs
    rw [abs_of_nonneg (hε.le.trans (hwd k t).1)]
    exact (hwd k t).2
  have hues : ∀ s, |s| ≤ (1 : ℝ) → |ε * s| ≤ ε := fun s hs => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le hs
  have hout : ∀ k t s, |s| ≤ 1 → (∀ w, ι w = k → 71 / 20 ≤ |coord (τ w) (v w) t|) →
      |wd k t * s| ≤ ε := fun k t s hs hoff => by
    rw [show wd k t = ε from windowWidth_of_forall hoff]
    exact hues s hs
  -- inside a window a point is a point of its strip
  have hin : ∀ {k : Fin n ⊕ Fin m} {t : ℝ} (w : Fin 2), ι w = k → t ∈ coreDom k →
      |coord (τ w) (v w) t| ≤ 73 / 20 → ∀ u,
      G k (t, u) = φ (crossStrip w (coord (τ w) (v w) t, e w * u)) := by
    rintro k t w rfl ht hX u
    exact hGexact w t ht (hX.trans (by norm_num)) u
  have habs : ∀ w u, |e w * u| = |u| := fun w u => by rw [abs_mul, he, one_mul]
  -- immersed
  have himm : ∀ k, ∀ p ∈ stripDom k, |p.2| ≤ 1 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (H k) (stripDom k) p) := by
    rintro k ⟨t, s⟩ hp hs
    have ht : t ∈ coreDom k := (stripDom_subset k hp).1
    have hmem : ∀ u, |u| ≤ 1 → ((t, u) : ℝ × ℝ) ∈ stripDom k :=
      fun u hu => mem_stripDom ht (abs_le.1 hu)
    refine injective_mfderivWithin_comp_width (D := stripDom k)
      ((hwds k).differentiable (by simp) t) (hε.trans_le (hwd k t).1).ne' ?_
      (uniqueDiffOn_stripDom k _ hp) (((hGs k).mono (stripDom_subset k)).mdifferentiableOn
        (by simp) _ (hmem _ (hu1 k t s hs))) ?_
    · intro q hq
      cases k with
      | inl i => exact mem_univ _
      | inr j => exact mem_stripDom hq.1 (abs_le.1 (hu1 _ _ _ (abs_le.2 hq.2)))
    · by_cases hoff : ∀ w, ι w = k → 71 / 20 ≤ |coord (τ w) (v w) t|
      · exact (hloc k t ht _ ((hout k t s hs hoff).trans hεa)).1
      · push Not at hoff
        obtain ⟨w, rfl, hX⟩ := hoff
        refine hW.injective_mfderivWithin_strand hsm (fun p => (hbij p).1) (w := w) (e := e w)
          (fun h' => by simpa [h'] using he w)
          (fun q hq hqX => hGexact w q.1 (stripDom_subset _ hq).1 hqX q.2) (hmem _ (hu1 _ t s hs))
          (uniqueDiffOn_stripDom _ _ (hmem _ (hu1 _ t s hs))) (hX.trans (by norm_num))
  have hbdry : ∀ k, ∀ t ∈ coreDom k, ∀ s, |s| ≤ 1 →
      (H k (t, s) ∈ thickeningModel.boundary (F × ℝ) ↔ k.isRight ∧ (t = 0 ∨ t = 1)) := by
    intro k t ht s hs
    by_cases hoff : ∀ w, ι w = k → 71 / 20 ≤ |coord (τ w) (v w) t|
    · exact (hloc k t ht _ ((hout k t s hs hoff).trans hεa)).2
    · push Not at hoff
      obtain ⟨w, rfl, hX⟩ := hoff
      refine iff_of_false ?_ ?_
      · simp only [H, hin w rfl ht (hX.le.trans (by norm_num))]
        exact fun hb => ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
          (TangleStack.mem_boundary_prod_real_iff.1 hb) (hint _)
      · rintro ⟨hr, hte⟩
        have hm := hW.mem w _ (hX.le.trans (by norm_num))
        obtain ⟨z, hz, hz0⟩ := hW.exists_int ht (hX.le.trans (by norm_num))
        rw [hz0 hr, Int.cast_zero, add_zero] at hz
        rw [← hz] at hm
        cases hι : ι w with
        | inl i => simp [hι] at hr
        | inr j =>
          rw [hι, coreDom_inr, interior_Icc] at hm
          rcases hte with rfl | rfl
          exacts [lt_irrefl _ hm.1, lt_irrefl _ hm.2]
  -- injective
  have hcase : ∀ {k k' : Fin n ⊕ Fin m} {t t' s s' : ℝ}, t ∈ coreDom k → t' ∈ coreDom k' →
      |s| ≤ 1 → |s'| ≤ 1 → H k (t, s) = H k' (t', s') → ∀ w, ι w = k →
      |coord (τ w) (v w) t| < 71 / 20 →
      k = k' ∧ wd k t * s = wd k' t' * s' ∧ ∃ z : ℤ, t' = t + z ∧ (k.isRight → z = 0) := by
    intro k k' t t' s s' ht ht' hs hs' heH w hw hX
    simp only [H, hin w hw ht (hX.le.trans (by norm_num))] at heH
    by_cases hfar' : ∀ w', ι w' = k' → 73 / 20 ≤ |coord (τ w') (v w') t'|
    · refine absurd ⟨_, ?_, heH⟩ (havoid k' t' ht' _
        ((hout k' t' s' hs' fun w' hw' => le_trans (by norm_num) (hfar' w' hw')).trans hεb)
        ((hDiff k' t').2 hfar'))
      intro i
      exact (abs_crossStrip_lt (by norm_num) (hX.trans (by norm_num))
        (by rw [habs]; exact (hu1 k t s hs).trans (by norm_num)) i).le
    · push Not at hfar'
      obtain ⟨w', hw', hX'⟩ := hfar'
      rw [hin w' hw' ht' hX'.le] at heH
      have hp := hemb.injective heH
      obtain rfl := eq_of_crossStrip_eq (by rw [habs]; exact hu1 k t s hs)
        (by rw [habs]; exact hu1 k' t' s' hs') hp
      obtain ⟨hXX, huu⟩ := Prod.mk.inj (crossStrip_injective hp)
      obtain rfl : k = k' := hw.symm.trans hw'
      subst hw
      refine ⟨rfl, mul_left_cancel₀ (fun h' => by simpa [h'] using he w) huu, ?_⟩
      obtain ⟨z, hz, hz0⟩ := hW.exists_int ht (hX.le.trans (by norm_num))
      obtain ⟨z', hz', hz0'⟩ := hW.exists_int ht' (hX'.le.trans (by norm_num))
      refine ⟨z' - z, ?_, fun hr => by rw [hz0 hr, hz0' hr, sub_zero]⟩
      rw [← hXX] at hz'
      push_cast
      linarith
  have hinj : ∀ k, ∀ t ∈ coreDom k, ∀ k', ∀ t' ∈ coreDom k', ∀ s s', |s| ≤ 1 → |s'| ≤ 1 →
      H k (t, s) = H k' (t', s') →
      k = k' ∧ s = s' ∧ ∃ z : ℤ, t' = t + z ∧ (k.isRight → z = 0) := by
    intro k t ht k' t' ht' s s' hs hs' heH
    suffices hh : k = k' ∧ wd k t * s = wd k' t' * s' ∧
        ∃ z : ℤ, t' = t + z ∧ (k.isRight → z = 0) by
      obtain ⟨rfl, hu, z, hz, hz0⟩ := hh
      refine ⟨rfl, mul_left_cancel₀ (hε.trans_le (hwd k t).1).ne' ?_, z, hz, hz0⟩
      have hper : wd k t' = wd k t := by
        cases k with
        | inl i =>
          have hp : Periodic (wd (Sum.inl i)) 1 := fun r => windowWidth_add_one _ r
          rw [hz]
          simpa using hp.int_mul z t
        | inr j => rw [hz, hz0 rfl, Int.cast_zero, add_zero]
      rw [hu, hper]
    by_cases hoff : ∀ w, ι w = k → 71 / 20 ≤ |coord (τ w) (v w) t|
    · by_cases hoff' : ∀ w, ι w = k' → 71 / 20 ≤ |coord (τ w) (v w) t'|
      · exact heq k t ht k' t' ht' _ _ ((hout k t s hs hoff).trans hεa)
          ((hout k' t' s' hs' hoff').trans hεa) heH
      · push Not at hoff'
        obtain ⟨w, hw, hX⟩ := hoff'
        obtain ⟨rfl, hu, z, hz, hz0⟩ := hcase ht' ht hs' hs heH.symm w hw hX
        exact ⟨rfl, hu.symm, -z, by push_cast; linarith, fun hr => by rw [hz0 hr, neg_zero]⟩
    · push Not at hoff
      obtain ⟨w, hw, hX⟩ := hoff
      exact hcase ht ht' hs hs' heH w hw hX
  have hsys : IsBandSystem thickeningModel c' a' := by
    have hrs : ∀ {p : ℝ × ℝ}, p ∈ bandRect → |p.2| ≤ 1 := fun hp => abs_le.2 hp.2
    refine ⟨⟨hc's, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' hst => ?_,
      fun i s t ht => ?_⟩, fun j => (hHs (Sum.inr j)).mono fun p hp => ⟨hp.1, mem_univ _⟩,
      fun j p hp => himm (Sum.inr j) p hp (hrs hp), fun j j' p hp q hq hpq => ?_,
      fun j p hp => ?_, ?_⟩
    · simp only [c', H, wd, windowWidth_add_one, hGper]
    · have := himm (Sum.inl i) (s, t) (mem_univ _) ht
      rwa [show stripDom (m := m) (Sum.inl i) = univ from rfl, mfderivWithin_univ] at this
    · obtain ⟨h1, h2, z, hz, -⟩ :=
        hinj (Sum.inl i) s (mem_univ _) (Sum.inl j) s' (mem_univ _) t t' ht ht' hst
      exact ⟨Sum.inl.inj h1, h2, z, hz⟩
    · refine (thickeningModel.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      exact absurd ((hbdry (Sum.inl i) s (mem_univ _) t ht).1 hb).1 (by simp)
    · obtain ⟨h1, h2, z, hz, hz0⟩ :=
        hinj (Sum.inr j) p.1 hp.1 (Sum.inr j') q.1 hq.1 p.2 q.2 (hrs hp) (hrs hq) hpq
      refine ⟨Sum.inr.inj h1, Prod.ext ?_ h2⟩
      rw [hz, hz0 rfl, Int.cast_zero, add_zero]
    · exact (hbdry (Sum.inr j) p.1 hp.1 p.2 (hrs hp)).trans (by simp)
    · refine Set.disjoint_left.2 ?_
      rintro x ⟨i, s, t, ht, rfl⟩ hx
      obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hx
      have := (hinj (Sum.inr j) p.1 hp.1 (Sum.inl i) s (mem_univ _) p.2 t (hrs hp) ht hpe).1
      exact absurd this (by simp)
  -- transversal, and thin at the ends
  have hHtr : ∀ k, ∀ t ∈ coreDom k,
      IsTransversalAt (stripDom k) (H k) t (curveVector loop arc k t) := fun k t ht => by
    refine (hGtr k t ht).comp_width (h := fun p => wd k p.1 * p.2) ht
      (((hGs k).mono (stripDom_subset k)).mdifferentiableOn (by simp) _
        (mem_stripDom ht (by norm_num))) (by simp) ?_ (hε.trans_le (hwd k t).1).ne'
    have h1 := ((((hwds k).differentiable (by simp) t).hasFDerivAt.comp (t, (0 : ℝ))
      hasFDerivAt_fst).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))))
    simp at h1
    exact h1
  have hend : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      a' j =ᶠ[𝓝[bandRect] p] thinArc (ρ * ε) 0 a j := by
    intro j p hp hpe
    have hfarend : ∀ w, ι w = Sum.inr j → 71 / 20 < |coord (τ w) (v w) p.1| := fun w hw => by
      by_contra hle
      have hX : |coord (τ w) (v w) p.1| ≤ 39 / 10 := (not_lt.1 hle).trans (by norm_num)
      obtain ⟨z, hz, hz0⟩ := hW.exists_int (t := p.1) (by rw [hw]; exact hp.1) hX
      have hm := hW.mem w _ hX
      rw [hz0 (by rw [hw]; rfl), Int.cast_zero, add_zero] at hz
      rw [← hz, hw, coreDom_inr, interior_Icc] at hm
      rcases hpe with h' | h' <;> rw [h'] at hm
      exacts [lt_irrefl _ hm.1, lt_irrefl _ hm.2]
    have hev : ∀ᶠ q in 𝓝 p, wd (Sum.inr j) q.1 = ε := by
      have : ∀ w, ∀ᶠ q in 𝓝 p, ι w = Sum.inr j → 71 / 20 ≤ |coord (τ w) (v w) q.1| := fun w => by
        by_cases hw : ι w = Sum.inr j
        · filter_upwards [continuousAt_const.eventually_lt
            ((continuous_abs_coord (τ w)).comp continuous_fst).continuousAt (hfarend w hw)]
            with q hq _ using hq.le
        · exact Eventually.of_forall fun q h' => absurd h' hw
      filter_upwards [eventually_all.2 this] with q hq using windowWidth_of_forall hq
    have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, ε * q.2)) bandRect bandRect := fun q hq =>
      ⟨hq.1, abs_le.1 ((hues _ (abs_le.2 hq.2)).trans (hε1.trans (by norm_num)))⟩
    have htend : Tendsto (fun q : ℝ × ℝ => (q.1, ε * q.2)) (𝓝[bandRect] p)
        (𝓝[bandRect] (p.1, ε * p.2)) :=
      ((continuous_fst.prodMk (continuous_const.mul
          continuous_snd)).continuousWithinAt).tendsto_nhdsWithin
        hmaps
    filter_upwards [nhdsWithin_le_nhds hev, htend.eventually (hGend j _ (hmaps hp) hpe)]
      with q hq hq'
    show G (Sum.inr j) (q.1, wd (Sum.inr j) q.1 * q.2) = thinArc (ρ * ε) 0 a j q
    rw [hq, hq', thinArc_apply, show thinArc (ρ * ε) 0 a j q =
      a j (q.1, ρ * ε * (0 : Fin m → ℝ) j + ρ * ε * q.2) from rfl]
    simp [mul_assoc]
  obtain ⟨hgood', hT'⟩ := isGoodParam_of_bands o h hT h0 (mul_pos hρ hε)
    (by nlinarith : ρ * ε ≤ 1 / 2) hsys (fun i t => hH0 (Sum.inl i) t (mem_univ _))
    (fun j t ht => hH0 (Sum.inr j) t ht)
    (fun i t => isTransversalAt_inl_iff.1 (hHtr (Sum.inl i) t (mem_univ _)))
    (fun j t ht => isTransversalAt_inr_iff.1 (hHtr (Sum.inr j) t ht)) hend
  have hexact : ∀ w X s, |X| ≤ 7 / 2 → H (ι w) (τ w + v w * X, e w * s) = φ (crossStrip w (X, s)) :=
      by
    intro w X s hX
    have hX' : |X| ≤ 39 / 10 := hX.trans (by norm_num)
    have hc : coord (τ w) (v w) (τ w + v w * X) = X := by
      have := coord_apply (hW.v_ne w) (τ w) (t := X) (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hX' (abs_nonneg _)).trans_lt (hW.short w)) 0
      simpa using this
    simp only [H, wd]
    rw [windowWidth_of_mem rfl (by rw [hc]; exact hX), one_mul,
      hin w rfl (interior_subset (hW.mem w X hX')) (by rw [hc]; linarith) _, hc, ← mul_assoc,
      show e w * e w = 1 by rw [← abs_mul_abs_self, he w, one_mul], one_mul]
  have hsum : ∀ k p, Sum.elim c' a' k p = H k p := by rintro (i | j) p <;> rfl
  refine ⟨c', a', hgood', hT', fun j t ht => (hH0 (Sum.inr j) t ht).symm,
    fun w => ⟨e w, he w, fun X s hX _ => (hsum _ _).trans (hexact w X s hX)⟩, ?_⟩
  -- the ball
  apply Subset.antisymm
  · rintro _ ⟨hx, p, hp, rfl⟩
    obtain ⟨k, t, s, ht, hs, hts⟩ : ∃ k t s, t ∈ coreDom k ∧ |s| ≤ 1 ∧ H k (t, s) = φ p := by
      rcases hx with ⟨i, t, s, hs, he'⟩ | hx
      · exact ⟨Sum.inl i, t, s, mem_univ _, hs, he'⟩
      · obtain ⟨j, ⟨t, s⟩, hts, he'⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inr j, t, s, hts.1, abs_le.2 hts.2, he'⟩
    by_cases hfar' : ∀ w, ι w = k → 73 / 20 ≤ |coord (τ w) (v w) t|
    · exact absurd ⟨p, fun i => (hp i).trans (by norm_num), hts.symm⟩ (havoid k t ht _
        ((hout k t s hs fun w hw => le_trans (by norm_num) (hfar' w hw)).trans hεb)
        ((hDiff k t).2 hfar'))
    · push Not at hfar'
      obtain ⟨w, hw, hX⟩ := hfar'
      simp only [H, hin w hw ht hX.le] at hts
      obtain rfl := hemb.injective hts
      refine mem_image_of_mem _ ⟨?_, hp⟩
      have hus : |e w * (wd k t * s) / 4| ≤ 1 / 4 := by
        rw [abs_div, habs, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        linarith [hu1 k t s hs]
      rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
      · exact Or.inl ⟨by simpa [crossStrip, overStrip] using hus, by simp [overStrip]⟩
      · exact Or.inr ⟨by simpa [crossStrip, underStrip] using hus, by simp [underStrip]⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hp.2⟩
    obtain ⟨w, X, s, hX, hs, rfl⟩ :
        ∃ w X s, |X| ≤ 3 ∧ |s| ≤ 1 ∧ p = crossStrip w (X, s) := by
      rw [crossingTangle_inter_standardBall] at hp
      rcases hp with ⟨⟨X, s⟩, ⟨hX, hs⟩, rfl⟩ | ⟨⟨X, s⟩, ⟨hX, hs⟩, rfl⟩
      exacts [⟨0, X, s, abs_le.2 hX, abs_le.2 hs, rfl⟩, ⟨1, X, s, abs_le.2 hX, abs_le.2 hs, rfl⟩]
    have hX' : |X| ≤ 7 / 2 := hX.trans (by norm_num)
    rw [← hexact w X s hX']
    have hs' : |e w * s| ≤ 1 := by rwa [habs]
    have hm := interior_subset (hW.mem w X (hX'.trans (by norm_num)))
    cases hι : ι w with
    | inl i => exact Or.inl ⟨i, _, _, hs', rfl⟩
    | inr j =>
      rw [hι, coreDom_inr] at hm
      exact Or.inr (mem_iUnion.2 ⟨j, (τ w + v w * X, e w * s), ⟨hm, abs_le.1 hs'⟩, rfl⟩)

end Skein.MarkedBridge
