/-
Holomorphic curves in the product of the strip with a surface whose ends are tuples of crossings.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.SheetCurves.SlowEdges
import Canon.Lemmas.FloerAnalysis.SheetCurves.StripMap
import Canon.Lemmas.HeegaardFloer.StandardDisk

/-!
# Curves over the strip and holomorphic discs

A holomorphic curve in the product of the strip with a surface whose edges lie on two families of
circles, and whose ends are tuples of points in which they meet, consists of a holomorphic Whitney
disc in the symmetric product and of finitely many copies of the surface.

## Main results

* `FloerAnalysis.IsEndOf.eventually_forall_mem`: such curves tend to the tuples up to the edges.
* `FloerAnalysis.exists_disc_of_isSheetCurveAt`
-/

open Complex Filter HeegaardFloer HeegaardFloer.CurveFamily Metric Set SymmetricProductSpace
open Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {g : ℕ} {a b : Fin g → Circle → S} {N : ℂ → S → ℕ∞} {l : Filter ℝ}
  {x : SymmetricProductSpace S g} {v : ℂ → SymmetricProductSpace S g}

/-- At an end a map of the closed strip tends to the tuple, up to the lower edge. -/
theorem IsEndOf.exists_forall_lower_mem [DecidableEq S] (h : IsEndOf a b N l x)
    (hb : IsCurveFamily b)
    (hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hl : ∀ P : ℝ → Prop, (∀ᶠ t in l, P t) → ∀ᶠ t in l, ∀ s ∈ Icc (t - 1) (t + 1), P s)
    (hv : ∀ ζ ∈ verticalStrip 0 1, (∃ p, N ζ p ≠ ⊤) → ∀ p, ((points (v ζ)).count p : ℕ∞) = N ζ p)
    (hvc : ContinuousOn v (Icc 0 1 ×ℂ univ))
    (hvd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v (verticalStrip 0 1))
    (h0 : ∀ t : ℝ, v (t * I) ∈ torus fun j => range (b j)) {U : Set (SymmetricProductSpace S g)}
    (hU : U ∈ 𝓝 x) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in l, ∀ s ∈ Icc 0 δ, v (s + t * I) ∈ U := by
  obtain ⟨V, hV, B, hB, hbB, h1⟩ := exists_forall_mem_of_mem hb hbs hU
  obtain ⟨δ, hδ, hδ1, h2⟩ := h.exists_forall_mem_points hv hB hbB
  refine ⟨δ / 4, by positivity, ?_⟩
  filter_upwards [hl _ h2, h.eventually_map_mem hv hV (show 0 < δ / 4 by positivity)]
    with t h2 h3 s hs
  have hre (ζ : ℂ) : ((δ / 2 : ℝ) * ζ + t * I).re = δ / 2 * ζ.re := by simp
  have h4 := h1 (fun ζ => v ((δ / 2 : ℝ) * ζ + t * I)) (hvc.comp (by fun_prop) fun ζ hζ => ?_)
    (hvd.comp (mdifferentiableOn_iff_differentiableOn.2 (by fun_prop)) fun ζ hζ => ?_)
    (fun r hr => ?_) (fun ζ hζ => ?_) ?_ (s / (δ / 2)) ?_
  · rwa [← ofReal_mul, mul_div_cancel₀ _ (half_pos hδ).ne'] at h4
  · refine ⟨?_, trivial⟩
    rw [mem_preimage, hre]
    exact ⟨by nlinarith [hζ.1.1], by nlinarith [hζ.1.2]⟩
  · change _ ∈ Ioo _ _
    rw [hre]
    exact ⟨mul_pos (half_pos hδ) hζ.1.1, by nlinarith [hζ.1.2]⟩
  · convert h0 (δ / 2 * r + t) using 2
    push_cast
    ring
  · have h5 : (δ / 2 : ℝ) * ζ + t * I =
        ((δ / 2 * ζ.re : ℝ) : ℂ) + ((δ / 2 * ζ.im + t : ℝ) : ℂ) * I :=
      Complex.ext (by simp) (by simp)
    simp only [h5]
    obtain hr | hr := hζ.1.1.eq_or_lt
    · obtain ⟨q, hq, hqv⟩ := h0 (δ / 2 * ζ.im + t)
      rw [← hr, mul_zero, ofReal_zero, zero_add, ← hqv]
      intro p hp
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
      exact hbB (mem_iUnion.2 ⟨k, hq k⟩)
    · exact h2 _ ⟨by nlinarith [hζ.2.1], by nlinarith [hζ.2.2]⟩ _
        ⟨mul_pos (half_pos hδ) hr, by nlinarith [hζ.1.2]⟩
  · convert h3 (δ / 4) ⟨le_rfl, by linarith⟩ using 3
    push_cast
    ring
  · exact ⟨div_nonneg hs.1 (half_pos hδ).le, by rw [div_le_iff₀ (half_pos hδ)]; linarith [hs.2]⟩

/-- The half turn of a map of the strip. -/
theorem mapsTo_one_sub : MapsTo (fun ζ : ℂ => 1 - ζ) (verticalStrip 0 1) (verticalStrip 0 1) :=
  fun ζ hζ => by simpa [verticalStrip, and_comm] using hζ

/-- **At an end** a map of the closed strip tends to the tuple, up to the edges. -/
theorem IsEndOf.eventually_forall_mem [DecidableEq S] (h : IsEndOf a b N l x)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (hl : ∀ P : ℝ → Prop, (∀ᶠ t in l, P t) → ∀ᶠ t in l, ∀ s ∈ Icc (t - 1) (t + 1), P s)
    (hv : ∀ ζ ∈ verticalStrip 0 1, (∃ p, N ζ p ≠ ⊤) → ∀ p, ((points (v ζ)).count p : ℕ∞) = N ζ p)
    (hvc : ContinuousOn v (Icc 0 1 ×ℂ univ))
    (hvd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v (verticalStrip 0 1))
    (h0 : ∀ t : ℝ, v (t * I) ∈ torus fun j => range (b j))
    (h1 : ∀ t : ℝ, v (1 + t * I) ∈ torus fun j => range (a j)) {U : Set (SymmetricProductSpace S g)}
    (hU : U ∈ 𝓝 x) : ∀ᶠ t : ℝ in l, ∀ s ∈ Icc (0 : ℝ) 1, v (s + t * I) ∈ U := by
  obtain ⟨δ, hδ, h2⟩ := h.exists_forall_lower_mem hb (fun i => (hab i).2) hl hv hvc hvd h0 hU
  have h3 := h.halfTurn.exists_forall_lower_mem (v := fun ζ => v (1 - ζ)) ha
    (fun i => (hab i).1) (fun P hP => ?_) (fun ζ hζ => hv _ (mapsTo_one_sub hζ))
    (hvc.comp (by fun_prop) fun ζ hζ => ?_)
    (hvd.comp (mdifferentiableOn_iff_differentiableOn.2 (by fun_prop)) mapsTo_one_sub)
    (fun t => ?_) hU
  · obtain ⟨δ', hδ', h3⟩ := h3
    filter_upwards [h2, eventually_map.1 h3, h.eventually_map_mem hv hU (lt_min hδ hδ')]
      with t h4 h5 h6 s hs
    obtain h7 | h7 := le_total s δ
    · exact h4 s ⟨hs.1, h7⟩
    obtain h8 | h8 := le_total (1 - s) δ'
    · convert h5 (1 - s) ⟨by linarith [hs.2], h8⟩ using 2
      push_cast
      ring
    · exact h6 s ⟨(min_le_left _ _).trans h7, by linarith [min_le_right δ δ']⟩
  · refine eventually_map.2 ((hl (fun t => P (-t)) hP).mono fun t ht s hs => ?_)
    simpa using ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · refine ⟨⟨?_, ?_⟩, trivial⟩
    · simpa using hζ.1.2
    · simpa using hζ.1.1
  · convert h1 (-t) using 2
    push_cast
    ring

open Classical in
/-- **Curves over the strip** whose edges lie on the circles and whose ends are tuples of crossings
are holomorphic discs and finitely many copies of the surface. -/
theorem exists_disc_of_isSheetCurveAt [ConnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hab : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p, IsSheetCurveAt N (ζ, p))
    (h0 : ∀ (t : ℝ), ∀ p ∉ Manifold3.circleSet b, IsSheetCurveAt N (t * I, p) ∧
      ∀ᶠ q in 𝓝 ((t * I : ℂ), p), q.1.re < 0 → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤)
    (h1 : ∀ (t : ℝ), ∀ p ∉ Manifold3.circleSet a, IsSheetCurveAt N (1 + t * I, p) ∧
      ∀ᶠ q in 𝓝 ((1 + t * I : ℂ), p), 1 < q.1.re → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤)
    {x y : SymmetricProductSpace S g}
    (hxt : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hyt : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hNx : IsEndOf a b N atTop x) (hNy : IsEndOf a b N atBot y) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g),
      IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
      {ζ ∈ verticalStrip 0 1 | ∃ p, N ζ p = ⊤}.Finite ∧
      ∀ ζ ∈ verticalStrip 0 1, (∀ p, N ζ p ≠ ⊤) → ∀ p,
        ((points (stripForm u (ζ.re, ζ.im))).count p : ℕ∞) = N ζ p := by
  have hΩ : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage continuous_re
  obtain ⟨f, hfc, hfd, hfN, hf0, hf1⟩ := hNx.exists_continuousOn hxt ha hb hab h h0 h1
  -- the ends
  have hend {l : Filter ℝ} {z : SymmetricProductSpace S g} (h4 : IsEndOf a b N l z)
      (hl : ∀ P : ℝ → Prop, (∀ᶠ t in l, P t) → ∀ᶠ t in l, ∀ s ∈ Icc (t - 1) (t + 1), P s) :
      Tendsto f (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) (𝓝 z) := by
    refine tendsto_def.2 fun U hU => eventually_inf_principal.2 ?_
    have h5 := h4.eventually_forall_mem (v := fun ζ => f (ζ.re, ζ.im)) ha hb hab hl
      hfN (hfc.comp (by fun_prop) fun ζ hζ => hζ) hfd (fun t => by simpa using hf0 t) (fun t => by simpa using hf1 t) hU
    filter_upwards [h5.comap Prod.snd] with q hq hq'
    simpa using hq q.1 hq'.1
  obtain ⟨u, hu, huf⟩ := GLUB.exists_whitneyDisk_of_strip hfc
    (hend hNy fun P hP => ((tendsto_atBot_add_const_right atBot 1 tendsto_id).eventually
      (eventually_forall_le_atBot.2 hP)).mono fun t ht s hs => ht s hs.2)
    (hend hNx fun P hP => ((tendsto_atTop_add_const_right atTop (-1) tendsto_id).eventually
      (eventually_forall_ge_atTop.2 hP)).mono fun t ht s hs => ht s hs.1) hf0 hf1 hyt hxt
  have huv {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) : stripForm u (ζ.re, ζ.im) = f (ζ.re, ζ.im) :=
    huf _ ⟨⟨hζ.1.le, hζ.2.le⟩, trivial⟩
  refine ⟨u, hu, StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz =>
    (eventually_differentiableAt_chartAt_comp ?_ (mem_chart_source _ _)).mono fun w h4 => h4.2, ?_,
    fun ζ hζ hp p => huv hζ ▸ hfN ζ hζ ⟨p, hp p⟩ p⟩
  · have hmem {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : stripInv w ∈ verticalStrip 0 1 :=
      ⟨re_stripInv_pos (mem_ball_zero_iff.1 hw), re_stripInv_lt_one (mem_ball_zero_iff.1 hw)⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    refine (((hfd.mdifferentiableAt (hΩ.mem_nhds (hmem hw))).comp w
      (differentiableOn_stripInv.differentiableAt
        (isOpen_ball.mem_nhds hw)).mdifferentiableAt)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
    rw [Function.comp_apply, ← huv (hmem hw'), stripForm, re_add_im,
      stripMap_stripInv (mem_ball_zero_iff.1 hw')]
  · -- the pages
    obtain ⟨q, hq⟩ := (dense_compl_iUnion_range hb).nonempty
    obtain ⟨q', hq'⟩ := (dense_compl_iUnion_range ha).nonempty
    have hend' {l : Filter ℝ} {z : SymmetricProductSpace S g} (h4 : IsEndOf a b N l z) :
        ∀ᶠ t : ℝ in l, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ p, N (s + t * I) p ≠ ⊤ := by
      obtain ⟨δ, hδ, h5⟩ := h4.exists_lower {q}ᶜ isOpen_compl_singleton
        (subset_compl_singleton_iff.2 hq)
      obtain ⟨δ', hδ', h6⟩ := h4.exists_upper {q'}ᶜ isOpen_compl_singleton
        (subset_compl_singleton_iff.2 hq')
      filter_upwards [h5, h6, h4.eventually_mem univ univ_mem _ (lt_min hδ hδ')]
        with t h5 h6 h7 s hs
      obtain h8 | h8 := lt_or_ge s δ
      · exact ⟨q, by simp [h5 s ⟨hs.1, h8⟩ q]⟩
      obtain h9 | h9 := lt_or_ge (1 - δ') s
      · exact ⟨q', by simp [h6 s ⟨h9, hs.2⟩ q']⟩
      · obtain ⟨w, -, hw⟩ := h7 s ⟨(min_le_left _ _).trans h8, by linarith [min_le_right δ δ']⟩
        exact ⟨q, by simp [hw]⟩
    have hpage {ζ : ℂ} (hζ : ζ ∈ {ζ ∈ verticalStrip 0 1 | ∃ p, N ζ p = ⊤}) (p : S) :
        N ζ p = ⊤ := by
      by_contra hp
      obtain ⟨p', hp'⟩ := hζ.2
      exact ENat.natCast_ne_top _ ((hfN ζ hζ.1 ⟨p, hp⟩ p').trans hp')
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hend' hNx)
    obtain ⟨T', hT'⟩ := eventually_atBot.1 (hend' hNy)
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Icc 0 1 ×ℂ Icc T' T)) fun ζ hζ => by
        refine ⟨Ioo_subset_Icc_self hζ.1, ?_, ?_⟩
        · by_contra h4
          obtain ⟨p, hp⟩ := hT' ζ.im (not_le.1 h4).le ζ.re hζ.1
          exact hp (by rw [re_add_im, hpage hζ])
        · by_contra h4
          obtain ⟨p, hp⟩ := hT ζ.im (not_le.1 h4).le ζ.re hζ.1
          exact hp (by rw [re_add_im, hpage hζ])
    have hz' : ∀ᶠ σ in 𝓝[≠] z, ∃ p, N σ p ≠ ⊤ := by
      obtain h4 | h4 := hz.1.1.eq_or_lt
      · have h5 := eventually_eq_zero_of_isSheetCurveAt (isOpen_lt continuous_re continuous_const)
          (by simp [closure_setOfPred_re_lt]) isOpen_compl_singleton
          (subset_compl_singleton_iff.2 hq) (h0 z.im)
        rw [show z.im * I = z from Complex.ext (by simp [← h4]) (by simp)] at h5
        exact h5.mono fun σ hσ => ⟨q, by simp [hσ q]⟩
      obtain h5 | h5 := hz.1.2.eq_or_lt
      · have h6 := eventually_eq_zero_of_isSheetCurveAt (isOpen_lt continuous_const continuous_re)
          (by simp [closure_setOfPred_lt_re]) isOpen_compl_singleton
          (subset_compl_singleton_iff.2 hq') (h1 z.im)
        rw [show 1 + z.im * I = z from Complex.ext (by simp [h5]) (by simp)] at h6
        exact h6.mono fun σ hσ => ⟨q', by simp [hσ q']⟩
      · obtain ⟨d, w, -, h6, -⟩ := exists_tuple_of_isSheetCurveAt (h z ⟨h4, h5⟩)
        exact h6.mono fun σ hσ => ⟨q, hσ q ▸ ENat.natCast_ne_top _⟩
    obtain ⟨ζ, hζ, p, hp⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually hz').exists
    exact hp (hpage hζ p)

end FloerAnalysis
