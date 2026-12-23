/-
The collar of a curve along one β-circle.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Tautological
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves
import Canon.Lemmas.Complex.InverseHolomorphic
import Canon.Geometry.Manifold.RiemannSurface

/-!
# The collar of a curve along a β-circle

By strong boundary monotonicity the points of the boundary of a curve over one β-circle form a
line, which the height parametrises; it runs from the point of `x` on the circle to that of `y`.
The projection to the strip is invertible near each compact piece of it, so the curve has there a
collar parametrised by the strip, and on it the first projection is a curve into the surface.

## Main results

* `BorderedFloer.BetaCollar.exists_betaPath`, `BorderedFloer.BetaCollar.eventually_mem_top`:
  the line and its ends.
* `BorderedFloer.BetaCollar.exists_collar`: the collar.
* `BorderedFloer.BetaCollar.isSurfaceCurveOn_comp`: the curve on the collar.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Complex

noncomputable section

namespace BorderedFloer.BetaCollar

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

/-- A β-circle misses the puncture. -/
theorem puncture_notMem_beta (j : Fin H.genus) : H.puncture ∉ range (H.beta j) := fun h =>
  disjoint_left.1 (H.circle_spec.1 j).2 h H.endChart_spec.1

/-- The circle is compact in the surface. -/
theorem isClosed_range_beta (j : Fin H.genus) : IsClosed (range (H.beta j)) :=
  (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed

variable (h : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
include h

/-- The part of the source over a compact set of the strip is compact. -/
theorem isCompact_over {s : Set ℂ} (hs : IsCompact s) :
    IsCompact {q | q ∉ Pm ∪ Pp ∧ v q ∈ s} := by
  have := h.source.1
  have := h.source.2
  have hP : (Pm ∪ Pp).Finite := h.punctures.1.subset subset_union_left
  obtain ⟨B, hB⟩ := (hs.image continuous_im).isBounded.subset_closedBall 0
  refine IsClosed.isCompact (isClosed_of_closure_subset fun q hq => ?_)
  have hqP : q ∉ Pm ∪ Pp := by
    intro hq'
    have hne : ∀ᶠ r in 𝓝[≠] q, B < |(v r).im| := by
      rcases hq' with hq' | hq'
      · filter_upwards [(h.tendsto.1 q hq').eventually_lt_atBot (-|B|)] with r hr
        rw [abs_of_neg (by linarith [abs_nonneg B])]
        linarith [le_abs_self B]
      · filter_upwards [(h.tendsto.2 q hq').eventually_gt_atTop |B|] with r hr
        rw [abs_of_pos (by linarith [abs_nonneg B])]
        linarith [le_abs_self B]
    obtain ⟨O, hO, hOn⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hne
    obtain ⟨r, hrO, hr⟩ := mem_closure_iff_nhds.1 hq O hO
    have hrq : r ≠ q := fun e => hr.1 (e ▸ hq')
    have h1 : B < |(v r).im| := hOn ⟨hrO, hrq⟩
    have h2 := mem_closedBall_zero_iff.1 (hB (mem_image_of_mem im hr.2))
    rw [Real.norm_eq_abs] at h2
    linarith
  refine ⟨hqP, ?_⟩
  exact hs.isClosed.closure_subset ((h.continuous.2.continuousAt
    (hP.isClosed.isOpen_compl.mem_nhds hqP)).continuousWithinAt.mem_closure hq fun r hr => hr.2)

/-- A point over the line `0` is on the boundary. -/
theorem mem_boundary_of_re_eq_zero {q : X} (hre : (v q).re = 0) :
    q ∈ (𝓡∂ 2).boundary X := by
  have := h.source.2
  by_contra hb
  exact (h.isStripMap.re_mem_Ioo hb).1.ne' hre

/-- A point over the open strip is inside. -/
theorem mem_interior_of_re_mem_Ioo {q : X} (hq : q ∉ Pm ∪ Pp) (hre : (v q).re ∈ Ioo (0 : ℝ) 1) :
    q ∈ (𝓡∂ 2).interior X := by
  rw [← (𝓡∂ 2).compl_boundary]
  intro hb
  rcases h.isStripMap.boundary q hb hq with h0 | h1
  · exact hre.1.ne' h0
  · exact hre.2.ne h1

variable (j : Fin H.genus)

/-- **The line over a β-circle.** -/
theorem exists_betaPath :
    ∃ Q : ℝ → X, Continuous Q ∧ ∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * I ∧
      u (Q t) ∈ range (H.beta j) := by
  have := h.source.2
  choose Q hQ huniq using fun t : ℝ => (h.monotone t).1 j
  refine ⟨Q, continuous_iff_continuousAt.2 fun t => ?_, hQ⟩
  set C : Set X := {q | q ∉ Pm ∪ Pp ∧ v q ∈ Icc (0 : ℝ) 0 ×ℂ Icc (t - 1) (t + 1)} ∩
    u ⁻¹' range (H.beta j)
  have hC : IsCompact C := (isCompact_over h (isCompact_Icc.reProdIm isCompact_Icc)).inter_right
    ((isClosed_range_beta j).preimage h.continuous.1)
  have hmem : ∀ s ∈ Icc (t - 1) (t + 1), Q s ∈ C := fun s hs =>
    ⟨⟨(hQ s).1, mem_reProdIm.2 ⟨by simp [(hQ s).2.1], by simpa [(hQ s).2.1] using hs⟩⟩, (hQ s).2.2⟩
  have hval : ∀ s : ℝ, ∀ q ∈ C, (v q).im = s → q = Q s := fun s q hq hqs =>
    huniq s q ⟨hq.1.1, Complex.ext (by
      obtain ⟨h1, h2⟩ := (mem_reProdIm.1 hq.1.2).1
      simpa using le_antisymm h2 h1) (by simpa using hqs), hq.2⟩
  refine ((IsCompact.tendsto_nhds_of_unique_mapClusterPt hC ?_ fun q hq hqc => ?_))
  · filter_upwards [Icc_mem_nhds (show t - 1 < t by linarith) (lt_add_one t)] with s hs
      using hmem s hs
  · refine hval t q hq ?_
    have hc : ContinuousAt (fun r => (v r).im) q := continuous_im.continuousAt.comp
      (h.continuous.2.continuousAt ((h.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds
        hq.1.1))
    have := hqc.tendsto_comp hc.tendsto
    rw [show (fun r => (v r).im) ∘ Q = id from funext fun s => by simp [(hQ s).2.1]] at this
    exact eq_of_nhds_neBot (this.clusterPt.neBot : (𝓝 (v q).im ⊓ map id (𝓝 t)).NeBot) |>.trans rfl

/-- Far up the line over a β-circle is near the point of `y` on the circle. -/
theorem eventually_mem_top {Q : ℝ → X}
    (hQ : ∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * I ∧ u (Q t) ∈ range (H.beta j)) {η : H.Surface}
    (hη : η ∈ y.1 ∧ η ∈ range (H.beta j)) {N : Set H.Surface} (hN : N ∈ 𝓝 η) :
    ∀ᶠ t in atTop, u (Q t) ∈ N := by
  have := h.source.1
  have := h.source.2
  set K : Set X := u ⁻¹' (range (H.beta j) ∩ (interior N)ᶜ)
  have hK : IsCompact K := IsClosed.isCompact
    (((isClosed_range_beta j).inter isOpen_interior.isClosed_compl).preimage h.continuous.1)
  have key : ∀ p ∈ K, ∃ s ∈ 𝓝[K] p, ∀ᶠ t : ℝ in atTop, ∀ q ∈ s, q ∉ Pm ∪ Pp → (v q).im < t := by
    intro p hp
    by_cases hpP : p ∈ Pm ∪ Pp
    · rcases hpP with hpm | hpp
      · obtain ⟨O, hO, hOn⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
          ((h.tendsto.1 p hpm).eventually_lt_atBot 0)
        refine ⟨O, nhdsWithin_le_nhds hO, (eventually_gt_atTop 0).mono fun t ht q hq hqP => ?_⟩
        exact lt_trans (hOn ⟨hq, fun e => hqP (.inl ((mem_singleton_iff.1 e).symm ▸ hpm))⟩) ht
      · have h1 : u p ∈ y.1 := h.asymptotic.2.2 ▸ mem_image_of_mem u hpp
        have h2 : u p = η := (y.2.2.1 j).unique ⟨h1, hp.1⟩ hη
        exact absurd (h2 ▸ mem_interior_iff_mem_nhds.2 hN) hp.2
    · have hc : ContinuousAt (fun r => (v r).im) p := continuous_im.continuousAt.comp
        (h.continuous.2.continuousAt (((h.punctures.1.subset subset_union_left)).isClosed.isOpen_compl.mem_nhds hpP))
      refine ⟨{q | (v q).im < (v p).im + 1}, nhdsWithin_le_nhds
        (hc.eventually_lt continuousAt_const (lt_add_one _)), ?_⟩
      exact (eventually_gt_atTop ((v p).im + 1)).mono fun t ht q hq _ => lt_trans hq ht
  have hall : ∀ᶠ t : ℝ in atTop, ∀ q ∈ K, q ∉ Pm ∪ Pp → (v q).im < t := hK.induction_on
    (by simp) (fun s t hst ht => ht.mono fun a ha q hq => ha q (hst hq))
    (fun s t hs ht => (hs.and ht).mono fun a ha q hq => hq.elim (ha.1 q) (ha.2 q))
    key
  filter_upwards [hall] with t ht
  by_contra hn
  have := ht (Q t) ⟨(hQ t).2.2, fun hi => hn (interior_subset hi)⟩ (hQ t).1
  simp [(hQ t).2.1] at this

/-- Far down the line over a β-circle is near the point of `x` on the circle. -/
theorem eventually_mem_bot {Q : ℝ → X}
    (hQ : ∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * I ∧ u (Q t) ∈ range (H.beta j)) {ξ : H.Surface}
    (hξ : ξ ∈ x.1 ∧ ξ ∈ range (H.beta j)) {N : Set H.Surface} (hN : N ∈ 𝓝 ξ) :
    ∀ᶠ t in atBot, u (Q t) ∈ N := by
  have := h.source.1
  have := h.source.2
  set K : Set X := u ⁻¹' (range (H.beta j) ∩ (interior N)ᶜ)
  have hK : IsCompact K := IsClosed.isCompact
    (((isClosed_range_beta j).inter isOpen_interior.isClosed_compl).preimage h.continuous.1)
  have key : ∀ p ∈ K, ∃ s ∈ 𝓝[K] p, ∀ᶠ t : ℝ in atBot, ∀ q ∈ s, q ∉ Pm ∪ Pp → t < (v q).im := by
    intro p hp
    by_cases hpP : p ∈ Pm ∪ Pp
    · rcases hpP with hpm | hpp
      · have h1 : u p ∈ x.1 := h.asymptotic.1.2 ▸ mem_image_of_mem u hpm
        have h2 : u p = ξ := (x.2.2.1 j).unique ⟨h1, hp.1⟩ hξ
        exact absurd (h2 ▸ mem_interior_iff_mem_nhds.2 hN) hp.2
      · obtain ⟨O, hO, hOn⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
          ((h.tendsto.2 p hpp).eventually_gt_atTop 0)
        refine ⟨O, nhdsWithin_le_nhds hO, (eventually_lt_atBot 0).mono fun t ht q hq hqP => ?_⟩
        exact lt_trans ht (hOn ⟨hq, fun e => hqP (.inr ((mem_singleton_iff.1 e).symm ▸ hpp))⟩)
    · have hc : ContinuousAt (fun r => (v r).im) p := continuous_im.continuousAt.comp
        (h.continuous.2.continuousAt (((h.punctures.1.subset subset_union_left)).isClosed.isOpen_compl.mem_nhds hpP))
      refine ⟨{q | (v p).im - 1 < (v q).im}, nhdsWithin_le_nhds
        (continuousAt_const.eventually_lt hc (sub_one_lt _)), ?_⟩
      exact (eventually_lt_atBot ((v p).im - 1)).mono fun t ht q hq _ => lt_trans ht hq
  have hall : ∀ᶠ t : ℝ in atBot, ∀ q ∈ K, q ∉ Pm ∪ Pp → t < (v q).im := hK.induction_on
    (by simp) (fun s t hst ht => ht.mono fun a ha q hq => ha q (hst hq))
    (fun s t hs ht => (hs.and ht).mono fun a ha q hq => hq.elim (ha.1 q) (ha.2 q))
    key
  filter_upwards [hall] with t ht
  by_contra hn
  have := ht (Q t) ⟨(hQ t).2.2, fun hi => hn (interior_subset hi)⟩ (hQ t).1
  simp [(hQ t).2.1] at this

/-- Near a point over the line `0` the projection is injective and takes every nearby value of
the strip. -/
theorem exists_injOn_line {q : X} (hq : q ∉ Pm ∪ Pp) (hre : (v q).re = 0) {N : Set X}
    (hN : N ∈ 𝓝 q) :
    ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ InjOn v U ∧
      ∀ᶠ w in 𝓝 (v q), w.re ∈ Icc (0 : ℝ) 1 → ∃ p ∈ U, v p = w := by
  have := h.source.2
  have hs := h.isStripMap
  have hopen : IsOpen (Pm ∪ Pp)ᶜ := hs.finite.isClosed.isOpen_compl
  obtain ⟨N', hN'sub, hN'o, hqN'⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hopen.mem_nhds hq))
  obtain ⟨U, hU, hUo, hqU, hinj, hev⟩ := hs.isDiscMap.exists_injOn_of_mem_boundary
    hs.isNowhereConstant (mem_boundary_of_re_eq_zero h hre) (hN'o.mem_nhds hqN')
  have hclean : ∀ p ∈ U, p ∉ Pm ∪ Pp := fun p hp => (hN'sub (hU hp)).2
  refine ⟨U, fun p hp => (hN'sub (hU hp)).1, hUo, hqU, fun a ha b hb hab => hinj ha hb (by
    rw [StripCover.IsStripMap.completion_of_notMem (hclean a ha),
      StripCover.IsStripMap.completion_of_notMem (hclean b hb), hab]), ?_⟩
  rw [StripCover.IsStripMap.completion_of_notMem hq] at hev
  have hc : ContinuousAt StripCover.toDisc (v q) := by
    refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (hs.strip q hq)) <;> fun_prop
  filter_upwards [hc.eventually hev] with w hw hwre
  obtain ⟨p, hp, hpw⟩ := hw (StripCover.norm_toDisc_le hwre)
  exact ⟨p, hp, StripCover.toDisc_inj (hs.strip p (hclean p hp)) hwre
    ((StripCover.IsStripMap.completion_of_notMem (hclean p hp)).symm.trans hpw)⟩

/-- **The collar.**  Over a compact piece of the line the projection to the strip has an inverse
on a thin rectangle, which takes half open rectangles to open sets. -/
theorem exists_collar {Q : ℝ → X} (hQc : Continuous Q)
    (hQ : ∀ t : ℝ, Q t ∉ Pm ∪ Pp ∧ v (Q t) = t * I ∧ u (Q t) ∈ range (H.beta j)) (T : ℝ) :
    ∃ δ > 0, δ < 1 ∧ ∃ φ : ℂ → X, ContinuousOn φ (Icc 0 δ ×ℂ Icc (-T) T) ∧
      (∀ w ∈ Icc 0 δ ×ℂ Icc (-T) T, φ w ∉ Pm ∪ Pp ∧ v (φ w) = w) ∧
      (∀ t ∈ Icc (-T) T, φ (t * I) = Q t) ∧
      ∀ s : Set ℂ, IsOpen s → s ∩ {w | 0 ≤ w.re} ⊆ Icc 0 δ ×ℂ Icc (-T) T →
        IsOpen (φ '' (s ∩ {w | 0 ≤ w.re})) := by
  have := h.source.1
  have := h.source.2
  have hP : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  have hvc : ∀ q ∉ Pm ∪ Pp, ContinuousAt v q := fun q hq =>
    h.continuous.2.continuousAt (hP.mem_nhds hq)
  set L : Set X := Q '' Icc (-T) T
  have hL : IsCompact L := isCompact_Icc.image hQc
  have hLP : ∀ q ∈ L, q ∉ Pm ∪ Pp ∧ (v q).re = 0 := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨(hQ t).1, by simp [(hQ t).2.1]⟩
  have hinjL : InjOn v L := by
    rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ he
    rw [(hQ s).2.1, (hQ t).2.1] at he
    rw [show s = t by simpa using congrArg im he]
  obtain ⟨U₀, hU₀o, hLU₀, hU₀⟩ := hinjL.exists_isOpen_superset hL (fun q hq => hvc q (hLP q hq).1)
    fun q hq => by
      obtain ⟨U, -, hUo, hqU, hinj, -⟩ := exists_injOn_line h (hLP q hq).1 (hLP q hq).2 univ_mem
      exact ⟨U, hUo.mem_nhds hqU, hinj⟩
  obtain ⟨U', hU'o, hLU', hU'c⟩ := normal_exists_closure_subset hL.isClosed (hU₀o.inter hP)
    fun q hq => ⟨hLU₀ hq, (hLP q hq).1⟩
  -- every value of a thin rectangle is taken in `U'`
  have hev : ∀ t ∈ Icc (-T) T, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
      (z.1 : ℂ) + z.2 * I ∈ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 → ∃ p ∈ U', v p = w} := fun t ht => by
    obtain ⟨U, hUN, -, -, -, hev⟩ := exists_injOn_line h (hQ t).1 (by simp [(hQ t).2.1])
      (hU'o.mem_nhds (hLU' (mem_image_of_mem Q ht)))
    rw [(hQ t).2.1] at hev
    have hc : Tendsto (fun z : ℝ × ℝ => (z.1 : ℂ) + z.2 * I) (𝓝 (0, t)) (𝓝 (t * I)) := by
      have : Continuous fun z : ℝ × ℝ => (z.1 : ℂ) + z.2 * I := by fun_prop
      simpa using this.tendsto (0, t)
    filter_upwards [hc.eventually hev] with z hz hre
    obtain ⟨p, hp, hpw⟩ := hz hre
    exact ⟨p, hUN hp, hpw⟩
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := -T) (b := T)).eventually_forall_of_forall_eventually
      (P := fun (a b : ℝ) => (a : ℂ) + b * I ∈
        {w : ℂ | w.re ∈ Icc (0 : ℝ) 1 → ∃ p ∈ U', v p = w}) (x₀ := (0 : ℝ)) hev)
  set δ := min (δ₀ / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
  set R : Set ℂ := Icc 0 δ ×ℂ Icc (-T) T
  have hsurj : ∀ w ∈ R, ∃ p ∈ U', v p = w := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_reProdIm.1 hw
    have := hδ₀' (y := w.re) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h1]
      linarith [min_le_left (δ₀ / 2) (1 / 2)]) w.im h3
    rw [re_add_im] at this
    exact this ⟨h1, h2.trans ((min_le_right _ _).trans (by norm_num))⟩
  have : Nonempty X := ⟨Q 0⟩
  choose! φ hφU hφv using hsurj
  have hφC : ∀ w ∈ R, φ w ∈ U₀ ∧ φ w ∉ Pm ∪ Pp := fun w hw => hU'c (subset_closure (hφU w hw))
  have huniq : ∀ w ∈ R, ∀ p ∈ U₀, v p = w → p = φ w := fun w hw p hp hpw =>
    hU₀ hp (hφC w hw).1 (hpw.trans (hφv w hw).symm)
  refine ⟨δ, hδ, lt_of_le_of_lt (min_le_right _ _) (by norm_num), φ, fun w hw => ?_,
    fun w hw => ⟨(hφC w hw).2, hφv w hw⟩, fun t ht => ?_, fun s hs hsR => ?_⟩
  · have hC : IsCompact (closure U' ∩ {q | q ∉ Pm ∪ Pp ∧ v q ∈ R}) :=
      (isCompact_over h (isCompact_Icc.reProdIm isCompact_Icc)).inter_left isClosed_closure
    refine hC.tendsto_nhds_of_unique_mapClusterPt
      (eventually_nhdsWithin_of_forall fun z hz =>
        ⟨subset_closure (hφU z hz), (hφC z hz).2, by rw [hφv z hz]; exact hz⟩) fun q hq hqc => ?_
    refine huniq w hw q (hU'c hq.1).1 ?_
    have := hqc.tendsto_comp (hvc q hq.2.1).tendsto
    have heq : v ∘ φ =ᶠ[𝓝[R] w] id := eventually_nhdsWithin_of_forall hφv
    replace this : MapClusterPt (v q) (𝓝[R] w) id := by
      rwa [MapClusterPt, Filter.map_congr heq] at this
    exact eq_of_nhds_neBot (this.mono nhdsWithin_le_nhds : MapClusterPt (v q) (𝓝 w) id).clusterPt.neBot
  · refine (huniq _ ?_ _ (hLU₀ (mem_image_of_mem Q ht)) (hQ t).2.1).symm
    exact mem_reProdIm.2 ⟨by simp [hδ.le], by simpa using ht⟩
  · have he : φ '' (s ∩ {w | 0 ≤ w.re}) = U₀ ∩ ((Pm ∪ Pp)ᶜ ∩ v ⁻¹' s) := by
      ext q
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(hφC w (hsR hw)).1, (hφC w (hsR hw)).2, by
          show v (φ w) ∈ s
          rw [hφv w (hsR hw)]; exact hw.1⟩
      · rintro ⟨h1, h2, h3⟩
        have hw : v q ∈ s ∩ {w | 0 ≤ w.re} := ⟨h3, (h.strip q h2).1⟩
        exact ⟨v q, hw, (huniq _ (hsR hw) q h1 rfl).symm⟩
    rw [he]
    exact hU₀o.inter (h.continuous.2.isOpen_inter_preimage hP hs)

/-- **The curve on the collar.**  An inverse of the projection on an open set of the open strip
turns the first projection into a curve into the surface. -/
theorem isSurfaceCurveOn_comp (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (w : ℂ), w ≠ 0 →
      let w' : ℂ := J t a w
      0 < ((starRingEnd ℂ) w * w').im)
    {φ : ℂ → X} {s : Set ℂ} (hs : IsOpen s) (hsr : ∀ w ∈ s, w.re ∈ Ioo (0 : ℝ) 1)
    (hφ : ContinuousOn φ s) (hv : ∀ w ∈ s, φ w ∉ Pm ∪ Pp ∧ v (φ w) = w)
    (hφo : ∀ t ⊆ s, IsOpen t → IsOpen (φ '' t)) :
    CauchyTransform.IsSurfaceCurveOn J (u ∘ φ) id s := by
  have := h.source.2
  have hloc : ∀ w ∈ s, ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ φ) s w ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ φ) w I =
        J w.re (u (φ w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ φ) w (1 : ℂ)) := by
    intro w hw
    have hint : ∀ z ∈ s, φ z ∈ (𝓡∂ 2).interior X := fun z hz => by
      refine mem_interior_of_re_mem_Ioo h (hv z hz).1 ?_
      rw [(hv z hz).2]
      exact hsr z hz
    set e := chartAt (EuclideanHalfSpace 2) (φ w)
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
    set O := s ∩ φ ⁻¹' e.source
    have hO : IsOpen O := hφ.isOpen_inter_preimage hs e.open_source
    have hwO : w ∈ O := ⟨hw, mem_chart_source _ (φ w)⟩
    set G : ℂ → ℂ := fun z => EuclideanHalfSpace.toComplex (e (φ z)) with hG
    set U : ℂ → H.Surface := u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    set W : ℂ → ℂ := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    set A := BorderedRiemannSurface.insideTarget e ∩
      BorderedRiemannSurface.insideParam e ⁻¹' (φ '' O)
    have hA : IsOpen A := ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (BorderedRiemannSurface.continuousAt_insideParam hz.2).continuousWithinAt)
      (BorderedRiemannSurface.isOpen_insideTarget e) (hφo O inter_subset_left hO)
    have hGin : ∀ z ∈ O, G z ∈ BorderedRiemannSurface.insideTarget e ∧
        BorderedRiemannSurface.insideParam e (G z) = φ z := fun z hz =>
      ⟨BorderedRiemannSurface.toComplex_mem_insideTarget he hz.2 (hint z hz.1),
        BorderedRiemannSurface.insideParam_toComplex hz.2⟩
    have hWG : ∀ z ∈ O, W (G z) = z := fun z hz => by
      show v (BorderedRiemannSurface.insideParam e (G z)) = z
      rw [(hGin z hz).2, (hv z hz.1).2]
    have hGW : ∀ a ∈ A, W a ∈ O ∧ G (W a) = a := fun a ha => by
      obtain ⟨z, hz, hza⟩ := ha.2
      have hWa : W a = z := by
        show v (BorderedRiemannSurface.insideParam e a) = z
        rw [← hza, (hv z hz.1).2]
      refine ⟨hWa ▸ hz, ?_⟩
      rw [hWa, hG]
      simp only [hza, BorderedRiemannSurface.toComplex_insideParam ha.1]
    have hGc : ContinuousOn G O := EuclideanHalfSpace.continuous_toComplex.comp_continuousOn
      (e.continuousOn.comp (hφ.mono inter_subset_left) fun z hz => hz.2)
    have hGA : ∀ z ∈ O, G z ∈ A := fun z hz => ⟨(hGin z hz).1, z, hz, (hGin z hz).2.symm⟩
    have hbij : BijOn W A O := ⟨fun a ha => (hGW a ha).1,
      fun a ha b hb hab => by rw [← (hGW a ha).2, hab, (hGW b hb).2],
      fun z hz => ⟨G z, hGA z hz, hWG z hz⟩⟩
    have hGd : DifferentiableOn ℂ G O := Complex.differentiableOn_of_bijOn_of_invOn hA hO
      (((h.holomorphic e he).2.1).mono inter_subset_left) hbij
      ⟨fun a ha => (hGW a ha).2, hWG⟩ hGc
    have heq : u ∘ φ =ᶠ[𝓝 w] U ∘ G := by
      filter_upwards [hO.mem_nhds hwO] with z hz
      show u (φ z) = u (BorderedRiemannSurface.insideParam e (G z))
      rw [(hGin z hz).2]
    have hUs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U (G w) :=
      (h.holomorphic e he).1.contMDiffAt
        ((BorderedRiemannSurface.isOpen_insideTarget e).mem_nhds (hGin w hwO).1)
    have hGs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G w :=
      contMDiffAt_iff_contDiffAt.2
        ((hGd.analyticAt (hO.mem_nhds hwO)).contDiffAt.restrict_scalars ℝ)
    refine ⟨((hUs.comp w hGs).congr_of_eventuallyEq heq).contMDiffWithinAt, ?_⟩
    set c := deriv G w
    have hd : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ φ) w a =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (G w) (c * a : ℂ) := fun a => by
      rw [heq.mfderiv_eq, mfderiv_comp w (hUs.mdifferentiableAt (by simp))
        (hGs.mdifferentiableAt (by simp))]
      have hG' : HasFDerivAt G ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) w :=
        ((hGd.differentiableAt (hO.mem_nhds hwO)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (G w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G w a) = _
      rw [mfderiv_eq_fderiv, hG'.fderiv]
      congr 1
      show a • c = c * a
      rw [smul_eq_mul, mul_comm]
    have hJeq := (h.holomorphic e he).2.2 (G w) (hGin w hwO).1
    rw [show (v ∘ ⇑e.symm ∘ EuclideanHalfSpace.ofComplex) (G w) = w from hWG w hwO,
      show (u ∘ ⇑e.symm ∘ EuclideanHalfSpace.ofComplex) (G w) = u (φ w) from
        congrArg u (hGin w hwO).2] at hJeq
    rw [hd, hd, mul_one]
    set D := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (G w)
    have hlin : ∀ a : ℂ, D a = a.re • D (1 : ℂ) + a.im • D I := fun a => by
      conv_lhs => rw [show a = a.re • (1 : ℂ) + a.im • I by
        simp [Complex.real_smul, Complex.re_add_im]]
      exact (map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))
    have hJ2 : J w.re (u (φ w)) (J w.re (u (φ w)) (D (1 : ℂ))) = -D (1 : ℂ) :=
      hJ.1 _ (Ioo_subset_Icc_self (hsr w hw)) _ _
    have key : ∀ (F : Type) [AddCommGroup F] [Module ℝ F] (L : F →ₗ[ℝ] F) (P Q : F), Q = L P →
        L (L P) = -P → (c * I).re • P + (c * I).im • Q = L (c.re • P + c.im • Q) := by
      intro F _ _ L P Q hQ hLL
      subst hQ
      rw [map_add, map_smul, map_smul, hLL]
      simp only [mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_sub, add_zero]
      module
    exact ((hlin (c * I)).trans
      (key _ (J w.re (u (φ w))).toLinearMap _ _ hJeq hJ2)).trans (congrArg _ (hlin c).symm)
  exact ⟨hJ, hpos, hs, fun w hw => (hloc w hw).1, differentiableOn_id, hsr,
    fun w hw => (hloc w hw).2⟩

end BorderedFloer.BetaCollar
