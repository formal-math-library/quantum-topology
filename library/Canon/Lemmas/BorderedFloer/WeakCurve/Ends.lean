/-
The ends at `∓∞` of a weakly boundary monotone curve of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link

/-!
# The ends of a weakly boundary monotone curve

Far down, the points of a curve over a line of the strip are near its punctures at `-∞`, one near
each.  As every circle of the diagram is met once at each height, it contains the value of the curve
at just one of these punctures.  So the values at the punctures form a generalized generator, and
likewise at `+∞`.

## Main results

* `StripCover.IsStripMap.eventually_near_bot`, `StripCover.IsStripMap.eventually_near_top`: far down
  and far up a map to the strip is near its punctures.
* `BorderedFloer.AnalyticBorderedDiagram.IsCurve.exists_ends`: curves run between generalized
  generators.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace StripCover.IsStripMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {P Q : Set X} (hv : IsStripMap v P Q)
include hv

/-- Near an end of the strip the map is near the punctures there. -/
theorem eventually_near {O : Set X} (hO : IsOpen O) {c : ℂ} (hc : completion v P Q ⁻¹' {c} ⊆ O)
    {s : ℝ} {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => toDisc (s + t * Complex.I)) l (𝓝 c)) :
    ∀ᶠ t : ℝ in l, ∀ r ∉ P ∪ Q, v r = s + t * Complex.I → r ∈ O := by
  have hK : IsClosed (completion v P Q '' Oᶜ) :=
    (hO.isClosed_compl.isCompact.image hv.continuous_completion).isClosed
  filter_upwards [hl.eventually_mem (hK.isOpen_compl.mem_nhds fun ⟨r, hr, e⟩ => hr (hc e))]
    with t ht r hr hvr
  by_contra hrO
  exact ht ⟨r, hrO, by rw [completion_of_notMem hr, hvr]⟩

/-- Far down the map is near its punctures at the lower end. -/
theorem eventually_near_bot {O : Set X} (hO : IsOpen O) (hP : P ⊆ O) (s : ℝ) :
    ∀ᶠ t : ℝ in atBot, ∀ r ∉ P ∪ Q, v r = s + t * Complex.I → r ∈ O :=
  hv.eventually_near hO (fun _ hr => hP (hv.completion_eq_one_iff.1 hr))
    (tendsto_toDisc_atBot (tendsto_id.congr fun t => by simp))

/-- Far up the map is near its punctures at the upper end. -/
theorem eventually_near_top {O : Set X} (hO : IsOpen O) (hQ : Q ⊆ O) (s : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ r ∉ P ∪ Q, v r = s + t * Complex.I → r ∈ O :=
  hv.eventually_near hO (fun _ hr => hQ (hv.completion_eq_neg_one_iff.1 hr))
    (tendsto_toDisc_atTop (tendsto_id.congr fun t => by simp))

end StripCover.IsStripMap

namespace BorderedFloer.AnalyticBorderedDiagram

/-- Let the points over a line be near a set `P` far out, with one near each point of `P`, and let
them go to two disjoint closed sets, just one of them to the first.  Then just one point of `P` goes
to the first. -/
theorem existsUnique_end {X S : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    {u : X → S} (hu : Continuous u) {P : Set X} {fib : ℝ → Set X} {l : Filter ℝ} [l.NeBot]
    (h1 : ∀ q ∈ P, ∀ N ∈ 𝓝 q, ∀ᶠ t in l, ∃ r ∈ N, r ∈ fib t)
    (h2 : ∀ O, IsOpen O → P ⊆ O → ∀ᶠ t in l, fib t ⊆ O) {C D : Set S} (hC : IsClosed C)
    (hD : IsClosed D) (hCD : Disjoint C D) (h3 : ∀ t, ∃! r, r ∈ fib t ∧ u r ∈ C)
    (h4 : ∀ t, ∀ r ∈ fib t, u r ∈ C ∪ D) : ∃! q, q ∈ P ∧ u q ∈ C := by
  obtain ⟨q, hq, hqC⟩ : ∃ q ∈ P, u q ∈ C := by
    by_contra! h
    obtain ⟨t, ht⟩ := (h2 _ (hC.isOpen_compl.preimage hu) fun q hq => h q hq).exists
    obtain ⟨r, ⟨hr, hrC⟩, -⟩ := h3 t
    exact ht hr hrC
  refine ⟨q, ⟨hq, hqC⟩, fun q' ⟨hq', hqC'⟩ => by_contra fun hne => ?_⟩
  obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := t2_separation hne
  have hN : ∀ {p : X} {A : Set X}, IsOpen A → p ∈ A → u p ∈ C → A ∩ u ⁻¹' Dᶜ ∈ 𝓝 p :=
    fun hA hp hpC => (hA.inter (hD.isOpen_compl.preimage hu)).mem_nhds
      ⟨hp, disjoint_left.1 hCD hpC⟩
  obtain ⟨t, ⟨r, hr, hrt⟩, r', hr', hrt'⟩ :=
    ((h1 q' hq' _ (hN hA hqA hqC')).and (h1 q hq _ (hN hB hqB hqC))).exists
  exact disjoint_left.1 hAB hr.1 ((h3 t).unique ⟨hrt, (h4 t r hrt).resolve_right hr.2⟩
    ⟨hrt', (h4 t r' hrt').resolve_right hr'.2⟩ ▸ hr'.1)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.admissibleStructures} {S : DecoratedSource k}
  [ChartedSpace (EuclideanHalfSpace 2) S.Surface] {u : S.Surface → H.Surface} {v : S.Surface → ℂ}

/-- Punctures that are approached by the points over each line form a generalized generator. -/
theorem IsCurve.exists_end (h : H.IsCurve J S u v) {P : Set S.Surface} (hPE : Disjoint P S.east)
    {l : Filter ℝ} [l.NeBot]
    (h1 : ∀ q ∈ P, ∀ N ∈ 𝓝 q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ t : ℝ in l,
      ∃ r ∈ N, r ∉ S.minus ∪ S.plus ∧ v r = s + t * Complex.I)
    (h2 : ∀ O, IsOpen O → P ⊆ O → ∀ s : ℝ, ∀ᶠ t : ℝ in l, ∀ r ∉ S.minus ∪ S.plus,
      v r = s + t * Complex.I → r ∈ O) :
    ∃ x : H.GeneralizedGenerator, BijOn u P x.1 := by
  have hw := h.isWeakCurve
  have := hw.source.1
  have := hw.source.2
  have : T2Space S.Surface := BorderedRiemannSurface.toT2Space
  have hu := h.continuous.1
  have hfinite : ∀ {ι : Type} [Finite ι] {f : ι → Circle → H.Surface} {p : ι → Prop},
      (∀ i, Continuous (f i)) → IsClosed (⋃ i, ⋃ _ : p i, range (f i)) := fun hf =>
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
      (isCompact_range (hf i)).isClosed
  -- the two lines go to the curves
  have hbd : ∀ {r}, (v r).re = 0 ∨ (v r).re = 1 → r ∈ (𝓡∂ 2).boundary S.Surface := fun hr =>
    by_contra fun hb => by
      have := hw.isStripMap.re_mem_Ioo hb
      rcases hr with hr | hr <;> simp [hr] at this
  have hβ : ∀ t : ℝ, ∀ r ∉ S.minus ∪ S.plus, v r = (0 : ℝ) + t * Complex.I → u r ∈ H.betaSet := by
    intro t r hr hvr
    have hre : (v r).re = 0 := by simp [hvr]
    refine ((h.boundary r ⟨hbd (.inl hre), fun e => e.elim hr fun hE => ?_⟩).resolve_left
      fun e => ?_).2
    · exact zero_ne_one (hre.symm.trans (hw.re_east hE))
    · exact zero_ne_one (hre.symm.trans e.1)
  have hα : ∀ t : ℝ, ∀ r ∉ S.minus ∪ S.plus, v r = (1 : ℝ) + t * Complex.I →
      u r ∈ H.alphaSet := by
    intro t r hr hvr
    have hre : (v r).re = 1 := by simp [hvr]
    by_cases hE : r ∈ S.east
    · exact .inl (.inl ((h.eq_puncture_iff r).2 hE))
    · exact ((h.boundary r ⟨hbd (.inr hre), fun e => e.elim hr hE⟩).resolve_right
        fun e => zero_ne_one (e.1.symm.trans hre)).2
  have hclosed : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {F : Set H.Surface}, IsClosed F →
      (∀ t : ℝ, ∀ r ∉ S.minus ∪ S.plus, v r = s + t * Complex.I → u r ∈ F) →
      ∀ q ∈ P, u q ∈ F := by
    intro s hs F hF hr q hq
    by_contra hqF
    obtain ⟨t, r, hrF, hr', hvr⟩ :=
      (h1 q hq _ ((hF.isOpen_compl.preimage hu).mem_nhds hqF) s hs).exists
    exact hrF (hr t r hr' hvr)
  have key : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ {C D : Set H.Surface}, IsClosed C → IsClosed D →
      Disjoint C D →
      (∀ t : ℝ, ∃! q, q ∉ S.minus ∪ S.plus ∧ v q = s + t * Complex.I ∧ u q ∈ C) →
      (∀ t : ℝ, ∀ r ∉ S.minus ∪ S.plus, v r = s + t * Complex.I → u r ∈ C ∪ D) →
      ∃! q, q ∈ P ∧ u q ∈ C := fun hs C D hC hD hCD h3 h4 =>
    existsUnique_end hu (P := P) (l := l)
      (fib := fun t => {r | r ∉ S.minus ∪ S.plus ∧ v r = _ + t * Complex.I})
      (fun q hq N hN => h1 q hq N hN _ hs)
      (fun O hO hP => (h2 O hO hP _).mono fun t ht r hr => ht r hr.1 hr.2) hC hD hCD
      (fun t => by simpa only [mem_ofPred_eq, and_assoc] using h3 t) fun t r hr => h4 t r hr.1 hr.2
  have himage : ∀ {C : Set H.Surface}, (∃! q, q ∈ P ∧ u q ∈ C) → ∃! a, a ∈ u '' P ∧ a ∈ C := by
    rintro C ⟨q, ⟨hq, hqC⟩, hqu⟩
    refine ⟨u q, ⟨mem_image_of_mem u hq, hqC⟩, ?_⟩
    rintro _ ⟨⟨q', hq', rfl⟩, hqC'⟩
    rw [hqu q' ⟨hq', hqC'⟩]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hbeta : ∀ j, ∃! q, q ∈ P ∧ u q ∈ range (H.beta j) := fun j => by
    refine key h0 (isCompact_range (H.circle_spec.1 j).1.contMDiff.continuous).isClosed
      (hfinite (f := H.beta) (p := fun i => j ≠ i)
        fun i => (H.circle_spec.1 i).1.contMDiff.continuous)
      (disjoint_iUnion₂_right.2 fun i hi => H.circle_spec.2.2.1 hi)
      (fun t => by simpa using (h.monotone t).1 j) fun t r hr hvr => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hβ t r hr hvr)
    by_cases hji : j = i
    · exact .inl (hji ▸ hi)
    · exact .inr (mem_iUnion₂.2 ⟨i, hji, hi⟩)
  have halpha : ∀ i, ∃! q, q ∈ P ∧ u q ∈ range (H.alpha i) := fun i => by
    have hc := fun i => (H.circle_spec.2.1 i).1.contMDiff.continuous
    refine key h1' (isCompact_range (hc i)).isClosed
      ((isClosed_singleton (x := H.puncture)).union ((hfinite (f := H.alpha)
        (p := fun i' => i ≠ i') hc).union (hfinite (f := H.arc) (p := fun _ => True)
          fun i' => (H.arc_spec.1 i').1.continuous)))
      (disjoint_union_right.2 ⟨disjoint_singleton_right.2 fun e =>
          disjoint_left.1 (H.circle_spec.2.1 i).2 e H.endChart_spec.1,
        disjoint_union_right.2 ⟨disjoint_iUnion₂_right.2 fun i' hi => H.circle_spec.2.2.2 hi,
          disjoint_iUnion₂_right.2 fun i' _ => ((H.arc_spec.1 i').2.2.2 i).symm⟩⟩)
      (fun t => by simpa using (h.monotone t).2 i) fun t r hr hvr => ?_
    rcases hα t r hr hvr with (e | e) | e
    · exact .inr (.inl e)
    · obtain ⟨i', hi⟩ := mem_iUnion.1 e
      by_cases hii : i = i'
      · exact .inl (hii ▸ hi)
      · exact .inr (.inr (.inl (mem_iUnion₂.2 ⟨i', hii, hi⟩)))
    · obtain ⟨i', hi⟩ := mem_iUnion.1 e
      exact .inr (.inr (.inr (mem_iUnion₂.2 ⟨i', trivial, hi⟩)))
  have hb := hclosed h0 (DomainFiniteness.isClosed_betaSet H) hβ
  refine ⟨⟨u '' P, ?_, fun j => himage (hbeta j), fun i => himage (halpha i)⟩,
    mapsTo_image u P, fun q hq q' hq' e => ?_, Subset.rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨hclosed h1' (DomainFiniteness.isClosed_alphaSet H) hα q hq, fun e =>
      disjoint_left.1 hPE hq ((h.eq_puncture_iff q).1 e)⟩, hb q hq⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hb q hq)
    exact (hbeta j).unique ⟨hq, hj⟩ ⟨hq', e ▸ hj⟩

/-- **Curves run between generalized generators.**  The values of a curve at its punctures at `-∞`,
and those at its punctures at `+∞`, form a generalized generator. -/
theorem IsCurve.exists_ends (h : H.IsCurve J S u v) :
    ∃ x y : H.GeneralizedGenerator, BijOn u S.minus x.1 ∧ BijOn u S.plus y.1 := by
  have hw := h.isWeakCurve
  have := hw.source.1
  have := hw.source.2
  have hv := hw.isStripMap
  have hE := disjoint_union_left.1 S.label_spec.2.2
  obtain ⟨x, hx⟩ := h.exists_end hE.1 (l := atBot) (fun q hq N hN s hs => by
    obtain ⟨U, hU, -, -, -, R, hR⟩ := hv.exists_injOn_bot hq hN
    filter_upwards [eventually_lt_atBot R] with t ht
    obtain ⟨r, hr, hrP, hvr⟩ := hR (s + t * Complex.I) (by simpa using hs) (by simpa using ht)
    exact ⟨r, hU hr.1, hrP, hvr⟩) fun O hO hP s => hv.eventually_near_bot hO hP s
  obtain ⟨y, hy⟩ := h.exists_end hE.2 (l := atTop) (fun q hq N hN s hs => by
    obtain ⟨U, hU, -, -, -, R, hR⟩ := hv.exists_injOn_top hq hN
    filter_upwards [eventually_gt_atTop R] with t ht
    obtain ⟨r, hr, hrP, hvr⟩ := hR (s + t * Complex.I) (by simpa using hs) (by simpa using ht)
    exact ⟨r, hU hr.1, hrP, hvr⟩) fun O hO hP s => hv.eventually_near_top hO hP s
  exact ⟨x, y, hx, hy⟩

end BorderedFloer.AnalyticBorderedDiagram
