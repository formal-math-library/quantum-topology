/-
Weakly boundary monotone curves of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.RiemannSurface.StripCover

/-!
# Weakly boundary monotone curves

The second projection of a curve of a bordered diagram is a branched cover of the strip with as
many sheets as the genus: there are `g` punctures at each end, `g` points over each point of the
two lines, at most `g` over every point, and over `1 + i t` the points on the α-arcs and the
punctures at east infinity are together `k`.  A point on an arc continues to nearby heights on the
same arc, and just below a puncture at east infinity the curve meets the arc of the initial point
of the chord, just above it that of the final point.  For this the curve need not be embedded, and
it may meet an arc in several points at one height.

## Main definition

* `BorderedFloer.IsWeakCurve`: the data of a weakly boundary monotone curve.

## Main results

* `BorderedFloer.IsWeakCurve.isStripMap`: the projection to the strip.
* `BorderedFloer.IsWeakCurve.ncard_arc_add_east`: the points on the arcs at one height.
* `BorderedFloer.IsWeakCurve.eventually_exists_near`: continuation to nearby heights.
* `BorderedFloer.IsWeakCurve.eventually_exists_near_sides`: the two sides of one puncture.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A point of an arc other than the puncture is on no other α-curve, and has a neighbourhood
whose other points on the α-curves are the puncture or on the same arc. -/
theorem CurveArcs.eventually_mem_arc {i : Fin (2 * k)} {a : H.Surface} (ha : a ∈ range (H.arc i))
    (hp : a ≠ H.puncture) :
    ∀ᶠ b in 𝓝 a, b ∈ H.alphaSet → b ≠ H.puncture → b ∈ range (H.arc i) := by
  have hK : IsClosed ((⋃ l, range (H.alpha l)) ∪ ⋃ j : {j // j ≠ i}, range (H.arc j)) :=
    (isClosed_iUnion_of_finite fun l =>
      (isCompact_range (H.circle_spec.2.1 l).1.isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (H.arc_spec.1 j.1).1.continuous).isClosed)
  have ha' : a ∉ (⋃ l, range (H.alpha l)) ∪ ⋃ j : {j // j ≠ i}, range (H.arc j) := by
    rintro (h | h)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 l) ha hl
    · obtain ⟨⟨j, hj⟩, hja⟩ := mem_iUnion.1 h
      exact hp ((H.arc_spec.2 j i hj).subset ⟨hja, ha⟩)
  filter_upwards [hK.isOpen_compl.mem_nhds ha'] with b hb hbα hbp
  rcases hbα with (h | h) | h
  · exact absurd h hbp
  · exact absurd (Or.inl h) hb
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_contra hne
    have hji : j ≠ i := fun e => hne (e ▸ hj)
    exact hb (.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩))

/-- A point of the chart on the ray of an end is on the arc of that end. -/
theorem CurveOccupancy.mem_arc_of_polar {a : H.Surface} (ha : a ∈ H.endChart.source)
    {p : Fin (4 * k)}
    (h : H.endChart a = (‖H.endChart a‖ : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I)) :
    a ∈ range (H.arc (Z.matching p)) := by
  have hb : H.endChart a ∈ Metric.ball (0 : ℂ) 1 :=
    H.endChart_spec.2.2.1 ▸ H.endChart.map_source ha
  have := (H.arc_rays (Z.matching p) _ hb).2 (.inr ⟨p, rfl, h⟩)
  rwa [H.endChart.left_inv ha] at this

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

variable (H) in
/-- The data of a weakly boundary monotone curve, with any chords at its punctures at east
infinity: the conditions of `AnalyticBorderedDiagram.IsCurve` that do not name them. -/
structure IsWeakCurve (J : H.StructureFamily) (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) :
    Prop where
  /-- The source with its punctures filled in is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- Finitely many punctures of three kinds, on the boundary. -/
  punctures : (Pm ∪ Pp ∪ E).Finite ∧ Pm ∪ Pp ∪ E ⊆ (𝓡∂ 2).boundary X ∧
    Disjoint Pm Pp ∧ Disjoint (Pm ∪ Pp) E
  /-- The projections are continuous. -/
  continuous : Continuous u ∧ ContinuousOn v (Pm ∪ Pp)ᶜ
  /-- Inside, the curve is holomorphic. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    let U := u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))
  /-- The curve lies over the strip. -/
  strip : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ E
  /-- Properness at the punctures at `∓∞`. -/
  tendsto : (∀ q ∈ Pm, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ Pp, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  branchedCover : (∀ q c, ∃ r ∈ connectedComponent q \ (Pm ∪ Pp), v r ≠ c) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus
  /-- Weak boundary monotonicity: each α-circle is met once at every height. -/
  monotone : ∀ (t : ℝ) (i), ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)

namespace IsWeakCurve

variable {J : H.StructureFamily} {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-! ### The projection to the strip -/

/-- Off the other punctures a puncture at east infinity has a neighbourhood on which the curve is
in a given neighbourhood of the puncture. -/
theorem eventually_near_puncture (h : IsWeakCurve H J Pm Pp E u v) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture) {q : X} (hq : q ∈ E) :
    ∀ᶠ r in 𝓝 q, (r ∈ Pm ∪ Pp ∪ E → r = q) ∧ u r ∈ V := by
  have := h.source.2
  refine Filter.Eventually.and ?_ (h.continuous.1.continuousAt.eventually_mem
    (by rwa [(h.eq_puncture_iff q).2 hq]))
  have hfin : ((Pm ∪ Pp ∪ E) \ {q}).Finite := h.punctures.1.subset sdiff_subset
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h : q ∈ (Pm ∪ Pp ∪ E) \ {q} => h.2 rfl]
    with r hr hr'
  by_contra hne
  exact hr ⟨hr', hne⟩

/-- A puncture at east infinity lies over the line at `1`. -/
theorem re_east (h : IsWeakCurve H J Pm Pp E u v) {q : X} (hq : q ∈ E) : (v q).re = 1 := by
  have := h.source.2
  by_contra hne
  have hqP : q ∉ Pm ∪ Pp := fun h' => disjoint_left.1 h.punctures.2.2.2 h' hq
  have hv : ∀ᶠ r in 𝓝 q, (v r).re ≠ 1 := (Complex.continuous_re.continuousAt.comp
    (h.continuous.2.continuousAt ((h.punctures.1.subset subset_union_left
      ).isClosed.isOpen_compl.mem_nhds hqP))).eventually_ne hne
  obtain ⟨r, hr, e, -, x₀, h0, -, -, hmaps, hinj, hb, -⟩ :=
    EastInfinity.exists_halfDisc (h.punctures.2.1 (Or.inr hq)) (hv.and
      (h.eventually_near_puncture (H.endChart.open_source.mem_nhds H.endChart_spec.1) hq))
  have hD : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} := by
    refine ⟨?_, show (0 : ℝ) ≤ Complex.im ((r / 2 : ℝ) : ℂ) from (Complex.ofReal_im _).ge⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨h1, h2, h3⟩ := hmaps hD
  refine (h.boundary _ ⟨(hb _ hD).2 (Complex.ofReal_im _), fun h' => ?_⟩).elim
    (fun h' => h1 h'.1) fun h' => ?_
  · have h4 := hinj hD ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩ ((h2 h').trans h0.symm)
    exact (by positivity : r / 2 ≠ 0) (by exact_mod_cast h4)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h'.2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj h3

/-- The second projection is a map to the strip in the sense of `StripCover`. -/
theorem isStripMap (h : IsWeakCurve H J Pm Pp E u v) : StripCover.IsStripMap v Pm Pp := by
  have := h.source.1
  have := h.source.2
  exact StripCover.IsProperStripMap.isStripMap {
    finite := h.punctures.1.subset subset_union_left
    subset_boundary := subset_union_left.trans h.punctures.2.1
    disjoint := h.punctures.2.2.1
    continuousOn := h.continuous.2
    holomorphic := fun e he => (h.holomorphic e he).2.1
    strip := h.strip
    boundary := fun q hb hq => by
      by_cases hE : q ∈ E
      · exact .inr (h.re_east hE)
      · rcases h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩ with h1 | h1
        · exact .inr h1.1
        · exact .inl h1.1
    tendsto_bot := h.tendsto.1
    tendsto_top := h.tendsto.2 } h.branchedCover.1

/-- There are `g` punctures at each end, `g` points over each point of the two lines, and at most
`g` points over every point. -/
theorem ncard_punctures (h : IsWeakCurve H J Pm Pp E u v) :
    Pm.ncard = H.genus ∧ Pp.ncard = H.genus ∧
      (∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
        {q | q ∉ Pm ∪ Pp ∧ v q = w}.Finite ∧ {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard ≤ H.genus) ∧
      ∀ w : ℂ, w.re = 0 ∨ w.re = 1 → {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus := by
  have := h.source.1
  have := h.source.2
  obtain ⟨d, h1, h2, h3, h4, B, hB, h5⟩ := h.isStripMap.exists_degree
  obtain ⟨B', hB', h6⟩ := h.branchedCover.2
  have hd : d = H.genus := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (1 / 2 + t * Complex.I : ℂ) ∉ B ∪ B' := by
      have hinj : Function.Injective fun t : ℝ => (1 / 2 + t * Complex.I : ℂ) := fun a b hab => by
        simpa using hab
      exact ((hB.union hB').preimage hinj.injOn).infinite_compl.nonempty
    have hre : (1 / 2 + t * Complex.I : ℂ).re = 1 / 2 := by simp
    rw [← h5 _ (by rw [hre]; norm_num) fun h' => ht (.inl h'),
      h6 _ (by rw [hre]; norm_num) fun h' => ht (.inr h')]
  subst hd
  exact ⟨h1, h2, h3, h4⟩

/-- Over each point of the line at `1` the points on the α-arcs and the punctures at east infinity
are together `k`. -/
theorem ncard_arc_add_east (h : IsWeakCurve H J Pm Pp E u v) (t : ℝ) :
    {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)}.ncard +
      {q | q ∈ E ∧ v q = 1 + t * Complex.I}.ncard = k := by
  set w : ℂ := 1 + t * Complex.I with hw
  set F := {q | q ∉ Pm ∪ Pp ∧ v q = w} with hF
  have hre : w.re = 1 := by simp [hw]
  have hFfin : F.Finite := (h.ncard_punctures.2.2.1 w (by simp [hre])).1
  set C := {q | q ∉ Pm ∪ Pp ∧ v q = w ∧ u q ∈ ⋃ i, range (H.alpha i)} with hC
  set A := {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = w ∧ u q ∈ ⋃ i, range (H.arc i)} with hA
  set T := {q | q ∈ E ∧ v q = w} with hT
  have hEP : ∀ q ∈ E, q ∉ Pm ∪ Pp := fun q hq h' =>
    disjoint_left.1 h.punctures.2.2.2 h' hq
  have hp : H.puncture ∉ ⋃ i, range (H.alpha i) := fun hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi H.endChart_spec.1
  have hsplit : F = C ∪ (A ∪ T) := by
    refine subset_antisymm (fun q hq => ?_) ?_
    · by_cases hE : q ∈ E
      · exact .inr (.inr ⟨hE, hq.2⟩)
      have hb : q ∈ (𝓡∂ 2).boundary X := by
        have := h.source.2
        by_contra hb
        have := h.isStripMap.re_mem_Ioo hb
        rw [hq.2, hre] at this
        exact lt_irrefl _ this.2
      rcases h.boundary q ⟨hb, fun h' => h'.elim hq.1 hE⟩ with h1 | h1
      · rcases h1.2 with (h2 | h2) | h2
        · exact absurd ((h.eq_puncture_iff q).1 h2) hE
        · exact .inl ⟨hq.1, hq.2, h2⟩
        · exact .inr (.inl ⟨fun h' => h'.elim hq.1 hE, hq.2, h2⟩)
      · rw [hq.2, hre] at h1
        exact absurd h1.1 one_ne_zero
    · rintro q (hq | hq | hq)
      · exact ⟨hq.1, hq.2.1⟩
      · exact ⟨fun h' => hq.1 (.inl h'), hq.2.1⟩
      · exact ⟨hEP q hq.1, hq.2⟩
  have hCcard : C.ncard = H.alphaCount := by
    choose f hf hu using fun i => h.monotone t i
    have hCf : C = range f := by
      refine subset_antisymm (fun q hq => ?_) ?_
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hq.2.2
        exact ⟨i, (hu i q ⟨hq.1, hq.2.1, hi⟩).symm⟩
      · rintro _ ⟨i, rfl⟩
        exact ⟨(hf i).1, (hf i).2.1, mem_iUnion.2 ⟨i, (hf i).2.2⟩⟩
    rw [hCf, ← image_univ, InjOn.ncard_image, ncard_univ, Nat.card_fin]
    intro i _ j _ hij
    by_contra hne
    exact disjoint_left.1 (H.circle_spec.2.2.2 hne) (hf i).2.2 (hij ▸ (hf j).2.2)
  have hAT : Disjoint A T := disjoint_left.2 fun q hq hq' => hq.1 (.inr hq'.1)
  have hCAT : Disjoint C (A ∪ T) := disjoint_left.2 fun q hq hq' => by
    rcases hq' with hq' | hq'
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq.2.2
      obtain ⟨j, hj⟩ := mem_iUnion.1 hq'.2.2
      exact disjoint_left.1 ((H.arc_spec.1 j).2.2.2 i) hj hi
    · exact hp ((h.eq_puncture_iff q).2 hq'.1 ▸ hq.2.2)
  have hcard := h.ncard_punctures.2.2.2 w (.inr hre)
  rw [← hF, hsplit, ncard_union_eq hCAT (hFfin.subset (by rw [hsplit]; exact subset_union_left))
      (hFfin.subset (by rw [hsplit]; exact subset_union_right)),
    ncard_union_eq hAT (hFfin.subset (by rw [hsplit]; exact fun q hq => .inr (.inl hq)))
      (hFfin.subset (by rw [hsplit]; exact fun q hq => .inr (.inr hq))), hCcard] at hcard
  show A.ncard + T.ncard = k
  simp only [AnalyticBorderedDiagram.genus] at hcard
  omega

/-! ### Continuation along the line at one -/

/-- There are no punctures at east infinity over the other heights near a height. -/
theorem eventually_ne_east (h : IsWeakCurve H J Pm Pp E u v) (T : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] T, ∀ q ∈ E, v q ≠ 1 + t * Complex.I := by
  filter_upwards [(((h.punctures.1.subset subset_union_right).image fun q => (v q).im).sdiff
    (t := {T})).isClosed.isOpen_compl.mem_nhds (x := T) (by simp) |> mem_nhdsWithin_of_mem_nhds,
    self_mem_nhdsWithin] with t ht htT q hq hvq
  exact ht ⟨⟨q, hq, by simp [hvq]⟩, htT⟩

/-- Where the structure is split the curve is holomorphic in the chart at the puncture. -/
theorem differentiableAt_endChart_comp (h : IsWeakCurve H J Pm Pp E u v) {V : Set H.Surface}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (hzt : ofComplex z ∈ e.target) (hP : e.symm (ofComplex z) ∉ Pm ∪ Pp)
    (hV : u (e.symm (ofComplex z)) ∈ V)
    (hsrc : u (e.symm (ofComplex z)) ∈ H.endChart.source) :
    DifferentiableAt ℂ (H.endChart ∘ u ∘ e.symm ∘ ofComplex) z := by
  obtain ⟨hsm, -, hCR⟩ := h.holomorphic e he
  have hso : IsOpen {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (e.open_target.preimage continuous_ofComplex)
  exact EastInfinity.differentiableAt_endChart_comp_of_eq (J := J)
    (hsm.contMDiffAt (hso.mem_nhds ⟨hz, hzt⟩)) (hJ _ (h.strip _ hP) _ hV)
    (hCR z ⟨hz, hzt⟩) hsrc

/-- A point on an arc over `1 + i t` continues to nearby points on the same arc over the nearby
heights. -/
theorem eventually_exists_near (h : IsWeakCurve H J Pm Pp E u v) {t : ℝ} {i : Fin (2 * k)}
    {q : X} (hq : q ∉ Pm ∪ Pp ∪ E) (hvq : v q = 1 + t * Complex.I)
    (huq : u q ∈ range (H.arc i)) {M : Set X} (hM : M ∈ 𝓝 q) :
    ∀ᶠ t' : ℝ in 𝓝 t, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t' * Complex.I ∧
      u p ∈ range (H.arc i) := by
  have := h.source.2
  have hv := h.isStripMap
  have hf := hv.isDiscMap
  have hqPQ : q ∉ Pm ∪ Pp := fun h' => hq (.inl h')
  have hre : (v q).re = 1 := by simp [hvq]
  have hb : q ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    exact (hv.re_mem_Ioo hb).2.ne hre
  have hne : u q ≠ H.puncture := fun h' => hq (.inr ((h.eq_puncture_iff q).1 h'))
  have hN : u ⁻¹' {b | b ∈ H.alphaSet → b ≠ H.puncture → b ∈ range (H.arc i)} ∩
      ((Pm ∪ Pp ∪ E)ᶜ ∩ M) ∈ 𝓝 q :=
    inter_mem (h.continuous.1.continuousAt.preimage_mem_nhds (CurveArcs.eventually_mem_arc huq hne))
      (inter_mem (h.punctures.1.isClosed.isOpen_compl.mem_nhds hq) hM)
  obtain ⟨U, hUN, -, -, -, hev⟩ :=
    hf.exists_injOn_of_mem_boundary hv.isNowhereConstant hb hN
  rw [StripCover.IsStripMap.completion_of_notMem hqPQ, hvq] at hev
  have hline : ∀ s : ℝ, (1 + s * Complex.I).re = 1 := fun s => by simp
  have hc : ContinuousAt (fun s : ℝ => StripCover.toDisc (1 + s * Complex.I)) t := by
    refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (by simp [hline])) <;> fun_prop
  filter_upwards [hc.eventually hev] with t' ht'
  obtain ⟨p, hp, hpv⟩ := ht' (StripCover.norm_toDisc_of_line (.inr (hline t'))).le
  obtain ⟨hpu, hpP, hpM⟩ := hUN hp
  obtain ⟨hpPQ, hpw⟩ := (hv.completion_fibre (w := 1 + t' * Complex.I) (by simp [hline])).subset hpv
  refine ⟨p, hpM, hpP, hpw, hpu ?_ fun h' => hpP (.inr ((h.eq_puncture_iff p).1 h'))⟩
  have hpb : p ∈ (𝓡∂ 2).boundary X := by
    by_contra hpb
    exact (hv.re_mem_Ioo hpb).2.ne (by rw [hpw, hline])
  rcases h.boundary p ⟨hpb, hpP⟩ with h1 | h1
  · exact h1.2
  · rw [hpw, hline] at h1
    exact absurd h1.1 one_ne_zero

/-- **The two sides of a puncture.** Just above a puncture at east infinity with the chord `c` the
curve meets the arc of the final point of `c`, just below it that of the initial point, in any
given neighbourhood of the puncture. -/
theorem eventually_exists_near_sides (hc : IsWeakCurve H J Pm Pp E u v)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hch : H.HasChord u q c) {T : ℝ}
    (hT : v q = 1 + T * Complex.I) {M : Set X} (hM : M ∈ 𝓝 q) :
    (∀ᶠ t : ℝ in 𝓝[>] T, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t * Complex.I ∧
        u p ∈ range (H.arc (Z.matching c.2))) ∧
      ∀ᶠ t : ℝ in 𝓝[<] T, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t * Complex.I ∧
        u p ∈ range (H.arc (Z.matching c.1)) := by
  have := hc.source.2
  obtain ⟨hsrc₀, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hθends⟩ := hch
  have hVs : V ∩ H.endChart.source ∈ 𝓝 H.puncture :=
    inter_mem hV (H.endChart.open_source.mem_nhds hsrc₀)
  have hqb : q ∈ (𝓡∂ 2).boundary X := hc.punctures.2.1 (Or.inr hq)
  obtain ⟨r, hr, e, he, x₀, hψ⟩ := EastInfinity.exists_halfDisc hqb
    (inter_mem hU (inter_mem (hc.eventually_near_puncture hVs hq) hM))
  set D := Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hD
  set ψ := fun z : ℂ => e.symm (ofComplex (z + x₀)) with hψdef
  obtain ⟨hψ0, htarget, hψc, hψm, hψi, hψb, hψn⟩ := hψ
  have h0D : (0 : ℂ) ∈ D := ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hne : ∀ z ∈ D, z ≠ 0 → ψ z ≠ q := fun z hz hz0 h => hz0 (hψi hz h0D (h.trans hψ0.symm))
  have hsrc : ∀ z ∈ D, u (ψ z) ∈ H.endChart.source := fun z hz => (hψm hz).2.1.2.2
  have hpunct : ∀ z ∈ D, z ≠ 0 → ψ z ∉ Pm ∪ Pp ∪ E := fun z hz hz0 h =>
    hne z hz hz0 ((hψm hz).2.1.1 h)
  have hnpunct : ∀ z ∈ D, z ≠ 0 → u (ψ z) ≠ H.puncture := fun z hz hz0 h =>
    hpunct z hz hz0 (Or.inr ((hc.eq_puncture_iff _).1 h))
  have hπ := Real.pi_pos
  have ha1 := H.angle_spec.2 c.1
  have ha2 := H.angle_spec.2 c.2
  have hab : H.angle c.2 < H.angle c.1 := H.angle_spec.1 hlt
  set f := fun z => H.endChart (u (ψ z)) with hf
  have hnear := fun z hz hz0 => hθ (ψ z) ⟨(hψm (x := z) hz).1, hne z hz hz0⟩
  obtain ⟨ρ, φ, hρ, hρr, hφd, hφ0, hφ', hφs, hφf⟩ :=
    SectorPuncture.exists_sector_coordinate (f := f) (θ := fun z => θ (ψ z))
      (Φ := range H.angle) hr
      (H.endChart.continuousOn.comp (hc.continuous.1.comp_continuousOn hψc) hsrc)
      (fun z hz => by
        have hz' : z ∈ D := ⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩
        have hzne : z ≠ 0 := fun h => by simpa [h] using hz.2
        have hd := hc.differentiableAt_endChart_comp hJ he
          (show 0 < (z + x₀).im by simpa using hz.2) (htarget z hz')
          (fun h => hpunct z hz' hzne (Or.inl h)) (hψm hz').2.1.2.1 (hsrc z hz')
        exact (hd.comp z (differentiableAt_id.add_const (x₀ : ℂ))).differentiableWithinAt)
      (by simp [hf, hψ0, (hc.eq_puncture_iff q).2 hq, hctr])
      (fun z hz hz0 h => hnpunct z hz hz0
        (H.endChart.injOn (hsrc z hz) hsrc₀ (h.trans hctr.symm)))
      (hθc.comp (hψc.mono sdiff_subset) fun z hz => ⟨(hψm hz.1).1, hne z hz.1 hz.2⟩)
      (fun z hz hz0 => (hnear z hz hz0).2)
      (finite_range _)
      (fun z hz him hz0 => by
        have hzD : z ∈ D := ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩
        obtain ⟨hs, hpol, hI⟩ := hnear z hzD hz0
        have hmem : u (ψ z) ∈ H.alphaSet ∪ H.betaSet :=
          (hc.boundary _ ⟨(hψb z hzD).2 him, hpunct z hzD hz0⟩).imp And.right And.right
        obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves hs (hnpunct z hzD hz0) hmem
        refine ⟨p, (EastInfinity.eq_angle_of_exp_eq ⟨by linarith [hI.1, ha2.1],
          by linarith [hI.2, ha1.2]⟩ (mul_left_cancel₀ ?_ (hpol.symm.trans hp))).symm⟩
        simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
        exact fun h => hnpunct z hzD hz0 (H.endChart.injOn hs hsrc₀ (h.trans hctr.symm)))
      hab
      (fun δ hδ d hd => by
        obtain ⟨p, ⟨⟨⟨⟨z, hz, rfl⟩, -⟩, hpb⟩, hpq⟩, hθp⟩ := hθends
          (ψ '' (Metric.ball 0 (min δ r) ∩ {z | 0 ≤ z.im}))
          (hψn _ (lt_min hδ hr) (min_le_right _ _))
          (if d = H.angle c.2 then c.2 else c.1) (by split_ifs <;> simp)
        have hzD : z ∈ D := ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
        refine ⟨z, Metric.ball_subset_ball (min_le_left _ _) hz.1, (hψb z hzD).1 hpb,
          fun h => hpq (by simp [h, ← hψ0, hψdef]), ?_⟩
        simp only [hψdef] at hθp ⊢
        rw [hθp]
        rcases hd with rfl | rfl
        · rw [if_pos rfl]
        · rw [if_neg hab.ne'])
  -- the coordinate increases along the real line
  have hφreal : ∀ z ∈ Metric.ball (0 : ℂ) ρ, z.im = 0 → (φ z).im = 0 := fun z hz him => by
    have h1 := congrArg Complex.im (hφs z hz)
    rw [Complex.conj_eq_iff_im.2 him, Complex.conj_im] at h1
    linarith
  have hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), φ z = φ 0 := fun hev => hφ' (by
    rw [EventuallyEq.deriv_eq (f := fun _ => φ 0) hev, deriv_const])
  obtain ⟨a, ha, hd⟩ := RealLineReflection.deriv_pos_of_mapsTo (F := φ) (x := 0)
    (by simpa using hφd.analyticAt (Metric.ball_mem_nhds 0 hρ)) (by simp [hφ0])
    (by
      simp only [Complex.ofReal_zero]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz hi
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [hφ0]
      · exact (hφf z hz hi hz0).2.1)
    (by simpa using hnc)
  simp only [Complex.ofReal_zero] at hd
  have hsign : ∀ᶠ s : ℝ in 𝓝[≠] 0, 0 < s * (φ s).re := by
    have h1 : HasDerivAt (fun s : ℝ => (φ s).re) a 0 := by
      simpa using HasDerivAt.real_of_complex (z := (0 : ℝ)) (e := φ) (e' := (a : ℂ))
        (by simpa using hd)
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 h1).eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    simp only [slope, Complex.ofReal_zero, hφ0, Complex.zero_re, vsub_eq_sub, sub_zero,
      smul_eq_mul] at hs
    have := mul_pos hs (mul_self_pos.2 hs0)
    rwa [show s⁻¹ * (φ s).re * (s * s) = s * (φ s).re by field_simp] at this
  -- the height increases along the real line
  have hv := hc.isStripMap
  have hqP : q ∉ Pm ∪ Pp := fun h' => disjoint_left.1 hc.punctures.2.2.2 h' hq
  have hqe : q ∈ e.source := by
    rw [← hψ0]
    exact e.map_target (htarget 0 h0D)
  have hco : DiscBranchedCover.coord e q = x₀ := by
    have h1 := e.right_inv (htarget 0 h0D)
    rw [show e.symm (ofComplex (0 + x₀)) = q from hψ0] at h1
    rw [DiscBranchedCover.coord, h1, zero_add, toComplex_ofComplex (by simp)]
  obtain ⟨δ, hδ, hmono⟩ := hv.exists_strictMonoOn_boundary he hqe hqb hqP
  have hre : (v q).re = 1 := by simp [hT]
  set h := fun s : ℝ => (v (ψ s)).im with hh
  have hmono' : StrictMonoOn h (Ioo (-δ) δ) := by
    refine hmono.congr fun s _ => ?_
    simp only [hre, hh, hψdef, DiscBranchedCover.param, hco]
    ring_nf
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ s : ℝ, |s| < η → (s : ℂ) ∈ D ∧ (s : ℂ) ∈ Metric.ball (0 : ℂ) ρ ∧
      s ∈ Ioo (-δ) δ ∧ (s ≠ 0 → 0 < s * (φ s).re) := by
    obtain ⟨η₁, hη₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsign)
    refine ⟨min η₁ (min δ ρ), by positivity, fun s hs => ?_⟩
    obtain ⟨hs1, hs2, hs3⟩ : |s| < η₁ ∧ |s| < δ ∧ |s| < ρ := by
      simpa [lt_min_iff] using hs
    have hsb : (s : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by simpa using hs3
    exact ⟨⟨Metric.ball_subset_ball hρr hsb, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩, hsb,
      ⟨by linarith [(abs_lt.1 hs2).1], (abs_lt.1 hs2).2⟩,
      fun h0 => h₁ (by simpa using hs1) h0⟩
  have h0η : h 0 = T := by simp [hh, hψ0, hT]
  -- the point of the boundary with a given coordinate
  have hpoint : ∀ s : ℝ, |s| < η → s ≠ 0 →
      ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + (h s) * Complex.I ∧
        u p ∈ range (H.arc (if 0 < s then Z.matching c.2 else Z.matching c.1)) := by
    intro s hs hs0
    obtain ⟨hsD, hsρ, -, hsgn⟩ := hη' s hs
    have hs0' : (s : ℂ) ≠ 0 := by simp [hs0]
    have hb : ψ s ∈ (𝓡∂ 2).boundary X := (hψb _ hsD).2 (by simp)
    have hnp := hpunct _ hsD hs0'
    have hrev : (v (ψ s)).re = 1 := by
      rcases hc.boundary _ ⟨hb, hnp⟩ with h1 | h1
      · exact h1.1
      · exfalso
        obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves (hsrc _ hsD)
          (hnpunct _ hsD hs0') (.inr h1.2)
        obtain ⟨j, hj⟩ := mem_iUnion.1 h1.2
        exact disjoint_left.1 (H.circle_spec.1 j).2 hj (hsrc _ hsD)
    refine ⟨ψ s, (hψm hsD).2.2, hnp, Complex.ext (by simp [hrev]) (by simp [hh]), ?_⟩
    obtain ⟨hn0, hnim, hform⟩ := hφf _ hsρ (by simp) hs0'
    have hφim := hφreal _ hsρ (by simp)
    have hkey : ∀ d : Fin (4 * k), H.angle c.2 + (H.angle c.1 - H.angle c.2) / π *
        (SectorPuncture.upperLog (φ s)).im = H.angle d →
        u (ψ s) ∈ range (H.arc (Z.matching d)) := fun d hd' => by
      refine CurveOccupancy.mem_arc_of_polar (hsrc _ hsD) ?_
      rw [show H.endChart (u (ψ s)) = f s from rfl, hform, Complex.norm_exp, Complex.ofReal_exp,
        ← Complex.exp_add, ← hd']
      congr 1
      apply Complex.ext <;> simp
    rcases lt_or_gt_of_ne hs0 with hneg | hpos
    · rw [if_neg hneg.not_gt]
      refine hkey c.1 ?_
      rw [SectorPuncture.upperLog_im_of_neg hφim (by nlinarith [hsgn hs0])]
      field_simp
      ring
    · rw [if_pos hpos]
      refine hkey c.2 ?_
      rw [SectorPuncture.upperLog_im_of_pos hφim (by nlinarith [hsgn hs0]), mul_zero, add_zero]
  have hcont : ∀ s : ℝ, |s| < η → ContinuousAt h s := fun s hs => by
    obtain ⟨hsD, -, -, -⟩ := hη' s hs
    have hsP : ψ s ∉ Pm ∪ Pp := by
      rcases eq_or_ne (s : ℂ) 0 with h0 | h0
      · rw [h0, hψ0]
        exact hqP
      · exact fun h' => hpunct _ hsD h0 (.inl h')
    have h1 : ContinuousAt ψ (s : ℂ) := by
      have h2 : ContinuousAt (fun z : ℂ => ofComplex (z + x₀)) (s : ℂ) :=
        (continuous_ofComplex.comp (by fun_prop)).continuousAt
      exact (e.continuousAt_symm (htarget _ hsD)).comp_of_eq h2 rfl
    exact Complex.continuous_im.continuousAt.comp
      ((hc.continuous.2.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds hsP)).comp_of_eq
        (h1.comp Complex.continuous_ofReal.continuousAt) rfl)
  have hη2 : |η / 2| < η := by rw [abs_of_pos] <;> linarith
  constructor
  · have h1 : h 0 < h (η / 2) := hmono' (hη' 0 (by simpa using hη)).2.2.1
      (hη' _ hη2).2.2.1 (by linarith)
    rw [h0η] at h1
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo (f := h) (a := 0) (b := η / 2) (by linarith)
      (fun s hs => (hcont s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])).continuousWithinAt)
      (by rwa [h0η])
    simpa [hs.1] using hpoint s (by rw [abs_of_pos hs.1]; linarith [hs.2]) hs.1.ne'
  · have h1 : h (-(η / 2)) < h 0 := hmono' (hη' _ (by rwa [abs_neg])).2.2.1
      (hη' 0 (by simpa using hη)).2.2.1 (by linarith)
    rw [h0η] at h1
    filter_upwards [Ioo_mem_nhdsLT h1] with t ht
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo (f := h) (a := -(η / 2)) (b := 0) (by linarith)
      (fun s hs => (hcont s (by rw [abs_of_nonpos hs.2]; linarith [hs.1])).continuousWithinAt)
      (by rwa [h0η])
    simpa [hs.2.not_gt] using hpoint s (by rw [abs_of_neg hs.2]; linarith [hs.1]) hs.2.ne

end IsWeakCurve

end BorderedFloer
