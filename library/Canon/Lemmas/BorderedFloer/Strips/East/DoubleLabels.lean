/-
The curves of the diagram met along the boundary by the maps at two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleDiscReadings
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlue
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleInner
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSetup
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSheets
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedLabels
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroPerturbation

/-!
# The labels along the boundary at two merging sheets

Along the boundary the map of a family near that of a curve meets the curves of the diagram that
the curve meets, so over a small deformation it is strongly boundary monotone.  On the two sheets
of a pair of discs it keeps to the arcs of the ends of the two chords, and a small real correction
of the reading does not change them.  Over a point of the axis the double cover has one positive
and one negative preimage.

## Main definitions

* `BorderedFloer.Strips.East.MeetsSame`: two values meet the same curves over a line.
* `BorderedFloer.Strips.East.MeetsOnlyArc`: a value meets one arc and no other curve.

## Main results

* `BorderedFloer.Strips.CurveModel.eventually_meetsSame`: the labels of nearby families.
* `BorderedFloer.Strips.CurveModel.eventually_monotone`: their monotonicity.
* `BorderedFloer.Strips.East.DoublePair.meetsOnlyArc_sheet`: the arcs on the sheets.
* `BorderedFloer.Strips.East.DoublePair.eventually_meetsSame_outerCurve`: the old part.
* `BorderedFloer.Strips.East.exists_real_roots`: the preimages of a point of the axis.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace East

variable (H) in
/-- Two values over a point `c` meet the same curves of the line of `c`. -/
def MeetsSame (c : ℂ) (a a' : H.Surface) : Prop :=
  (c.re = 0 → ∀ j, (a ∈ range (H.beta j) ↔ a' ∈ range (H.beta j))) ∧
    (c.re = 1 → (∀ i, (a ∈ range (H.alpha i) ↔ a' ∈ range (H.alpha i))) ∧
      ∀ i, (a ∈ range (H.arc i) ↔ a' ∈ range (H.arc i)))

variable (H) in
/-- A value meets the arc `i₀` and no other curve of the diagram. -/
def MeetsOnlyArc (a : H.Surface) (i₀ : Fin (2 * k)) : Prop :=
  (∀ i, (a ∈ range (H.arc i) ↔ i = i₀)) ∧ (∀ i, a ∉ range (H.alpha i)) ∧
    ∀ j, a ∉ range (H.beta j)

/-- A point of the chart at the puncture on an arc meets only that arc. -/
theorem meetsOnlyArc_of_mem {a : H.Surface} (ha : a ∈ H.endChart.source) (hne : a ≠ H.puncture)
    {i₀ : Fin (2 * k)} (hi : a ∈ range (H.arc i₀)) : MeetsOnlyArc H a i₀ :=
  ⟨fun i => ⟨fun h => by_contra fun h' => hne ((H.arc_spec.2 i i₀ h').le ⟨h, hi⟩),
      fun h => h ▸ hi⟩,
    fun i h => disjoint_left.1 (H.circle_spec.2.1 i).2 h ha,
    fun j h => disjoint_left.1 (H.circle_spec.1 j).2 h ha⟩

/-- Two values on the same arc only meet the same curves. -/
theorem MeetsOnlyArc.meetsSame {a a' : H.Surface} {i₀ : Fin (2 * k)} (h : MeetsOnlyArc H a i₀)
    (h' : MeetsOnlyArc H a' i₀) (c : ℂ) : MeetsSame H c a a' :=
  ⟨fun _ j => iff_of_false (h.2.2 j) (h'.2.2 j),
    fun _ => ⟨fun i => iff_of_false (h.2.1 i) (h'.2.1 i), fun i => (h.1 i).trans (h'.1 i).symm⟩⟩

/-- Equal values meet the same curves. -/
theorem meetsSame_of_eq {a a' : H.Surface} (h : a = a') (c : ℂ) : MeetsSame H c a a' :=
  ⟨fun _ _ => h ▸ Iff.rfl, fun _ => ⟨fun _ => h ▸ Iff.rfl, fun _ => h ▸ Iff.rfl⟩⟩

/-- **The preimages of a point of the axis**: one positive and one negative. -/
theorem exists_real_roots {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (w : ℝ) :
    ∃ a c : ℝ, 0 < a ∧ c < 0 ∧
      {z : ℂ | 0 ≤ z.im ∧ z ≠ 0 ∧ doubleCover p q z = w} = {(a : ℂ), (c : ℂ)} ∧
      (0 < w → p < a ∧ -q < c) ∧ (w < 0 → a < p ∧ c < -q) ∧ (w = 0 → a = p ∧ c = -q) := by
  set m := w + p - q
  set d := √(m ^ 2 + 4 * (p * q))
  have hd : d * d = m ^ 2 + 4 * (p * q) := Real.mul_self_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hmd : |m| < d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos hp hq])
  obtain ⟨hm1, hm2⟩ := abs_lt.1 hmd
  have ha : 0 < (m + d) / 2 := by linarith
  have hc : (m - d) / 2 < 0 := by linarith
  -- the two roots of the quadratic equation
  have hfac : ∀ x : ℝ, x ≠ 0 →
      (x + (q - p) - p * q / x = w ↔ x = (m + d) / 2 ∨ x = (m - d) / 2) := fun x hx => by
    have h : x * (x + (q - p) - p * q / x - w) =
        (x - (m + d) / 2) * (x - (m - d) / 2) := by
      field_simp
      linear_combination (1 : ℝ) * hd
    rw [← sub_eq_zero, ← mul_right_inj' hx, mul_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hval : ∀ x : ℝ, doubleCover p q (x : ℂ) = ((x + (q - p) - p * q / x : ℝ) : ℂ) := fun x => by
    simp [doubleCover]
  have hsign : ∀ x : ℝ, x ≠ 0 → x + (q - p) - p * q / x = w → w * x = (x - p) * (x + q) := by
    intro x hx h
    rw [← h]
    field_simp
    ring
  have hA := hsign _ ha.ne' ((hfac _ ha.ne').2 (.inl rfl))
  have hC := hsign _ hc.ne ((hfac _ hc.ne).2 (.inr rfl))
  refine ⟨(m + d) / 2, (m - d) / 2, ha, hc, ?_, fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · ext z
    refine ⟨fun ⟨_, hz, he⟩ => ?_, ?_⟩
    · have h := doubleCover_im p q z
      have h0 : 0 < 1 + p * q / Complex.normSq z :=
        add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_pos hp hq).le (Complex.normSq_nonneg z))
      rw [he, Complex.ofReal_im] at h
      have him : z.im = 0 := (mul_eq_zero.1 h.symm).resolve_right h0.ne'
      have hre : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      rw [hre, hval, Complex.ofReal_inj] at he
      rcases (hfac _ fun e => hz (by rw [hre, e, Complex.ofReal_zero])).1 he with e | e
      · exact .inl (by rw [hre, e])
      · exact .inr (by rw [mem_singleton_iff, hre, e])
    · rintro (rfl | rfl)
      · exact ⟨by simp, Complex.ofReal_ne_zero.2 ha.ne',
          by rw [hval, (hfac _ ha.ne').2 (.inl rfl)]⟩
      · exact ⟨by simp, Complex.ofReal_ne_zero.2 hc.ne,
          by rw [hval, (hfac _ hc.ne).2 (.inr rfl)]⟩
  · exact ⟨by nlinarith [mul_pos hw ha], by nlinarith [mul_neg_of_pos_of_neg hw hc]⟩
  · exact ⟨by nlinarith [mul_neg_of_neg_of_pos hw ha],
      by nlinarith [mul_pos_of_neg_of_neg hw hc]⟩
  · rw [hw, zero_mul] at hA hC
    exact ⟨by nlinarith, by nlinarith⟩

end East

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace CurveModel

open Linear East

variable (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **Nearby families meet the curves that the curve meets.** -/
theorem eventually_meetsSame (hdisj : Disjoint (Pm ∪ Pp) E) (hu : Continuous u)
    (heq : ∀ q, u q = H.puncture ↔ q ∈ E) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu₀ : M.curve η₀ = u) :
    ∀ᶠ η in 𝓝 η₀, ∀ q ∉ Pm ∪ Pp, MeetsSame H (v q) (M.curve η q) (u q) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hη₀' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c' :=
    fun i x => ((hη₀ i x).trans (le_max_left c 0)).trans hc'.le
  have hle : ∀ᶠ η in 𝓝 η₀, ∀ i x,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c' :=
    M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
      fun i x => (hη₀ i x).trans (le_max_left c 0)
  suffices h : ∀ q, ∀ᶠ a : (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 (η₀, q),
      a.2 ∉ Pm ∪ Pp → MeetsSame H (v a.2) (M.curve a.1 a.2) (u a.2) by
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun η q => q ∉ Pm ∪ Pp → MeetsSame H (v q) (M.curve η q) (u q))
      fun q _ => h q] with η hη q hq using hη q (mem_univ q) hq
  intro q
  have hinner : ∀ r : X, r ∉ (𝓡∂ 2).boundary X → ∀ a a', MeetsSame H (v r) a a' := fun r hr a a' =>
    ⟨fun h0 => absurd h0 (hv.re_mem_Ioo hr).1.ne', fun h1 => absurd h1 (hv.re_mem_Ioo hr).2.ne⟩
  have hboundary : ∀ᶠ a : (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 (η₀, q),
      a.2 ∉ Pm ∪ Pp → a.2 ∈ (𝓡∂ 2).boundary X → a.2 ∉ E → M.curve a.1 a.2 ≠ H.puncture ∧
        (((v a.2).re = 1 ∧ M.curve a.1 a.2 ∈ H.alphaSet ∧ u a.2 ∈ H.alphaSet) ∨
          ((v a.2).re = 0 ∧ M.curve a.1 a.2 ∈ H.betaSet ∧ u a.2 ∈ H.betaSet)) := by
    filter_upwards [continuousAt_fst.eventually hle] with a ha hP hb hE
    obtain ⟨hp₀, hbd₀⟩ := M.curve_facts hv hbd hp' hδ hc'δ ha
    refine ⟨fun h => hE ((hp₀ a.2).1 h), ?_⟩
    rcases hbd₀ a.2 ⟨hb, fun h => h.elim hP hE⟩ with h | h <;>
      rcases hbd a.2 ⟨hb, fun h => h.elim hP hE⟩ with h' | h'
    exacts [.inl ⟨h.1, h.2, h'.2⟩, absurd (h.1.symm.trans h'.1) one_ne_zero,
      absurd (h.1.symm.trans h'.1) zero_ne_one, .inr ⟨h.1, h.2, h'.2⟩]
  have heast : ∀ᶠ a : (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 (η₀, q),
      a.2 ∈ E → M.curve a.1 a.2 = u a.2 := by
    filter_upwards [continuousAt_fst.eventually hle] with a ha hE
    rw [(heq a.2).2 hE, ((M.curve_facts hv hbd hp' hδ hc'δ ha).1 a.2).2 hE]
  by_cases hq : u q = H.puncture
  · -- near a puncture at east infinity
    obtain ⟨d, hd, -, hray⟩ := exists_ray_of_exp H
    have hclose : ∀ᶠ a : (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 (η₀, q),
        ∃ w : ℂ, ‖w‖ < d ∧ M.curve a.1 a.2 ∈ H.endChart.source ∧
          H.endChart (M.curve a.1 a.2) = H.endChart (u a.2) * Complex.exp w := by
      by_contra hnot
      obtain ⟨a, ha, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (((continuous_fst.tendsto (η₀, q)).comp ha).eventually hle)
      have hsnd : Tendsto (fun n => (a (n + N)).2) atTop (𝓝 q) :=
        ((continuous_snd.tendsto (η₀, q)).comp ha).comp (tendsto_add_atTop_nat N)
      have h := M.isExpNear_curve hv hbd hdisj hp hp' hδ hc'δ hη₀' hu₀
        (η := fun n => (a (n + N)).1)
        (((continuous_fst.tendsto (η₀, q)).comp ha).comp (tendsto_add_atTop_nat N))
        (fun n => hN (n + N) (Nat.le_add_left N n)) q ((heq q).1 hq) d hd
      obtain ⟨n, hn⟩ := ((tendsto_id.prodMk hsnd).eventually h).exists
      exact hbad (n + N) hn
    filter_upwards [hclose, hboundary, heast,
      (hu.tendsto q).comp (continuous_snd.tendsto (η₀, q)) |>.eventually
        (H.endChart.open_source.mem_nhds (hq ▸ H.endChart_spec.1))]
      with a ⟨w, hw, hs, he⟩ hB hE hsu hP
    by_cases hb : a.2 ∈ (𝓡∂ 2).boundary X
    swap
    · exact hinner _ hb _ _
    by_cases haE : a.2 ∈ E
    · exact meetsSame_of_eq (hE haE) _
    obtain ⟨-, h | h⟩ := hB hP hb haE
    · obtain ⟨-, harc⟩ := hray (u a.2) (M.curve a.1 a.2) w hw hsu hs
        (fun e => haE ((heq _).1 e)) (.inl h.2.2) (.inl h.2.1) he
      exact ⟨fun e => absurd (e.symm.trans h.1) zero_ne_one, fun _ => ⟨fun i => iff_of_false
        (fun e => disjoint_left.1 (H.circle_spec.2.1 i).2 e hs)
        fun e => disjoint_left.1 (H.circle_spec.2.1 i).2 e hsu, harc⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h.2.2
      exact absurd hsu (disjoint_left.1 (H.circle_spec.1 j).2 hj)
  · -- elsewhere the two values are near one
    have hpair : Tendsto (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
        (M.curve a.1 a.2, u a.2)) (𝓝 (η₀, q)) (𝓝 (u q, u q)) := by
      refine Tendsto.prodMk_nhds ?_ ((hu.tendsto q).comp (continuous_snd.tendsto (η₀, q)))
      have h := (M.continuousAt_curve hv hbd hp hp' hδ hc'δ hη₀' q).tendsto
      rwa [hu₀] at h
    filter_upwards [hboundary, heast, hpair.eventually (eventually_mem_iff_of_isClosed
        (K := fun s => range (DomainFiniteness.alphaCurve H s))
        (fun s => (isCompact_range (DomainFiniteness.alphaCurve_spec H s).1.continuous).isClosed)
        fun _ _ => DomainFiniteness.eq_of_mem_range_alphaCurve H hq),
      hpair.eventually (eventually_mem_iff_of_isClosed (K := fun j => range (H.beta j))
        (fun j => (isCompact_range (H.circle_spec.1 j).1.contMDiff.continuous).isClosed)
        fun j j' h h' => by_contra fun hne => disjoint_left.1 (H.circle_spec.2.2.1 hne) h h'),
      ((hu.tendsto q).comp (continuous_snd.tendsto (η₀, q))).eventually_ne hq]
      with a hB hE hα hβ hne hP
    by_cases hb : a.2 ∈ (𝓡∂ 2).boundary X
    swap
    · exact hinner _ hb _ _
    by_cases haE : a.2 ∈ E
    · exact meetsSame_of_eq (hE haE) _
    obtain ⟨hne', h | h⟩ := hB hP hb haE
    · have := hα (DomainFiniteness.exists_alphaCurve H h.2.1 hne')
        (DomainFiniteness.exists_alphaCurve H h.2.2 hne)
      exact ⟨fun e => absurd (e.symm.trans h.1) zero_ne_one,
        fun _ => ⟨fun i => this (.inl i), fun i => this (.inr i)⟩⟩
    · exact ⟨fun _ => hβ (mem_iUnion.1 h.2.1) (mem_iUnion.1 h.2.2),
        fun e => absurd (h.1.symm.trans e) zero_ne_one⟩

/-- **Nearby families are strongly boundary monotone** over small deformations. -/
theorem eventually_monotone (hdisj : Disjoint (Pm ∪ Pp) E) (hu : Continuous u)
    (heq : ∀ q, u q = H.puncture ↔ q ∈ E) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hmono : ∀ t : ℝ,
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
        u q ∈ range (H.arc i)}.Subsingleton) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu₀ : M.curve η₀ = u) :
      ∀ᶠ a : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) in 𝓝 (0, η₀),
        ∀ t : ℝ,
          (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ M.data.deform a.1 q = t * Complex.I ∧
            M.curve a.2 q ∈ range (H.beta j)) ∧
          (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ M.data.deform a.1 q = 1 + t * Complex.I ∧
            M.curve a.2 q ∈ range (H.alpha i)) ∧
          ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ M.data.deform a.1 q = 1 + t * Complex.I ∧
            M.curve a.2 q ∈ range (H.arc i)}.Subsingleton := by
  filter_upwards [continuousAt_snd.eventually
    (M.eventually_meetsSame hv hbd hdisj hu heq hp hp' hδ hc hη₀ hu₀),
    continuousAt_fst.eventually (M.data.eventually_exists_height hv)] with a hlab hht t
  obtain ⟨t₁, ht₁⟩ := hht 0 (.inl rfl) t
  obtain ⟨t₂, ht₂⟩ := hht 1 (.inr rfl) t
  simp only [Complex.ofReal_zero, zero_add] at ht₁
  simp only [Complex.ofReal_one] at ht₂
  refine ⟨fun j => (existsUnique_congr fun q => and_congr_right fun hq => ?_).1
      ((hmono t₁).1 j),
    fun i => (existsUnique_congr fun q => and_congr_right fun hq => ?_).1 ((hmono t₂).2.1 i),
    fun i => ?_⟩
  · rw [ht₁ q hq]
    exact and_congr_right fun h => ((hlab q hq).1 (by simp [h]) j).symm
  · rw [ht₂ q hq]
    exact and_congr_right fun h => (((hlab q hq).2 (by simp [h])).1 i).symm
  · rintro q ⟨hq, hd, hi⟩ q' ⟨hq', hd', hi'⟩
    have h1 := (ht₂ q fun h => hq (.inl h)).1 hd
    have h2 := (ht₂ q' fun h => hq' (.inl h)).1 hd'
    exact (hmono t₂).2.2 i
      ⟨hq, h1, (((hlab q fun h => hq (.inl h)).2 (by simp [h1])).2 i).1 hi⟩
      ⟨hq', h2, (((hlab q' fun h => hq' (.inl h)).2 (by simp [h2])).2 i).1 hi'⟩

end CurveModel

namespace East.DoublePair

open Linear

variable {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  {cs : Bool → Fin (4 * k) × Fin (4 * k)}

/-- **The arcs on the sheets**: a real logarithm on the axis of a sheet keeps to the arc of the
final point of the chord above the centre and to that of the initial point below. -/
theorem meetsOnlyArc_sheet {σ τ : Finset (Fin (4 * k) × Fin (4 * k))} (hD : D.HasChords σ τ cs)
    (l : Bool) {x : ℝ} (hx : x ≠ 0) (hxr : |x| < D.radius) {ζ : ℂ} (hζ : ζ.im = 0)
    (hζr : ‖ζ‖ < M.radius) :
    MeetsOnlyArc H (H.endChart.symm (H.endChart (M.centre (D.sheet l x)) * Complex.exp ζ))
      (Z.matching (if 0 < x then (cs l).2 else (cs l).1)) := by
  have hxm : (x : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨by simpa using hxr, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩
  have hd := D.spec l
  obtain ⟨hm, -, -⟩ := D.sheet_spec l hxm
  have hn := M.cover.mem_nbhd hm.1
  have hi : ¬ Disjoint (M.cover.nbhd (D.chart l)) E :=
    not_disjoint_iff.2 ⟨_, hd.puncture.2.1, hd.puncture.1⟩
  have hnorm : ‖scalarEquiv.symm ζ‖ < M.radius := by
    rw [pi_norm_lt_iff M.radius_pos]
    intro i
    rwa [Fin.eq_zero i, ← scalarEquiv_apply (scalarEquiv.symm ζ),
      ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨ht, -⟩ := M.east_value hi hn hnorm
  rw [ContinuousLinearEquiv.apply_symm_apply] at ht
  obtain ⟨hA, hexp⟩ : (H.angle (cs l).2 = if l then D.angle
        else D.angle + (D.left - D.lower) * π) ∧
      exponent H (cs l) = if l then D.left + D.right - D.lower else D.lower := by
    cases l
    · exact ⟨hD.angle_eq.2.symm, hD.exponent_sheet.2⟩
    · exact ⟨hD.angle_eq.1.symm, hD.exponent_sheet.1⟩
  have hval := hd.value _ (planePoint_mem hxm)
  rw [planePoint, edgeCoord_eastPoint, ← planePoint] at hval
  change H.endChart (M.centre (D.sheet l x)) = _ at hval
  rw [← hA, ← hexp, upperPower_of_ne _ (Complex.ofReal_ne_zero.2 hx), ← Complex.exp_add] at hval
  rw [hval, ← Complex.exp_add] at ht ⊢
  set T := (H.angle (cs l).2 : ℂ) * Complex.I + D.holo l x + exponent H (cs l) * upperLog x + ζ
  have hg : (D.holo l x).im = 0 := hd.holomorphic.2 _ hxm.1 (Complex.ofReal_im x)
  have hTim : T.im = H.angle (if 0 < x then (cs l).2 else (cs l).1) := by
    have he : exponent H (cs l) * π = H.angle (cs l).1 - H.angle (cs l).2 :=
      div_mul_cancel₀ _ Real.pi_ne_zero
    simp only [T, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, hg, hζ,
      upperLog_im_ofReal hx]
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h, if_neg h.not_gt]
      linarith
    · rw [if_neg h.not_gt, if_pos h, mul_zero, add_zero]
  have hsrc : H.endChart.symm (Complex.exp T) ∈ H.endChart.source := H.endChart.map_target ht
  refine meetsOnlyArc_of_mem hsrc (fun h => ?_) (CurveOccupancy.mem_arc_of_polar hsrc ?_)
  · have h' := congrArg H.endChart h
    rw [H.endChart.right_inv ht, H.endChart_spec.2.1] at h'
    exact Complex.exp_ne_zero _ h'
  · rw [H.endChart.right_inv ht, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, ← hTim,
      Complex.re_add_im]

/-- The map of the model on the axis of a sheet. -/
theorem meetsOnlyArc_curve_sheet {σ τ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD : D.HasChords σ τ cs) (l : Bool) {x : ℝ} (hx : x ≠ 0) (hxr : |x| < D.radius)
    (hη : ‖D.sectionValue η l x‖ < M.radius) :
    MeetsOnlyArc H (M.curve η (D.sheet l x))
      (Z.matching (if 0 < x then (cs l).2 else (cs l).1)) := by
  rw [D.curve_sheet η l ⟨by simpa using hxr, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩]
  exact D.meetsOnlyArc_sheet hD l hx hxr (D.sectionValue_im (Complex.ofReal_im x)) hη

variable [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The old part meets the curves that the model meets**, for small numbers and readings. -/
theorem eventually_meetsSame_outerCurve {σ τ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD : D.HasChords σ τ cs) (hp : 2 < p) (hp' : p ≠ ⊤)
    {c : ℝ} (hc : c < M.radius) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c) :
    ∀ᶠ a : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p) in 𝓝 (0, η₀),
      (∀ l, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im},
        ‖D.sectionValue a.2 l w‖ < M.radius) ∧
      ∀ z ∈ D.outer, (∀ l, z ∈ D.disc l → (D.coordOf l z).im = 0) → ∀ c : ℂ,
        MeetsSame H c (D.outerCurve a.1 a.2 z) (M.curve a.2 z) := by
  classical
  obtain ⟨hr, hr3, -⟩ := D.gluingRadius_spec
  set r := D.gluingRadius
  have hρ := M.radius_pos
  obtain ⟨c', hc', hc'ρ⟩ := exists_between (max_lt hc hρ)
  have hm0 : 0 < (M.radius - c') / 2 := half_pos (sub_pos.2 hc'ρ)
  set K : Set ℂ := (closedBall 0 D.cut.rOut \ ball 0 r) ∩ {w | w.im = 0}
  have hK : IsCompact K := ((isCompact_closedBall _ _).diff isOpen_ball).inter_right
    (isClosed_eq Complex.continuous_im continuous_const)
  have hKR : ∀ w ∈ K, w ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im} := fun w hw =>
    ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw.1.1).trans_lt D.cut_lt), hw.2.ge⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) D.cut.rOut).exists_bound_of_continuousOn
    (f := fun w => D.holo true w - D.holo false w)
    (((D.spec true).holomorphic.1.continuousOn.sub (D.spec false).holomorphic.1.continuousOn).mono
      (closedBall_subset_ball D.cut_lt))
  set B := 2 * |C| + 4 * M.radius
  have hB : 0 < B := by positivity
  have hε : 0 < (M.radius - c') / 2 / (1 + B) := div_pos hm0 (by positivity)
  set ε := (M.radius - c') / 2 / (1 + B)
  have hterms : ∀ᶠ s in 𝓝 (0 : ℝ × ℝ), ∀ w ∈ K,
      (∀ κ' ∈ ({(D.left + D.right - D.lower, D.left, D.right), (D.lower, D.right, D.left)} :
          Set (ℝ × ℝ × ℝ)), ‖sheetCorrection κ'.1 κ'.2.1 κ'.2.2 s.1 s.2 w‖ < ε) ∧
        ‖sheetMixing s.1 s.2 w‖ < ε ∧ |s.1| < ‖w‖ / 8 ∧ |s.2| < ‖w‖ / 8 := by
    refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
    have hwr : r ≤ ‖w‖ := not_lt.1 fun h => hw.1.2 (mem_ball_zero_iff.2 h)
    have hw8 : |(0 : ℝ)| < ‖w‖ / 8 := by rw [abs_zero]; linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hr.trans_le hwr)
    have hc : ∀ κ' : ℝ × ℝ × ℝ, ∀ᶠ z : (ℝ × ℝ) × ℂ in 𝓝 (0, w),
        ‖sheetCorrection κ'.1 κ'.2.1 κ'.2.2 z.1.1 z.1.2 z.2‖ < ε := fun κ' =>
      (contDiffAt_sheetCorrection (p := 0) (q := 0) hw8 hw8 κ'.1 κ'.2.1 κ'.2.2
        (n := ((⊤ : ℕ∞)))).1.continuousAt.norm.eventually_lt continuousAt_const
          (by simp [hw0, hε])
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
    · filter_upwards [hc (D.left + D.right - D.lower, D.left, D.right),
        hc (D.lower, D.right, D.left)] with z h1 h2
      rintro κ' (rfl | rfl)
      exacts [h1, h2]
    · exact (contDiffAt_sheetCorrection (p := 0) (q := 0) hw8 hw8 0 0 0
        (n := ((⊤ : ℕ∞)))).2.continuousAt.norm.eventually_lt continuousAt_const
          (by simp [hw0, hε])
    · exact (continuous_fst.fst.abs.continuousAt).eventually_lt
        ((continuous_snd.norm.div_const 8).continuousAt) (by simpa using hw8)
    · exact (continuous_fst.snd.abs.continuousAt).eventually_lt
        ((continuous_snd.norm.div_const 8).continuousAt) (by simpa using hw8)
  filter_upwards [continuousAt_fst.eventually hterms, continuousAt_snd.eventually
    (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
      fun i x => (hη₀ i x).trans (le_max_left c 0))] with a ha hη
  have hsec : ∀ l, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im},
      ‖D.sectionValue a.2 l w‖ ≤ c' :=
    fun l w hw => D.norm_sectionValue_le hv hbd hp' hη l hw
  refine ⟨fun l w hw => (hsec l w hw).trans_lt hc'ρ, fun z hz hreal c => ?_⟩
  by_cases hfar : ∀ l, z ∈ D.disc l → D.cut.rOut ≤ ‖D.coordOf l z‖
  · exact meetsSame_of_eq (D.outerCurve_of_far a.1 a.2 hfar) c
  push Not at hfar
  obtain ⟨l, hl, hlt⟩ := hfar
  obtain ⟨hwD, hze⟩ := D.exists_sheet_eq l hl
  have him := hreal l hl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, D.coordOf l z = x :=
    ⟨(D.coordOf l z).re, Complex.ext rfl (by simpa using him)⟩
  rw [hx] at hwD hze hlt
  have hwK : (x : ℂ) ∈ K := ⟨⟨mem_closedBall_zero_iff.2 hlt.le,
    fun h => hz l ⟨x, ⟨h, hwD.2⟩, hze⟩⟩, Complex.ofReal_im x⟩
  obtain ⟨hκ, hm, hp8, hq8⟩ := ha _ hwK
  have hx0 : x ≠ 0 := fun e => by
    rw [e, Complex.ofReal_zero, norm_zero, zero_div] at hp8
    exact (abs_nonneg _).not_gt hp8
  have hxr : |x| < D.radius := by simpa using hwD.1
  -- the correction is real and small
  have hconj := fun κ a' b' : ℝ => sheetCorrection_conj hp8 hq8 κ a' b'
  have hreal' : ∀ f : ℂ, f = (starRingEnd ℂ) f → f.im = 0 := fun f hf =>
    Complex.conj_eq_iff_im.1 hf.symm
  have hk : ∀ κ a' b' : ℝ, (sheetCorrection κ a' b' a.1.1 a.1.2 x).im = 0 := fun κ a' b' =>
    hreal' _ (by simpa using (hconj κ a' b').1)
  have hμ : (sheetMixing a.1.1 a.1.2 x).im = 0 := hreal' _ (by simpa using (hconj 0 0 0).2)
  have h0D : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have hdim : (D.readingDiff a.2 x).im = 0 := by
    have h : ∀ l' (y : ℝ), |y| < D.radius → (D.reading a.2 l' y).im = 0 := fun l' y hy =>
      D.reading_im l' hy
    have h' := fun l' => h l' 0 (by simpa using (D.spec true).radius.1)
    simp only [Complex.ofReal_zero] at h'
    simp [readingDiff, h _ x hxr, h']
  have hdn : ‖D.readingDiff a.2 x‖ ≤ B := by
    have e : D.readingDiff a.2 x = D.holo true x - D.holo false x +
        (D.sectionValue a.2 true x - D.sectionValue a.2 false x) -
        (D.holo true 0 - D.holo false 0 +
          (D.sectionValue a.2 true 0 - D.sectionValue a.2 false 0)) := by
      simp only [readingDiff, reading, upperReflect_of_nonneg hwD.2,
        upperReflect_of_nonneg (f := fun w => D.holo true w + D.sectionValue a.2 true w)
          (w := 0) le_rfl,
        upperReflect_of_nonneg (f := fun w => D.holo false w + D.sectionValue a.2 false w)
          (w := 0) le_rfl]
      ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add (hC _ hwK.1.1) (norm_sub_le _ _)))
      ((norm_add_le _ _).trans (add_le_add (hC 0 (mem_closedBall_self D.cut.rOut_pos.le))
        (norm_sub_le _ _)))).trans ?_
    linarith [hsec true x hwD, hsec false x hwD, hsec true 0 h0D, hsec false 0 h0D, le_abs_self C]
  have hχ : ‖((D.cut (x : ℂ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg D.cut.nonneg]
    exact D.cut.le_one
  have hbound : ∀ f g : ℂ, ‖f‖ < ε → ‖g‖ ≤ ‖sheetMixing a.1.1 a.1.2 x‖ * B →
      ‖(D.cut (x : ℂ) : ℂ) * (f + g)‖ ≤ (M.radius - c') / 2 := fun f g hf hg => by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ).trans ((norm_add_le _ _).trans ?_)
    have h1 : ‖g‖ ≤ ε * B := hg.trans (mul_le_mul_of_nonneg_right hm.le hB.le)
    calc ‖f‖ + ‖g‖ ≤ ε * (1 + B) := by linarith
      _ = (M.radius - c') / 2 := div_mul_cancel₀ _ (by positivity)
  have hcor : (D.correction a.1 a.2 l x).im = 0 ∧
      ‖D.correction a.1 a.2 l x‖ ≤ (M.radius - c') / 2 := by
    cases l <;> simp only [correction, Bool.false_eq_true, if_false, if_true]
    · refine ⟨by simp [hk, hμ, hdim], ?_⟩
      rw [sub_eq_add_neg]
      exact hbound _ _ (hκ (D.lower, D.right, D.left) (.inr rfl)) (by
        rw [norm_neg, norm_mul]
        exact mul_le_mul_of_nonneg_left hdn (norm_nonneg _))
    · exact ⟨by simp [hk, hμ, hdim], hbound _ _ (hκ (_, D.left, D.right) (.inl rfl)) (by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hdn (norm_nonneg _))⟩
  rw [← hze]
  refine MeetsOnlyArc.meetsSame ?_ (D.meetsOnlyArc_curve_sheet hD l hx0 hxr
    ((hsec l x hwD).trans_lt hc'ρ)) c
  rw [D.outerCurve_sheet a.1 a.2 l hwD]
  exact D.meetsOnlyArc_sheet hD l hx0 hxr
    (by rw [Complex.add_im, D.sectionValue_im (Complex.ofReal_im x), hcor.1, add_zero])
    ((norm_add_le _ _).trans_lt (by linarith [hsec l x hwD, hcor.2]))

end East.DoublePair

end BorderedFloer.Strips
