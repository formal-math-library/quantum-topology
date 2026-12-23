/-
The open parts of the levels in the sources of late curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLevel

/-!
# Open parts of a level in a late source

An injective lift of a deformed projection on the closed part below a height, carrying the lower
punctures onto those of a curve, is on the open part below it a homeomorphism onto the points of
the curve below that height with its lower punctures; and likewise above.  So lifts of this kind
can be read in the charts of either source.

## Main results

* `BorderedFloer.Strips.eventually_exists_lowerHomeomorph`,
  `BorderedFloer.Strips.eventually_exists_upperHomeomorph`: the homeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover

noncomputable section

namespace BorderedFloer.Strips

/-- A continuous injection of a compact set is a homeomorphism of an open part with its image, if
that is open. -/
theorem exists_openPartialHomeomorph_of_isClosed_injOn {X Y : Type*}
    [TopologicalSpace X] [Nonempty X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {Φ : X → Y} {L O : Set X} (hL : IsClosed L)
    (hc : ContinuousOn Φ L) (hi : InjOn Φ L) (hO : IsOpen O) (hOL : O ⊆ L) {W : Set Y}
    (hW : IsOpen W) (himg : Φ '' O = W) :
    ∃ φ : OpenPartialHomeomorph X Y, φ.source = O ∧ φ.target = W ∧ EqOn φ Φ O := by
  have hiO := hi.mono hOL
  refine ⟨{
    toPartialEquiv := hiO.toPartialEquiv Φ O
    open_source := hO
    open_target := show IsOpen (Φ '' O) from himg ▸ hW
    continuousOn_toFun := hc.mono hOL
    continuousOn_invFun := ?_ }, rfl, himg, fun _ _ => rfl⟩
  refine continuousOn_iff'.2 fun t ht => ⟨(Φ '' (L \ (t ∩ O)))ᶜ, ?_, ?_⟩
  · exact (((hL.sdiff (ht.inter hO)).isCompact).image_of_continuousOn
      (hc.mono sdiff_subset)).isClosed.isOpen_compl
  · have hinv : ∀ r ∈ O, (hiO.toPartialEquiv Φ O).invFun (Φ r) = r := fun r hr =>
      (hiO.toPartialEquiv Φ O).left_inv hr
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_image]
    constructor
    · rintro ⟨hat, r, hr, rfl⟩
      rw [hinv r hr] at hat
      exact ⟨fun ⟨r', ⟨hr', hn⟩, he⟩ => hn (hi hr' (hOL hr) he ▸ ⟨hat, hr⟩), r, hr, rfl⟩
    · rintro ⟨hn, r, hr, rfl⟩
      refine ⟨?_, r, hr, rfl⟩
      rw [hinv r hr]
      by_contra hrt
      exact hn ⟨r, ⟨hOL hr, fun h => hrt h.1⟩, rfl⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {b : ℕ → D.Parameter} {h c : ℕ → ℝ} {Φ : ∀ n, X → Xn n}

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A part of a level in a late source: a lift on a closed part restricts to a homeomorphism of
an open part given by some punctures and an open set of heights. -/
theorem exists_partHomeomorph [CompactSpace X] {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {J' : H.StructureFamily} {P' Q' E' : Set Y}
    {u' : Y → H.Surface} {v' : Y → ℂ} (h' : IsSimpleCurve H J' x' y' ρs' P' Q' E' u' v')
    [Nonempty X] {g : X → ℂ} {B : Set ℂ} (hB : B.Finite)
    (hBd : ∀ e : ℂ, e.re ∈ Icc (0 : ℝ) 1 → e ∉ B →
      {r | r ∉ Pm ∪ Pp ∧ g r = e}.ncard = H.genus)
    {L O : Set X} (hL : IsClosed L) {Φ : X → Y} (hc : ContinuousOn Φ L) (hi : InjOn Φ L)
    (hval : ∀ r ∈ L, r ∉ Pm ∪ Pp → Φ r ∉ P' ∪ Q' ∧ v' (Φ r) = g r) {I : Set ℝ} (hI : IsOpen I)
    {P₀ : Set X} (hO : IsOpen O)
    (hmemO : ∀ r, r ∈ O ↔ r ∈ P₀ ∨ r ∉ Pm ∪ Pp ∧ (g r).im ∈ I) (hOL : O ⊆ L) {P₀' : Set Y}
    (himg : Φ '' P₀ = P₀') (hsub : P₀' ⊆ P' ∪ Q') (hLP : ∀ r ∈ L, r ∈ Pm ∪ Pp → r ∈ P₀)
    (hP₀ : ∀ q ∈ P₀', ∀ᶠ a in 𝓝[≠] q, a ∉ P' ∪ Q' ∧ (v' a).im ∈ I) :
    ∃ φ : OpenPartialHomeomorph X Y, φ.source = O ∧
      φ.target = P₀' ∪ {q | q ∉ P' ∪ Q' ∧ (v' q).im ∈ I} ∧ EqOn φ Φ O := by
  have := h'.source.2
  refine exists_openPartialHomeomorph_of_isClosed_injOn hL hc hi hO hOL ?_ ?_
  · refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    rcases hq with hq | hq
    · refine mem_of_superset (eventually_nhdsWithin_iff.1 (hP₀ q hq)) fun a ha => ?_
      exact (eq_or_ne a q).elim (fun e => .inl (e ▸ hq)) fun hne => .inr (ha hne)
    · exact mem_of_superset ((h'.continuous.2.isOpen_inter_preimage
        h'.isStripMap.finite.isClosed.isOpen_compl (hI.preimage Complex.continuous_im)).mem_nhds hq)
          fun a ha => .inr ha
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    rcases (hmemO r).1 hr with hr' | ⟨hP, hlt⟩
    · exact .inl (himg ▸ mem_image_of_mem _ hr')
    · obtain ⟨h1, h2⟩ := hval r (hOL hr) hP
      exact .inr ⟨h1, by rwa [h2]⟩
  rintro q (hq | hq)
  · obtain ⟨r, hr, rfl⟩ := himg.ge hq
    exact mem_image_of_mem _ ((hmemO r).2 (.inl hr))
  -- the points over the heights
  obtain ⟨r, hr, rfl⟩ := subset_image_of_lift h' hB hBd hL hc hi hval hI
    (fun r hP hlt => hOL ((hmemO r).2 (.inr ⟨hP, hlt⟩))) hq
  by_cases hP : r ∈ Pm ∪ Pp
  · exact absurd (hsub (himg ▸ mem_image_of_mem _ (hLP r hr hP))) hq.1
  · exact mem_image_of_mem _ ((hmemO r).2 (.inr ⟨hP, by rw [← (hval r hr hP).2]; exact hq.2⟩))

/-- Near the punctures at the ends of a curve the projection is low, respectively high. -/
theorem eventually_im_lt_and_lt_im {J' : H.StructureFamily} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {P' Q' E' : Set Y} {u' : Y → H.Surface} {v' : Y → ℂ}
    (h' : IsSimpleCurve H J' x' y' ρs' P' Q' E' u' v') (R : ℝ) :
    (∀ q ∈ P', ∀ᶠ a in 𝓝[≠] q, a ∉ P' ∪ Q' ∧ (v' a).im < R) ∧
      ∀ q ∈ Q', ∀ᶠ a in 𝓝[≠] q, a ∉ P' ∪ Q' ∧ R < (v' a).im := by
  have := h'.source.2
  have hfree : ∀ q : Y, ∀ᶠ a in 𝓝[≠] q, a ∉ P' ∪ Q' := fun q => mem_nhdsWithin.2
    ⟨((P' ∪ Q') \ {q})ᶜ, (h'.isStripMap.finite.subset sdiff_subset).isClosed.isOpen_compl,
      fun h => h.2 rfl, fun r hr h => hr.1 ⟨h, hr.2⟩⟩
  exact ⟨fun q hq => (hfree q).and ((h'.tendsto.1 q hq).eventually (eventually_lt_atBot R)),
    fun q hq => (hfree q).and ((h'.tendsto.2 q hq).eventually (eventually_gt_atTop R))⟩

/-- **The open lower part.** -/
theorem eventually_exists_lowerHomeomorph [Nonempty X]
    (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hn : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, let L := D.lowerPart (b n) Pm Pp (h n)
      (ContinuousOn (Φ n) L ∧ InjOn (Φ n) L) ∧ Φ n '' Pm = Pmn n ∧ ∀ r ∈ L, r ∉ Pm →
        Φ n r ∉ Pmn n ∪ Ppn n ∧ vn n (Φ n r) = D.deform (b n) r + c n * Complex.I) :
    ∀ᶠ n in atTop, ∃ φ : OpenPartialHomeomorph X (Xn n),
      φ.source = (D.upperPart (b n) Pm Pp (h n))ᶜ ∧
      φ.target = Pmn n ∪ {q | q ∉ Pmn n ∪ Ppn n ∧ (vn n q).im < h n + c n} ∧
      EqOn φ (Φ n) (D.upperPart (b n) Pm Pp (h n))ᶜ := by
  have := hs.source.1
  have := hs.source.2
  filter_upwards [hΦ, hb.eventually (D.eventually_continuous_completion_deform hs.isStripMap),
    hb.eventually (D.eventually_isClosed_parts hs.isStripMap)]
    with n ⟨⟨hc, hi⟩, hm, hval⟩ ⟨_, B, hB, hBd⟩ hcl
  refine exists_partHomeomorph (Pm := Pm) (Pp := Pp) (hn n) (hB.image fun e => e + c n * Complex.I)
    (g := fun r => D.deform (b n) r + c n * Complex.I) (fun e he heB => ?_) (hcl (h n)).1 hc hi
    (fun r hr hP => hval r hr fun h' => hP (.inl h')) isOpen_Iio (hcl (h n)).2.isOpen_compl
    (fun r => ?_) (fun r hr => ?_) hm subset_union_left (fun r hr hP => ?_)
    fun q hq => (eventually_im_lt_and_lt_im (hn n) _).1 q hq
  · simp only [← eq_sub_iff_add_eq]
    rw [hBd (e - c n * Complex.I) (by simpa using he) fun hh => heB ⟨_, hh, by ring⟩,
      ← hs.asymptotic.1.1.ncard_image, hs.asymptotic.1.2, CurveProjection.ncard_generator]
  · have hd : r ∈ Pm → r ∉ Pp := fun hr => disjoint_left.1 hs.isStripMap.disjoint hr
    simp only [DeformationData.upperPart, mem_compl_iff, mem_ofPred_eq, mem_union, not_or,
      not_and, not_le, mem_Iio, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      add_lt_add_iff_right]
    by_cases hr : r ∈ Pm <;> simp [hr, hd]
  · simp only [DeformationData.upperPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pm)).imp id fun hm' => ⟨hr.1, (hr.2 hm').le⟩
  · exact hP.resolve_right fun hp => hr.elim (disjoint_right.1 hs.isStripMap.disjoint hp)
      fun h' => h'.1 hp

/-- **The open upper part.** -/
theorem eventually_exists_upperHomeomorph [Nonempty X]
    (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hn : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, let U := D.upperPart (b n) Pm Pp (h n)
      (ContinuousOn (Φ n) U ∧ InjOn (Φ n) U) ∧ Φ n '' Pp = Ppn n ∧ ∀ r ∈ U, r ∉ Pp →
        Φ n r ∉ Pmn n ∪ Ppn n ∧ vn n (Φ n r) = D.deform (b n) r + c n * Complex.I) :
    ∀ᶠ n in atTop, ∃ φ : OpenPartialHomeomorph X (Xn n),
      φ.source = (D.lowerPart (b n) Pm Pp (h n))ᶜ ∧
      φ.target = Ppn n ∪ {q | q ∉ Pmn n ∪ Ppn n ∧ h n + c n < (vn n q).im} ∧
      EqOn φ (Φ n) (D.lowerPart (b n) Pm Pp (h n))ᶜ := by
  have := hs.source.1
  have := hs.source.2
  filter_upwards [hΦ, hb.eventually (D.eventually_continuous_completion_deform hs.isStripMap),
    hb.eventually (D.eventually_isClosed_parts hs.isStripMap)]
    with n ⟨⟨hc, hi⟩, hm, hval⟩ ⟨_, B, hB, hBd⟩ hcl
  refine exists_partHomeomorph (Pm := Pm) (Pp := Pp) (hn n) (hB.image fun e => e + c n * Complex.I)
    (g := fun r => D.deform (b n) r + c n * Complex.I) (fun e he heB => ?_) (hcl (h n)).2 hc hi
    (fun r hr hP => hval r hr fun h' => hP (.inr h')) isOpen_Ioi (hcl (h n)).1.isOpen_compl
    (fun r => ?_) (fun r hr => ?_) hm subset_union_right (fun r hr hP => ?_)
    fun q hq => (eventually_im_lt_and_lt_im (hn n) _).2 q hq
  · simp only [← eq_sub_iff_add_eq]
    rw [hBd (e - c n * Complex.I) (by simpa using he) fun hh => heB ⟨_, hh, by ring⟩,
      ← hs.asymptotic.1.1.ncard_image, hs.asymptotic.1.2, CurveProjection.ncard_generator]
  · have hd : r ∈ Pp → r ∉ Pm := fun hr => disjoint_right.1 hs.isStripMap.disjoint hr
    simp only [DeformationData.lowerPart, mem_compl_iff, mem_ofPred_eq, mem_union, not_or,
      not_and, not_le, mem_Ioi, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      add_lt_add_iff_right]
    by_cases hr : r ∈ Pp <;> simp [hr, hd]
  · simp only [DeformationData.lowerPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pp)).imp id fun hp' => ⟨hr.1, (hr.2 hp').le⟩
  · exact hP.resolve_left fun hm' => hr.elim (disjoint_left.1 hs.isStripMap.disjoint hm')
      fun h' => h'.1 hm'

end BorderedFloer.Strips
