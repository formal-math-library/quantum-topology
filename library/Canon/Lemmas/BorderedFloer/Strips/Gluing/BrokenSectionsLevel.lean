/-
The parts of one level on which late curves near a broken curve are its sections.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenInterior

/-!
# Parts below and above rising heights

The deformed projection is the projection, or both are of bounded height.  So the parts of a level
below rising heights exhaust its source up to the upper punctures and those above falling heights
up to the lower ones.  An injective lift of the level to a late curve on the closed part below a
height maps open sets below it to open sets and reaches every point of the curve below it; so over
a point of the strip below it the tautological tuple of the late curve consists of its values at
the points of the level over that point.

## Main results

* `BorderedFloer.Strips.DeformationData.exists_deform_bound`: bounded deformations.
* `BorderedFloer.Strips.DeformationData.eventually_lowerParts`, `eventually_upperParts`: parts.
* `BorderedFloer.Strips.eventually_lowerLift`, `eventually_upperLift`: lifts on the open parts.
* `BorderedFloer.Strips.IsTautological.exists_fibre_points`: **the tuples over a part**.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {Pm Pp : Set X}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace DeformationData

variable (D : DeformationData v ι κ) (hv : IsStripMap v Pm Pp)
include hv

/-- **Bounded deformations**: the deformed projection is the projection or both are of bounded
height. -/
theorem exists_deform_bound :
    ∃ C : ℝ, ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ r ∉ Pm ∪ Pp,
      D.deform b r = v r ∨ |(D.deform b r).im| ≤ C ∧ |(v r).im| ≤ C := by
  set B : Set X := (⋃ i, D.core i) ∪
    {r | r ∉ Pm ∪ Pp ∧ v r ∈ ⋃ l, closedBall (D.centre l) (D.bump l).rOut}
  have hBc : IsCompact B := (D.isClosed_iUnion_core.union (hv.isClosed_setOf_mem_of_isCompact
    (isCompact_iUnion fun l => isCompact_closedBall _ _))).isCompact
  have hBfree : ∀ r ∈ B, r ∉ Pm ∪ Pp := by
    rintro r (hr | hr) hP
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hr
      exact D.inside i r (D.core_subset i hi) (hv.subset_boundary hP)
    · exact hr.1 hP
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn
    (f := fun r => (v r).im) (Complex.continuous_im.comp_continuousOn
      (hv.continuousOn.mono fun r hr => hBfree r hr))
  refine ⟨|C| + 1, ?_⟩
  suffices hall : ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ r ∈ B, |(D.deform b r).im| ≤ |C| + 1 by
    filter_upwards [hall] with b hb r hr
    by_cases hrB : r ∈ B
    · exact .inr ⟨hb r hrB, ((hC r hrB).trans (le_abs_self C)).trans (by linarith)⟩
    refine .inl (D.deform_eq_self b (fun i hi => hrB (.inl (mem_iUnion.2 ⟨i, hi⟩))) fun l => ?_)
    by_contra hlt
    exact hrB (.inr ⟨hr, mem_iUnion.2 ⟨l, mem_closedBall.2 (not_le.1 hlt).le⟩⟩)
  refine hBc.eventually_forall_of_forall_eventually fun r hr => ?_
  have hP := hBfree r hr
  have hre := hv.strip r hP
  have hc := D.tendsto_completion_deform hv r
  rw [IsStripMap.completion_of_notMem hP] at hc
  set M := |C| + 1
  have hle : |(v r).im| < M := ((hC r hr).trans (le_abs_self C)).trans_lt (lt_add_one _)
  have hbelow : {ζ : ℂ | Real.exp (-(Real.pi * M)) * ‖1 - ζ‖ < ‖1 + ζ‖} ∈ 𝓝 (toDisc (v r)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (not_le.1 fun h => by
      linarith [(le_im_iff_toDisc hre M).2 h, le_abs_self (v r).im])
  have habove : {ζ : ℂ | ‖1 + ζ‖ < Real.exp (-(Real.pi * -M)) * ‖1 - ζ‖} ∈ 𝓝 (toDisc (v r)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (not_le.1 fun h => by
      linarith [(im_le_iff_toDisc hre (-M)).2 h, neg_abs_le (v r).im])
  filter_upwards [hc.eventually (inter_mem hbelow habove),
    (continuous_fst.tendsto _).eventually (D.eventually_re_deform_mem hv),
    (continuous_snd.tendsto _).eventually (hv.finite.isClosed.isOpen_compl.mem_nhds hP :
      ∀ᶠ a in 𝓝 r, a ∉ Pm ∪ Pp)] with a ha hren haP
  simp only [IsStripMap.completion_of_notMem haP] at ha
  exact abs_le.2 ⟨(le_im_iff_toDisc (hren a.2 haP) (-M)).2 ha.2.le,
    (im_le_iff_toDisc (hren a.2 haP) M).2 ha.1.le⟩

variable {b : ℕ → D.Parameter} (hb : Tendsto b atTop (𝓝 0)) {h h' h'' : ℕ → ℝ}
include hb

/-- **Parts below rising heights.** -/
theorem eventually_lowerParts (hh : Tendsto h atTop atTop) (hlt : ∀ᶠ n in atTop, h n < h' n)
    (hlt' : ∀ᶠ n in atTop, h' n < h'' n) :
    (∀ᶠ n in atTop, IsOpen (D.upperPart (b n) Pm Pp (h'' n))ᶜ ∧
      IsClosed (D.lowerPart (b n) Pm Pp (h n)) ∧ IsClosed (D.upperPart (b n) Pm Pp (h' n)) ∧
      Disjoint (D.upperPart (b n) Pm Pp (h' n)) (D.lowerPart (b n) Pm Pp (h n)) ∧
      closure (D.upperPart (b n) Pm Pp (h' n))ᶜ ⊆ (D.upperPart (b n) Pm Pp (h'' n))ᶜ ∧
      ∀ q ∈ Pp, D.upperPart (b n) Pm Pp (h' n) ∈ 𝓝 q) ∧
    ∀ r ∉ Pp, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r, a.2 ∈ D.lowerPart (b a.1) Pm Pp (h a.1) := by
  obtain ⟨C, hC⟩ := D.exists_deform_bound hv
  have hd := hv.disjoint
  refine ⟨?_, fun r hr => ?_⟩
  · filter_upwards [hb.eventually (D.eventually_isClosed_parts hv), hlt, hlt', hb.eventually hC]
      with n hcl h1 h2 hCn
    refine ⟨(hcl _).2.isOpen_compl, (hcl _).1, (hcl _).2, disjoint_left.2 ?_,
      (closure_minimal (fun r hr => ?_) (hcl (h' n)).1).trans fun r hr => ?_, fun q hq => ?_⟩
    · rintro r (hrP | ⟨hrm, hr1⟩) (hrm' | ⟨hrP', hr2⟩)
      exacts [disjoint_left.1 hd hrm' hrP, hrP' hrP, hrm hrm', by linarith]
    · simp only [upperPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and, not_le] at hr
      exact (em (r ∈ Pm)).imp id fun hm => ⟨hr.1, (hr.2 hm).le⟩
    · rintro (hrP | ⟨hrm, hr1⟩)
      · exact hr.elim (fun hm => disjoint_left.1 hd hm hrP) fun h' => h'.1 hrP
      · exact hr.elim hrm fun h' => by linarith [h'.2]
    · have hfree : ∀ᶠ a in 𝓝[≠] q, a ∉ Pm ∪ Pp := mem_nhdsWithin.2 ⟨((Pm ∪ Pp) \ {q})ᶜ,
        (hv.finite.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
        fun r hr h => hr.1 ⟨h, hr.2⟩⟩
      refine mem_of_superset (eventually_nhdsWithin_iff.1
        (hfree.and ((hv.tendsto_top q hq).eventually (eventually_gt_atTop (max C (h' n))))))
        fun a ha => ?_
      by_cases haq : a = q
      · exact .inl (haq ▸ hq)
      obtain ⟨haP, hhigh⟩ := ha haq
      refine .inr ⟨fun h => haP (.inl h), ?_⟩
      rcases hCn a haP with he | ⟨-, he⟩
      · rw [he]; exact (le_max_right _ _).trans hhigh.le
      · linarith [le_abs_self (v a).im, le_max_left C (h' n)]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ᶠ a in 𝓝 r, a ∉ Pp ∧ (a ∉ Pm → (v a).im ≤ R) := by
    have hne : ∀ᶠ a in 𝓝 r, a ∉ Pp :=
      (hv.finite.subset subset_union_right).isClosed.isOpen_compl.mem_nhds hr
    by_cases hm : r ∈ Pm
    · refine ⟨0, hne.and (mem_of_superset (eventually_nhdsWithin_iff.1
        ((hv.tendsto_bot r hm).eventually (eventually_le_atBot 0))) fun a ha hna => ha ?_)⟩
      rintro rfl
      exact hna hm
    · exact ⟨(v r).im + 1, hne.and (((Complex.continuous_im.continuousAt.comp
        (hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds
          fun h => h.elim hm hr))).eventually (eventually_le_nhds (lt_add_one _))).mono
        fun a ha _ => ha)⟩
  filter_upwards [tendsto_fst.eventually ((hb.eventually hC).and
    (hh.eventually (eventually_ge_atTop (max R C)))), tendsto_snd.eventually hR]
    with a ⟨hCn, hge⟩ ⟨haP, hle⟩
  by_cases ham : a.2 ∈ Pm
  · exact .inl ham
  refine .inr ⟨haP, ?_⟩
  rcases hCn a.2 (fun h => h.elim ham haP) with he | ⟨he, -⟩
  · rw [he]; linarith [hle ham, le_max_left R C]
  · linarith [le_abs_self (D.deform (b a.1) a.2).im, le_max_right R C]

/-- **Parts above falling heights.** -/
theorem eventually_upperParts (hh : Tendsto h atTop atBot) (hlt : ∀ᶠ n in atTop, h' n < h n)
    (hlt' : ∀ᶠ n in atTop, h'' n < h' n) :
    (∀ᶠ n in atTop, IsOpen (D.lowerPart (b n) Pm Pp (h'' n))ᶜ ∧
      IsClosed (D.upperPart (b n) Pm Pp (h n)) ∧ IsClosed (D.lowerPart (b n) Pm Pp (h' n)) ∧
      Disjoint (D.lowerPart (b n) Pm Pp (h' n)) (D.upperPart (b n) Pm Pp (h n)) ∧
      closure (D.lowerPart (b n) Pm Pp (h' n))ᶜ ⊆ (D.lowerPart (b n) Pm Pp (h'' n))ᶜ ∧
      ∀ q ∈ Pm, D.lowerPart (b n) Pm Pp (h' n) ∈ 𝓝 q) ∧
    ∀ r ∉ Pm, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r, a.2 ∈ D.upperPart (b a.1) Pm Pp (h a.1) := by
  obtain ⟨C, hC⟩ := D.exists_deform_bound hv
  have hd := hv.disjoint
  refine ⟨?_, fun r hr => ?_⟩
  · filter_upwards [hb.eventually (D.eventually_isClosed_parts hv), hlt, hlt', hb.eventually hC]
      with n hcl h1 h2 hCn
    refine ⟨(hcl _).1.isOpen_compl, (hcl _).2, (hcl _).1, disjoint_left.2 ?_,
      (closure_minimal (fun r hr => ?_) (hcl (h' n)).2).trans fun r hr => ?_, fun q hq => ?_⟩
    · rintro r (hrm | ⟨hrP, hr1⟩) (hrP' | ⟨hrm', hr2⟩)
      exacts [disjoint_left.1 hd hrm hrP', hrm' hrm, hrP hrP', by linarith]
    · simp only [lowerPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and, not_le] at hr
      exact (em (r ∈ Pp)).imp id fun hp => ⟨hr.1, (hr.2 hp).le⟩
    · rintro (hrm | ⟨hrP, hr1⟩)
      · exact hr.elim (fun hp => disjoint_left.1 hd hrm hp) fun h' => h'.1 hrm
      · exact hr.elim hrP fun h' => by linarith [h'.2]
    · have hfree : ∀ᶠ a in 𝓝[≠] q, a ∉ Pm ∪ Pp := mem_nhdsWithin.2 ⟨((Pm ∪ Pp) \ {q})ᶜ,
        (hv.finite.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
        fun r hr h => hr.1 ⟨h, hr.2⟩⟩
      refine mem_of_superset (eventually_nhdsWithin_iff.1
        (hfree.and ((hv.tendsto_bot q hq).eventually (eventually_lt_atBot (min (-C) (h' n))))))
        fun a ha => ?_
      by_cases haq : a = q
      · exact .inl (haq ▸ hq)
      obtain ⟨haP, hlow⟩ := ha haq
      refine .inr ⟨fun h => haP (.inr h), ?_⟩
      rcases hCn a haP with he | ⟨-, he⟩
      · rw [he]; exact hlow.le.trans (min_le_right _ _)
      · linarith [neg_abs_le (v a).im, min_le_left (-C) (h' n)]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ᶠ a in 𝓝 r, a ∉ Pm ∧ (a ∉ Pp → R ≤ (v a).im) := by
    have hne : ∀ᶠ a in 𝓝 r, a ∉ Pm :=
      (hv.finite.subset subset_union_left).isClosed.isOpen_compl.mem_nhds hr
    by_cases hp : r ∈ Pp
    · refine ⟨0, hne.and (mem_of_superset (eventually_nhdsWithin_iff.1
        ((hv.tendsto_top r hp).eventually (eventually_ge_atTop 0))) fun a ha hna => ha ?_)⟩
      rintro rfl
      exact hna hp
    · exact ⟨(v r).im - 1, hne.and (((Complex.continuous_im.continuousAt.comp
        (hv.continuousOn.continuousAt (hv.finite.isClosed.isOpen_compl.mem_nhds
          fun h => h.elim hr hp))).eventually (eventually_ge_nhds (sub_one_lt _))).mono
        fun a ha _ => ha)⟩
  filter_upwards [tendsto_fst.eventually ((hb.eventually hC).and
    (hh.eventually (eventually_le_atBot (min R (-C))))), tendsto_snd.eventually hR]
    with a ⟨hCn, hge⟩ ⟨haP, hle⟩
  by_cases hap : a.2 ∈ Pp
  · exact .inl hap
  refine .inr ⟨haP, ?_⟩
  rcases hCn a.2 (fun h => h.elim haP hap) with he | ⟨he, -⟩
  · rw [he]; linarith [hle hap, min_le_left R (-C)]
  · linarith [neg_abs_le (D.deform (b a.1) a.2).im, min_le_right R (-C)]

end DeformationData

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {E : Set X} {u : X → H.Surface}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {D : DeformationData v ι κ} {b : ℕ → D.Parameter} {h : ℕ → ℝ} {Φ : ∀ n, X → Xn n}

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- **The lift below a height.**  On the open part it maps open sets to open sets, meets the
punctures as the level does and reaches every point of the curve below the height. -/
theorem eventually_lowerLift [Nonempty X] (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hn : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, let L := D.lowerPart (b n) Pm Pp (h n)
      (ContinuousOn (Φ n) L ∧ InjOn (Φ n) L) ∧ Φ n '' Pm = Pmn n ∧
      (∀ r ∈ L, (Φ n r ∈ En n ↔ r ∈ E) ∧
        (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X)) ∧
      ∀ r ∈ L, r ∉ Pm → Φ n r ∉ Pmn n ∪ Ppn n ∧ vn n (Φ n r) = D.deform (b n) r) :
    ∀ᶠ n in atTop, let O := (D.upperPart (b n) Pm Pp (h n))ᶜ
      (ContinuousOn (Φ n) O ∧ InjOn (Φ n) O ∧ (∀ A ⊆ O, IsOpen A → IsOpen (Φ n '' A)) ∧
        ∀ r ∈ O, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧
          (Φ n r ∈ En n ↔ r ∈ E) ∧
          (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
          (r ∉ Pm ∪ Pp → vn n (Φ n r) = D.deform (b n) r)) ∧
      {q | q ∉ Pmn n ∪ Ppn n ∧ (vn n q).im < h n} ⊆ Φ n '' O := by
  have hlift := eventually_exists_lowerHomeomorph (c := fun _ => 0) hs hn hb (Φ := Φ) (h := h)
    (hΦ.mono fun n hn' => ⟨hn'.1, hn'.2.1, fun r hr hm => by simpa using hn'.2.2.2 r hr hm⟩)
  filter_upwards [hΦ, hlift] with n ⟨⟨hc, hi⟩, hm, hiff, hval⟩ ⟨φ, hsrc, htgt, heq⟩
  have hd := hs.isStripMap.disjoint
  set O := (D.upperPart (b n) Pm Pp (h n))ᶜ
  have hOL : O ⊆ D.lowerPart (b n) Pm Pp (h n) := fun r hr => by
    simp only [O, DeformationData.upperPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pm)).imp id fun hm' => ⟨hr.1, (hr.2 hm').le⟩
  have hPp : ∀ r ∈ O, r ∉ Pp := fun r hr hrP => hr (.inl hrP)
  refine ⟨⟨hc.mono hOL, hi.mono hOL, fun A hA hAo => ?_, fun r hr => ?_⟩, ?_⟩
  · rw [← (heq.mono hA).image_eq]
    exact φ.isOpen_image_of_subset_source hAo (hsrc ▸ hA)
  · have hrL := hOL hr
    refine ⟨?_, ?_, (hiff r hrL).1, (hiff r hrL).2, fun hP => (hval r hrL fun h' => hP (.inl h')).2⟩
    · exact ⟨fun h' => by_contra fun hrm => (hval r hrL hrm).1 (.inl h'),
        fun h' => hm ▸ mem_image_of_mem _ h'⟩
    · refine ⟨fun h' => absurd h' ?_, fun h' => absurd h' (hPp r hr)⟩
      by_cases hrm : r ∈ Pm
      · exact disjoint_left.1 (hn n).isStripMap.disjoint (hm ▸ mem_image_of_mem _ hrm)
      · exact fun h'' => (hval r hrL hrm).1 (.inr h'')
  · intro q hq
    have hqt : q ∈ φ.target := htgt ▸ Or.inr ⟨hq.1, by simpa using hq.2⟩
    exact ⟨φ.symm q, hsrc ▸ φ.map_target hqt,
      by rw [← heq (hsrc ▸ φ.map_target hqt), φ.right_inv hqt]⟩

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- **The lift above a height.** -/
theorem eventually_upperLift [Nonempty X] (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hn : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, let U := D.upperPart (b n) Pm Pp (h n)
      (ContinuousOn (Φ n) U ∧ InjOn (Φ n) U) ∧ Φ n '' Pp = Ppn n ∧
      (∀ r ∈ U, (Φ n r ∈ En n ↔ r ∈ E) ∧
        (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X)) ∧
      ∀ r ∈ U, r ∉ Pp → Φ n r ∉ Pmn n ∪ Ppn n ∧ vn n (Φ n r) = D.deform (b n) r) :
    ∀ᶠ n in atTop, let O := (D.lowerPart (b n) Pm Pp (h n))ᶜ
      (ContinuousOn (Φ n) O ∧ InjOn (Φ n) O ∧ (∀ A ⊆ O, IsOpen A → IsOpen (Φ n '' A)) ∧
        ∀ r ∈ O, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧
          (Φ n r ∈ En n ↔ r ∈ E) ∧
          (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
          (r ∉ Pm ∪ Pp → vn n (Φ n r) = D.deform (b n) r)) ∧
      {q | q ∉ Pmn n ∪ Ppn n ∧ h n < (vn n q).im} ⊆ Φ n '' O := by
  have hlift := eventually_exists_upperHomeomorph (c := fun _ => 0) hs hn hb (Φ := Φ) (h := h)
    (hΦ.mono fun n hn' => ⟨hn'.1, hn'.2.1, fun r hr hp => by simpa using hn'.2.2.2 r hr hp⟩)
  filter_upwards [hΦ, hlift] with n ⟨⟨hc, hi⟩, hp, hiff, hval⟩ ⟨φ, hsrc, htgt, heq⟩
  set O := (D.lowerPart (b n) Pm Pp (h n))ᶜ
  have hOL : O ⊆ D.upperPart (b n) Pm Pp (h n) := fun r hr => by
    simp only [O, DeformationData.lowerPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pp)).imp id fun hp' => ⟨hr.1, (hr.2 hp').le⟩
  have hPm : ∀ r ∈ O, r ∉ Pm := fun r hr hrP => hr (.inl hrP)
  refine ⟨⟨hc.mono hOL, hi.mono hOL, fun A hA hAo => ?_, fun r hr => ?_⟩, ?_⟩
  · rw [← (heq.mono hA).image_eq]
    exact φ.isOpen_image_of_subset_source hAo (hsrc ▸ hA)
  · have hrL := hOL hr
    refine ⟨?_, ?_, (hiff r hrL).1, (hiff r hrL).2, fun hP => (hval r hrL fun h' => hP (.inr h')).2⟩
    · refine ⟨fun h' => absurd h' ?_, fun h' => absurd h' (hPm r hr)⟩
      by_cases hrp : r ∈ Pp
      · exact disjoint_right.1 (hn n).isStripMap.disjoint (hp ▸ mem_image_of_mem _ hrp)
      · exact fun h'' => (hval r hrL hrp).1 (.inl h'')
    · exact ⟨fun h' => by_contra fun hrp => (hval r hrL hrp).1 (.inr h'),
        fun h' => hp ▸ mem_image_of_mem _ h'⟩
  · intro q hq
    have hqt : q ∈ φ.target := htgt ▸ Or.inr ⟨hq.1, by simpa using hq.2⟩
    exact ⟨φ.symm q, hsrc ▸ φ.map_target hqt,
      by rw [← heq (hsrc ▸ φ.map_target hqt), φ.right_inv hqt]⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  [CompactSpace X] in
/-- **The tuples over a part.**  Where an injective map over a projection reaches every point of a
curve over an open set of heights, the tautological tuple of the curve over such a point consists,
off finitely many, of its values at the images of the points over it. -/
theorem IsTautological.exists_fibre_points {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {P' Q' : Set Y} {u' : Y → H.Surface} {v' : Y → ℂ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H P' Q' u' v' w) {g : X → ℂ} {c : ℝ} {O : Set X} {Φ : X → Y} {I : Set ℝ}
    (hi : InjOn Φ O) (hOI : ∀ r ∉ Pm ∪ Pp, (g r).im ∈ I → r ∈ O)
    (hval : ∀ r ∈ O, (Φ r ∈ P' ∪ Q' ↔ r ∈ Pm ∪ Pp) ∧
      (r ∉ Pm ∪ Pp → v' (Φ r) = g r + c * Complex.I))
    (hsurj : ∀ q ∉ P' ∪ Q', (v' q).im - c ∈ I → q ∈ Φ '' O) {f : X → H.Surface}
    (hf : ∀ r ∉ Pm ∪ Pp, (g r).im ∈ I → f r = u' (Φ r)) :
    ∃ B : Set (ℝ × ℝ), B.Finite ∧ ∀ p ∉ B, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ I →
      ∃ S : Finset X, (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ g r = p.1 + p.2 * Complex.I) ∧
        SymmetricProductSpace.points (stripForm w (p.1, p.2 + c)) = S.val.map f := by
  classical
  obtain ⟨B, hB, hwB⟩ := hw
  refine ⟨(fun p : ℝ × ℝ => (p.1, p.2 + c)) ⁻¹' B,
    hB.preimage fun a _ a' _ e => Prod.ext (Prod.ext_iff.1 e).1
      (add_right_cancel (Prod.ext_iff.1 e).2), fun p hp hp1 hp2 => ?_⟩
  obtain ⟨s, hs, hpts⟩ := hwB _ hp hp1
  set F := {r | r ∉ Pm ∪ Pp ∧ g r = p.1 + p.2 * Complex.I}
  have hFO : F ⊆ O := fun r hr => hOI r hr.1 (by simp [hr.2, hp2])
  have himg : Φ '' F = ↑s := by
    ext q
    simp only [Finset.mem_coe, hs]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨fun h => hr.1 ((hval r (hFO hr)).1.1 h), ?_⟩
      rw [(hval r (hFO hr)).2 hr.1, hr.2]
      push_cast
      ring
    · rintro ⟨hqP, hqv⟩
      obtain ⟨r, hr, rfl⟩ := hsurj q hqP (by simp [hqv, hp2])
      have hrP : r ∉ Pm ∪ Pp := fun h => hqP ((hval r hr).1.2 h)
      refine ⟨r, ⟨hrP, ?_⟩, rfl⟩
      rw [(hval r hr).2 hrP] at hqv
      push_cast at hqv
      linear_combination hqv
  have hfin : F.Finite := Set.Finite.of_finite_image (himg ▸ s.finite_toSet) (hi.mono hFO)
  refine ⟨hfin.toFinset, fun r => hfin.mem_toFinset, ?_⟩
  have hinj : InjOn Φ ↑hfin.toFinset := by
    rw [hfin.coe_toFinset]
    exact hi.mono hFO
  have hs' : hfin.toFinset.image Φ = s := Finset.coe_injective (by
    rw [Finset.coe_image, hfin.coe_toFinset, himg])
  rw [hpts, ← hs', Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := hfin.mem_toFinset.1 hr
  exact (hf r hr1 (by simp [hr2, hp2])).symm

end BorderedFloer.Strips
