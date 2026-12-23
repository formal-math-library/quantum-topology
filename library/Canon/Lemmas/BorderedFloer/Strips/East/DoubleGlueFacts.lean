/-
The elementary conditions on the glued map of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueValues
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueLabels
import Canon.Lemmas.RiemannSurface.StripCoverOfDisc

/-!
# The glued map of two merging sheets: elementary conditions

At a matched zero near a curve the map to the diagram on the glued surface is continuous, is at the
puncture exactly at the punctures at east infinity, which lie on the boundary, takes the rest of
the boundary to the curves of the two lines, keeps the asymptotic generators and misses the middle
of the ray of the basepoint.

## Main results

* `BorderedFloer.Strips.East.DoublePair.continuousOn_outerCurve`: the old part is continuous.
* `BorderedFloer.Strips.East.DoublePair.eventually_glueFacts`: all the conditions.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ × ℝ} {η : Fin M.cover.size → TR.StripSections 1 p}

/-- A point of a disc in the outer part has a coordinate off the inner half disc. -/
theorem gluingRadius_le_coordOf {k : Bool} {a : X} (ha : a ∈ D.outer) (hk : a ∈ D.disc k) :
    D.gluingRadius ≤ ‖D.coordOf k a‖ := by
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
  exact not_lt.1 fun h => ha k ⟨_, ⟨mem_ball_zero_iff.2 h, hw.2⟩, he⟩

/-- **The map on the old part is continuous** where its values in the discs are in the chart. -/
theorem continuousOn_outerCurve [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hs₁ : 8 * |s.1| < D.gluingRadius) (hs₂ : 8 * |s.2| < D.gluingRadius)
    (hM : Continuous (M.curve η))
    (hval : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue s η k w‖ < M.size * Real.exp M.radius) :
    ContinuousOn (D.outerCurve s η) D.outer := by
  intro a ha
  by_cases hd : ∃ k, a ∈ D.disc k
  · obtain ⟨k, hk⟩ := hd
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := D.disc k ∩ D.outer) ?_
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((D.isOpen_disc k).mem_nhds hk)) self_mem_nhdsWithin)
    set W : Set ℂ := (ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) ∩ {w | D.gluingRadius ≤ ‖w‖}
    have hW : ContinuousOn (D.discValue s η k) W := by
      intro w hw
      have hw8 : D.gluingRadius ≤ ‖w‖ := hw.2
      exact (D.continuousWithinAt_discValue hp hp' s η k hw.1 (by linarith) (by linarith)).comp
        (f := fun y : ℂ => (((s, η) : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)), y))
        (by fun_prop : Continuous _).continuousWithinAt fun y hy => ⟨mem_univ _, hy.1⟩
    have hmaps : MapsTo (D.coordOf k) (D.disc k ∩ D.outer) W := fun y hy =>
      ⟨(D.exists_sheet_eq k hy.1).1, D.gluingRadius_le_coordOf hy.2 hy.1⟩
    have ht : MapsTo (D.discValue s η k) W H.endChart.target := fun w hw => by
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
      exact (hval k w hw.1 hw.2).trans M.east_spec.2.2.1
    refine ((H.endChart.continuousOn_symm.comp (hW.comp
      ((D.continuousOn_coordOf k).mono inter_subset_left) hmaps) (ht.comp hmaps)).congr
        (fun y hy => ?_)) a ⟨hk, ha⟩
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hy.1
    conv_lhs => rw [← he, D.outerCurve_eq_symm s η k hw]
    rfl
  · push Not at hd
    set R : Set X := ⋃ k, D.sheet k '' (closedBall 0 D.cut.rOut ∩ {w | 0 ≤ w.im}) with hRdef
    have hR : IsClosed R := isClosed_iUnion_of_finite fun k =>
      (((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
          ((D.continuousOn_sheet k).mono
            (inter_subset_inter_left _ (closedBall_subset_ball D.cut_lt)))).isClosed
    have haR : a ∉ R := by
      intro h
      obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 h
      exact hd k (D.sheet_spec k ⟨closedBall_subset_ball D.cut_lt hw.1, hw.2⟩).1
    refine (hM.continuousAt.congr (eventually_of_mem (hR.isOpen_compl.mem_nhds haR) ?_)
      ).continuousWithinAt
    intro y hy
    refine (D.outerCurve_of_far s η fun k hk => ?_).symm
    by_contra hlt
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    exact hy (mem_iUnion.2 ⟨k, _, ⟨mem_closedBall_zero_iff.2 (not_le.1 hlt).le, hw.2⟩, he⟩)

/-- In a disc of the outer part the map is in the chart and not at the puncture. -/
theorem endChart_outerCurve
    (hval : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue s η k w‖ < M.size * Real.exp M.radius)
    {k : Bool} {a : X} (ha : a ∈ D.outer) (hk : a ∈ D.disc k) :
    H.endChart (D.outerCurve s η a) = D.discValue s η k (D.coordOf k a) ∧
      D.outerCurve s η a ≠ H.puncture ∧ a ∉ E := by
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
  have hr := D.gluingRadius_le_coordOf ha hk
  have hw0 : D.coordOf k a ≠ 0 := norm_pos_iff.1 (D.gluingRadius_spec.1.trans_le hr)
  have ht : D.discValue s η k (D.coordOf k a) ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    exact (hval k _ hw hr).trans M.east_spec.2.2.1
  have hval' : H.endChart (D.outerCurve s η a) = D.discValue s η k (D.coordOf k a) := by
    rw [show D.outerCurve s η a = H.endChart.symm (D.discValue s η k (D.coordOf k a)) by
      conv_lhs => rw [← he, D.outerCurve_eq_symm s η k hw], H.endChart.right_inv ht]
  refine ⟨hval', fun h => D.discValue_ne_zero (s := s) (η := η) k hw hw0 ?_, fun h => ?_⟩
  · rw [← hval', h, H.endChart_spec.2.1]
  · rw [← he] at h
    exact hw0 ((D.sheet_mem_east_iff k hw).1 h)

variable {D} {b : M.data.Parameter} {β : ℝ}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ}
  {i : X → X'} {j : ℂ → X'}

namespace IsGlued

/-- The punctures of the piece. -/
theorem root_mem (h : D.IsGlued b β s f i j) {z : ℂ}
    (hz : z = (s.1 : ℂ) ∨ z = -(s.2 : ℂ)) :
    z ∈ D.piece s ∧ z.im = 0 ∧ doubleCover s.1 s.2 z = 0 := by
  obtain ⟨hp, hq, -, -⟩ := h.small
  have hz0 : z ≠ 0 := by
    rcases hz with rfl | rfl
    · exact Complex.ofReal_ne_zero.2 hp.ne'
    · exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq.ne')
  have hc : doubleCover s.1 s.2 z = 0 := (doubleCover_eq_zero_iff hz0).2 hz
  have hzi : z.im = 0 := by rcases hz with rfl | rfl <;> simp
  exact ⟨root_mem_piece (mem_ball_self D.gluingRadius_spec.1) hzi.ge hz0 hc, hzi, hc⟩

/-- The punctures at east infinity on the piece. -/
theorem mem_gluedEast_right (h : D.IsGlued b β s f i j) {z : ℂ} (hz : z ∈ D.piece s) :
    j z ∈ D.gluedEast s i j ↔ z = (s.1 : ℂ) ∨ (D.right ≠ 0 ∧ z = -(s.2 : ℂ)) := by
  refine ⟨?_, fun hr => .inr ⟨z, hr, rfl⟩⟩
  rintro (⟨a, ⟨haE, ha⟩, e⟩ | ⟨z', hz', e⟩)
  · obtain ⟨h1, h2, -⟩ := h.sheetRoot_of_eq ha hz e
    have hw := h.doubleCover_mem hz
    rw [h2] at haE
    have := (D.sheet_mem_east_iff _ hw).1 haE
    rw [this, norm_zero] at h1
    exact absurd h1 D.gluingRadius_spec.1.not_ge
  · rwa [← h.injOn_right (h.root_mem (hz'.imp_right And.right)).1 hz e]

end IsGlued

section Facts

variable [CompactSpace X] [T2Space X]

/-- **The conditions on the glued map**, where the values in the discs and on the piece are small
and miss `1 / 2`, the model has them and the old part meets the curves that the model meets. -/
theorem IsGlued.glueFacts (h : D.IsGlued b β s f i j) (hp : 2 < p) (hp' : p ≠ ⊤)
    {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {σ τ : Finset (Fin (4 * k) × Fin (4 * k))} {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hd : IsCurveData H Js x y ρs Pm Pp E u v) (hD : D.HasChords σ τ cs)
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b q).re ∈ Ioo (0 : ℝ) 1)
    (hread : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    (hM : Continuous (M.curve η))
    (hfacts : (∀ q, M.curve η q = H.puncture ↔ q ∈ E) ∧
      ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
        ((v q).re = 1 ∧ M.curve η q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.curve η q ∈ H.betaSet))
    (hmid : ∀ q, M.curve η q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ))
    (hdisc : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue s η k w‖ < M.size * Real.exp M.radius ∧
        D.discValue s η k w ≠ ((1 / 2 : ℝ) : ℂ))
    (hpiece : ∀ z ∈ D.piece s, ‖D.innerValue s η z‖ < M.size * Real.exp M.radius ∧
      D.innerValue s η z ≠ ((1 / 2 : ℝ) : ℂ))
    (hsame : ∀ z ∈ D.outer, (∀ l, z ∈ D.disc l → (D.coordOf l z).im = 0) → ∀ c : ℂ,
      MeetsSame H c (D.outerCurve s η z) (M.curve η z)) :
    let U := D.gluedCurve s η i j
    let E' := D.gluedEast s i j
    Continuous U ∧ (∀ q, U q = H.puncture ↔ q ∈ E') ∧
      (∀ q ∈ (𝓡∂ 2).boundary X' \ (i '' Pm ∪ i '' Pp ∪ E'),
        ((gluedProj f q).re = 1 ∧ U q ∈ H.alphaSet) ∨
          ((gluedProj f q).re = 0 ∧ U q ∈ H.betaSet)) ∧
      ((InjOn U (i '' Pm) ∧ U '' (i '' Pm) = x.1) ∧ InjOn U (i '' Pp) ∧ U '' (i '' Pp) = y.1) ∧
      (∀ q, U q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) ∧ E' ⊆ (𝓡∂ 2).boundary X' := by
  intro U E'
  obtain ⟨hp0, hq0, hp8, hq8⟩ := h.small
  have := h.surface.1
  have := h.surface.2
  have hdisc' : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue s η k w‖ < M.size * Real.exp M.radius := fun k w hw hr => (hdisc k w hw hr).1
  have hsmall : ∀ z ∈ D.piece s, ‖D.innerValue s η z‖ < M.size * Real.exp M.radius :=
    fun z hz => (hpiece z hz).1
  have hcont : Continuous U := h.continuous_gluedCurve hmatch
    (D.continuousOn_outerCurve hp hp' (by rwa [abs_of_pos hp0]) (by rwa [abs_of_pos hq0]) hM hdisc')
    (D.continuousOn_innerCurve hread hsmall)
  have hUi : ∀ a ∈ D.outer, U (i a) = D.outerCurve s η a := fun a ha => h.gluedCurve_left η ha
  have hUj : ∀ z ∈ D.piece s, U (j z) = D.innerCurve s η z := fun z hz =>
    h.gluedCurve_right hmatch hz
  have hfar : ∀ a, (∀ k, a ∉ D.disc k) → D.outerCurve s η a = M.curve η a := fun a ha =>
    D.outerCurve_of_notMem s η ha
  have hpunct : ∀ q, U q = H.puncture ↔ q ∈ E' := by
    intro q
    rcases h.covers q with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hUi a ha, show i a ∈ E' ↔ a ∈ E from IsGlued.mem_gluedEast_left h ha]
      by_cases hk : ∃ k, a ∈ D.disc k
      · obtain ⟨k, hk⟩ := hk
        obtain ⟨-, h2, h3⟩ := D.endChart_outerCurve hdisc' ha hk
        exact iff_of_false h2 h3
      · push Not at hk
        rw [hfar a hk]
        exact hfacts.1 a
    · rw [hUj z hz, show j z ∈ E' ↔ _ from IsGlued.mem_gluedEast_right h hz]
      exact (D.innerCurve_spec hz.2.1 (hsmall z hz)).2.2
  have hP : ∀ a ∈ Pm ∪ Pp, a ∈ D.outer ∧ U (i a) = u a := fun a ha => by
    have hout := D.mem_outer_of_puncture ha
    refine ⟨hout, ?_⟩
    rw [hUi a hout, hfar a (fun k hk => ?_), M.curve_of_puncture η ha]
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    exact D.sheet_notMem k hw (by rwa [he])
  have hasymp : ∀ S ⊆ Pm ∪ Pp, InjOn u S → InjOn U (i '' S) ∧ U '' (i '' S) = u '' S := by
    intro S hS hinj
    refine ⟨?_, by rw [image_image]; exact image_congr fun a ha => (hP a (hS ha)).2⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ e
    rw [(hP a (hS ha)).2, (hP a' (hS ha')).2] at e
    rw [hinj ha ha' e]
  have hstrip : IsStripMap (gluedProj f) (i '' Pm) (i '' Pp) :=
    h.isDiscMap.1.isStripMap_stripInv h.isDiscMap.2 (fun _ => rfl)
      (fun _ => h.map_eq_one_iff.symm) (fun _ => h.map_eq_neg_one_iff.symm)
  refine ⟨hcont, hpunct, fun q hq => ?_, ?_, fun q => ?_, ?_⟩
  · obtain ⟨hqb, hqn⟩ := hq
    have hqP : q ∉ i '' Pm ∪ i '' Pp := fun e => hqn (.inl e)
    have hline := hstrip.boundary q hqb hqP
    rcases h.covers q with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · have haP : a ∉ Pm ∪ Pp := fun e => hqP (by
        rw [← image_union]
        exact mem_image_of_mem i e)
      have haE : a ∉ E := fun e => hqn (.inr ((IsGlued.mem_gluedEast_left h ha).2 e))
      rw [h.gluedProj_left ha haP] at hline ⊢
      have hab : a ∈ (𝓡∂ 2).boundary X := by
        by_contra hb
        obtain ⟨h1, h2⟩ := hre a hb
        rcases hline with e | e <;> linarith
      have hrev : (M.data.deform b a).re = (v a).re := by
        rw [M.data.deform_of_mem_boundary b hab, re_heightShift]
      have hline' : (v a).re = 0 ∨ (v a).re = 1 := hrev ▸ hline
      have him : ∀ l, a ∈ D.disc l → (D.coordOf l a).im = 0 := fun l hl => by
        obtain ⟨hw, he⟩ := D.exists_sheet_eq l hl
        have hv' := (D.sheet_spec l hw).2.2
        rw [he] at hv'
        rw [hv'] at hline'
        have hn := (Complex.abs_im_le_norm (D.coordOf l a)).trans_lt (mem_ball_zero_iff.1 hw.1)
        have hle := (abs_le.1 hn.le).2
        have hrad := h.radius_le
        rcases hline' with e | e <;> simp at e <;> linarith
      have hsame' := hsame a ha him (v a)
      have hne : M.curve η a ≠ H.puncture := fun e => haE ((hfacts.1 a).1 e)
      rw [hUi a ha, hrev]
      rcases hfacts.2 a ⟨hab, fun e => e.elim haP haE⟩ with ⟨h1, hα⟩ | ⟨h1, hβ⟩
      · refine .inl ⟨h1, ?_⟩
        rcases hα with (e | e) | e
        · exact absurd e hne
        · obtain ⟨l, hl⟩ := mem_iUnion.1 e
          exact .inl (.inr (mem_iUnion.2 ⟨l, ((hsame'.2 h1).1 l).2 hl⟩))
        · obtain ⟨l, hl⟩ := mem_iUnion.1 e
          exact .inr (mem_iUnion.2 ⟨l, ((hsame'.2 h1).2 l).2 hl⟩)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hβ
        exact .inr ⟨h1, mem_iUnion.2 ⟨l, (hsame'.1 h1 l).2 hl⟩⟩
    · have hw := h.doubleCover_mem hz
      have hroot : ¬ (z = (s.1 : ℂ) ∨ (D.right ≠ 0 ∧ z = -(s.2 : ℂ))) :=
        fun e => hqn (.inr ((IsGlued.mem_gluedEast_right h hz).2 e))
      push Not at hroot
      rw [h.gluedProj_right hz] at hline ⊢
      have hle := (abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_ball_zero_iff.1 hw.1).le)).2
      have hrad := h.radius_le
      have hc0 : (doubleCover s.1 s.2 z).im = 0 := by
        rcases hline with e | e <;> simp at e <;> linarith
      have hzi : z.im = 0 := (doubleCover_im_eq_zero_iff hp0.le hq0.le).1 hc0
      obtain ⟨x', rfl⟩ : ∃ x' : ℝ, (x' : ℂ) = z := ⟨z.re, Complex.ext rfl (by simp [hzi])⟩
      refine .inl ⟨by simp [hc0], ?_⟩
      rw [hUj _ hz]
      have hcs : ∀ l, (H.angle (cs l).2 = if l then D.angle
            else D.angle + (D.left - D.lower) * π) ∧
          exponent H (cs l) = if l then D.left + D.right - D.lower else D.lower := fun l => by
        cases l
        · exact ⟨hD.angle_eq.2.symm, hD.exponent_sheet.2⟩
        · exact ⟨hD.angle_eq.1.symm, hD.exponent_sheet.1⟩
      refine D.innerCurve_mem_alphaSet hread (fun l => (hcs l).1) (fun l => (hcs l).2) hp0 hq0
        (fun e => hz.2.1 (by simp [e])) (fun e => hroot.1 (by simp [e])) ?_
        (D.norm_doubleCover_lt hz) (hsmall _ hz)
      by_cases hr0 : D.right = 0
      · exact .inl hr0
      · exact .inr fun e => hroot.2 hr0 (by simp [e])
  · obtain ⟨⟨hi₁, hx⟩, hi₂, hy⟩ := hd.asymptotic
    obtain ⟨h1, h2⟩ := hasymp Pm subset_union_left hi₁
    obtain ⟨h3, h4⟩ := hasymp Pp subset_union_right hi₂
    exact ⟨⟨h1, h2.trans hx⟩, h3, h4.trans hy⟩
  · have hM2 : ((1 / 2 : ℝ) : ℂ) ∈ H.endChart.target := by
      rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
      norm_num
    rcases h.covers q with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hUi a ha]
      by_cases hk : ∃ k, a ∈ D.disc k
      · obtain ⟨k, hk⟩ := hk
        intro e
        have h1 := (D.endChart_outerCurve hdisc' ha hk).1
        rw [e, H.endChart.right_inv hM2] at h1
        exact (hdisc k _ (D.exists_sheet_eq k hk).1 (D.gluingRadius_le_coordOf ha hk)).2 h1.symm
      · push Not at hk
        rw [hfar a hk]
        exact hmid a
    · rw [hUj z hz]
      intro e
      have h1 := (D.innerCurve_spec hz.2.1 (hsmall z hz)).2.1
      rw [e, H.endChart.right_inv hM2] at h1
      exact (hpiece z hz).2 h1.symm
  · rintro _ (⟨a, ⟨haE, ha⟩, rfl⟩ | ⟨z, hz, rfl⟩) <;> rw [h.boundary_iff]
    · have haP : a ∉ Pm ∪ Pp := fun e => disjoint_left.1 hd.punctures.2.2.2 e haE
      rw [h.map_left a ha, IsStripMap.completion_of_notMem haP]
      refine norm_toDisc_of_line (.inr ?_)
      obtain ⟨t, lab, -, -, hch⟩ := hd.chords
      rw [M.data.deform_of_mem_boundary b (hd.punctures.2.1 (.inr haE)), re_heightShift,
        (hch ⟨a, haE⟩).1]
      simp
    · obtain ⟨hzp, -, hc⟩ := h.root_mem (hz.imp_right And.right)
      rw [h.map_right z hzp, hc]
      exact norm_toDisc_of_line (.inr (by simp))

end Facts

variable (D)

/-- **The conditions on the glued map** of a matched zero near a curve. -/
theorem eventually_glueFacts [BorderedRiemannSurface X] [CompactSpace X]
    (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤) {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {σ τ : Finset (Fin (4 * k) × Fin (4 * k))} {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hd : IsCurveData H Js x y ρs Pm Pp E u v) (hD : D.HasChords σ τ cs)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
      D.IsMatchedZero hv hbd a.1 a.2 →
      ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
        (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
        let U := D.gluedCurve a.1 a.2.2 i j
        let E' := D.gluedEast a.1 i j
        Continuous U ∧ (∀ q, U q = H.puncture ↔ q ∈ E') ∧
          (∀ q ∈ (𝓡∂ 2).boundary X' \ (i '' Pm ∪ i '' Pp ∪ E'),
            ((gluedProj f q).re = 1 ∧ U q ∈ H.alphaSet) ∨
              ((gluedProj f q).re = 0 ∧ U q ∈ H.betaSet)) ∧
          ((InjOn U (i '' Pm) ∧ U '' (i '' Pm) = x.1) ∧
            InjOn U (i '' Pp) ∧ U '' (i '' Pp) = y.1) ∧
          (∀ q, U q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) ∧
          E' ⊆ (𝓡∂ 2).boundary X' := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hsη : Tendsto (fun a : (ℝ × ℝ) × ((P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) => (a.1, a.2.2))
      (𝓝 (0, (M.base, η₀))) (𝓝 (0, η₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hsη.eventually (D.eventually_discValue hv hbd hp hp' hd.avoids hδ hc hη₀ hu
      D.gluingRadius_spec.1),
    D.eventually_innerValue hv hbd hp hp' hd.avoids hδ hc hη₀ hu,
    hsη.eventually (D.eventually_meetsSame_outerCurve hv hbd hD hp hp'
      (hc.trans_le hδ.le_radius) hη₀),
    ((continuous_snd.tendsto _).comp hsη).eventually
      (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
        fun l x => (hη₀ l x).trans (le_max_left c 0))]
    with a hdv hin hmeet hrep hz β X' _ _ f i j hg
  refine hg.glueFacts hp hp' hd hD hz.matched hz.re_mem (hz.differentiableOn_reading hp hp')
    (continuous_iff_continuousAt.2 fun q => ?_)
    (M.curve_facts hv hbd hp' hδ hc'δ hrep) hdv.1 hdv.2 (hin hz) hmeet.2
  exact ContinuousAt.comp (x := q) (f := fun r => (a.2.2, r))
    (M.continuousAt_curve hv hbd hp hp' hδ hc'δ hrep q)
    (continuous_const.prodMk continuous_id).continuousAt

end BorderedFloer.Strips.East.DoublePair

end
