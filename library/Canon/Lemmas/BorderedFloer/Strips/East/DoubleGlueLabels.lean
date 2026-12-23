/-
The glued map of two merging sheets is strongly boundary monotone.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleLabels
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSheetLog
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZeroDisc

/-!
# Boundary monotonicity at two merging sheets

Over a point of a line off the inner half disc the fibre of the glued surface is that of the model.
Over a point of the axis of it the two points on the sheets are replaced by the two real preimages
of the double cover, which lie on the same two arcs: above the centre those of the final points of
the two chords, below those of the initial points.  Over the centre both are punctures, or, if the
chords are composable, one is on the arc of their common end, which no other point there meets.

## Main results

* `BorderedFloer.Strips.East.DoublePair.notMem_arc_of_right_eq_zero`: the common end.
* `BorderedFloer.Strips.East.DoublePair.IsGlued.monotone_gluedCurve`: monotonicity from that of the
  model.
* `BorderedFloer.Strips.East.DoublePair.eventually_monotone_gluedCurve`: monotonicity near
  a curve.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  {σ τ : Finset (Fin (4 * k) × Fin (4 * k))} {cs : Bool → Fin (4 * k) × Fin (4 * k)}

/-- The map of the model at the centre of a sheet is at the puncture. -/
theorem curve_sheet_zero (η : Fin M.cover.size → TR.StripSections 1 p) (l : Bool) :
    M.curve η (D.sheet l 0) = H.puncture := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec l).radius.1, le_refl (0 : ℝ)⟩
  rw [D.curve_sheet η l h0,
    (M.isCentre.eq_puncture_iff _).2 ((D.sheet_mem_east_iff l h0).2 rfl), H.endChart_spec.2.1,
    zero_mul, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]

/-- **Composable chords**: over their height no other point of the curve is on the arc of their
common end. -/
theorem notMem_arc_of_right_eq_zero [BorderedRiemannSurface X] {Js : H.StructureFamily}
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hD : D.HasChords σ τ cs)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p} (hu : M.curve η₀ = u)
    (hη₀ : ∀ l, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im},
      ‖D.sectionValue η₀ l w‖ < M.radius)
    (hright : D.right = 0) {a : X} (ha : a ∉ Pm ∪ Pp ∪ E) (hva : v a = eastPoint t₀ 0) :
    u a ∉ range (H.arc (Z.matching (cs false).2)) := by
  intro harc
  have := h.source.1
  have : T2Space X := h.source.2.toT2Space
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨R, hR, hRD, hfull⟩ := exists_full_halfDisc h t₀ (D.spec true).radius.1
    (D.spec true).radius.2
  obtain ⟨S, hS, -, hall⟩ := exists_sheets h.toIsCurveData hR (hRD.trans (D.spec true).radius.2)
    hfull
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  obtain ⟨m, hm⟩ := hall 0 h0 a (fun e => ha (.inl e)) hva
  have hD0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have hsmall : ∀ᶠ e : ℝ in 𝓝[<] 0, |e| < R := nhdsWithin_le_nhds
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hR))
  have hlim : ∀ r : ℝ, R ≤ r → Tendsto (fun e : ℝ => (e : ℂ)) (𝓝[<] 0)
      (𝓝[ball (0 : ℂ) r ∩ {w | 0 ≤ w.im}] 0) := fun r hr => by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0
      Complex.ofReal_zero).mono_left nhdsWithin_le_nhds, hsmall.mono fun e he => ?_⟩
    exact ⟨by simpa using he.trans_le hr, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
  have h1 : Tendsto (fun e : ℝ => S m e) (𝓝[<] 0) (𝓝 a) :=
    hm ▸ ((hS m).continuousOn 0 h0).tendsto.comp (hlim R le_rfl)
  have h2 : Tendsto (fun e : ℝ => D.sheet true e) (𝓝[<] 0) (𝓝 (D.sheet true 0)) :=
    ((D.continuousOn_sheet true) 0 hD0).tendsto.comp (hlim _ hRD)
  have hne : a ≠ D.sheet true 0 := fun e => ha (.inr (e ▸ (D.sheet_mem_east_iff true hD0).2 rfl))
  have hua : u a ≠ H.puncture := fun e => ha (.inr ((h.eq_puncture_iff a).1 e))
  have hcu : Tendsto (fun e : ℝ => (u (S m e), u a)) (𝓝[<] 0) (𝓝 (u a, u a)) :=
    ((h.continuous.1.tendsto a).comp h1).prodMk_nhds tendsto_const_nhds
  obtain ⟨e, ⟨heR, he0⟩, hapart, hlab, hune⟩ := ((hsmall.and self_mem_nhdsWithin).and
    (((h1.prodMk_nhds h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (a, D.sheet true 0) ∈ (diagonal X)ᶜ from hne))).and
    ((hcu.eventually (eventually_mem_iff_of_isClosed
      (K := fun s => range (DomainFiniteness.alphaCurve H s))
      (fun s => (isCompact_range (DomainFiniteness.alphaCurve_spec H s).1.continuous).isClosed)
      fun _ _ => DomainFiniteness.eq_of_mem_range_alphaCurve H hua)).and
    (((h.continuous.1.tendsto a).comp h1).eventually_ne hua)))).exists
  replace he0 : e < 0 := he0
  have heD : |e| < D.radius := heR.trans_le hRD
  have heR' : (e : ℂ) ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} :=
    ⟨by simpa using heR, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
  have heD' : (e : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨by simpa using heD, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
  obtain ⟨hSP, hSv⟩ := (hS m).lifts e heR'
  have hline : eastPoint t₀ (e : ℂ) = 1 + ((t₀ + e : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  have hSE : S m e ∉ E := fun hE => hune ((h.eq_puncture_iff _).2 hE)
  have hb : S m e ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    have := (h.isStripMap.re_mem_Ioo hb).2
    rw [hSv, hline] at this
    simp at this
  obtain ⟨-, hα⟩ : (v (S m e)).re = 1 ∧ u (S m e) ∈ H.alphaSet := by
    rcases h.boundary _ ⟨hb, fun hh => hh.elim hSP hSE⟩ with h' | h'
    · exact h'
    · exact absurd h'.1 (by simp [hSv, hline])
  have hSarc : u (S m e) ∈ range (H.arc (Z.matching (cs false).2)) :=
    (hlab (DomainFiniteness.exists_alphaCurve H hα hune)
      (DomainFiniteness.exists_alphaCurve H (.inr (mem_iUnion.2 ⟨_, harc⟩)) hua) (.inr _)).2 harc
  have hσ : MeetsOnlyArc H (u (D.sheet true e)) (Z.matching (cs false).2) := by
    have := D.meetsOnlyArc_curve_sheet hD true he0.ne heD (hη₀ true _ heD')
    rwa [hu, if_neg he0.not_gt, hD.right_eq_zero_iff.1 hright] at this
  refine hapart ((h.monotone (t₀ + e)).2.2 _
    ⟨fun hh => hh.elim hSP hSE, hSv.trans hline, hSarc⟩
    ⟨fun hh => hh.elim (D.sheet_notMem true heD') fun hE => he0.ne (by
      exact_mod_cast (D.sheet_mem_east_iff true heD').1 hE),
      (D.sheet_spec true heD').2.2.trans hline, (hσ.1 _).2 rfl⟩)

namespace IsGlued

variable {D} {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
  {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ}
  {i : X → X'} {j : ℂ → X'}

/-- The punctures at east infinity on the old part. -/
theorem mem_gluedEast_left (h : D.IsGlued b β s f i j) {a : X} (ha : a ∈ D.outer) :
    i a ∈ D.gluedEast s i j ↔ a ∈ E := by
  refine ⟨?_, fun he => .inl ⟨a, ⟨he, ha⟩, rfl⟩⟩
  rintro (⟨a', ⟨he, ha'⟩, e⟩ | ⟨z, hz, e⟩)
  · exact h.injOn_left ha' ha e ▸ he
  · obtain ⟨hp, hq, -, -⟩ := h.small
    obtain ⟨hz0, hzi, hc⟩ : z ≠ 0 ∧ 0 ≤ z.im ∧ doubleCover s.1 s.2 z = 0 := by
      rcases hz with rfl | ⟨-, rfl⟩
      · have h0 : (s.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
        exact ⟨h0, by simp, (doubleCover_eq_zero_iff h0).2 (.inl rfl)⟩
      · have h0 : (-(s.2 : ℂ)) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq.ne')
        exact ⟨h0, by simp, (doubleCover_eq_zero_iff h0).2 (.inr rfl)⟩
    have hzp : z ∈ D.piece s :=
      root_mem_piece (mem_ball_self D.gluingRadius_spec.1) hzi hz0 hc
    have h1 := (h.sheetRoot_of_eq ha hzp e.symm).1
    rw [hc, norm_zero] at h1
    exact absurd h1 D.gluingRadius_spec.1.not_ge

/-- **The fibre over a point of the axis of the inner half disc**: that of the model with the two
points on the sheets replaced by the two preimages of the cover, which are on the arcs of the same
ends of the two chords. -/
private theorem exists_axis_fibre (h : D.IsGlued b β s f i j) (hD : D.HasChords σ τ cs)
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η)
    (hη : ∀ l, DifferentiableOn ℂ (D.reading η l) (ball 0 D.cut.rIn))
    (hsmall : ∀ z ∈ D.piece s, ‖D.innerValue s η z‖ < M.size * Real.exp M.radius)
    {x : ℝ} (hx : |x| < D.gluingRadius) :
    let F := {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = eastPoint (t₀ + β) x}
    let U := D.gluedCurve s η i j
    ∃ φ : X → X', BijOn φ F {y | y ∉ i '' (Pm ∪ Pp) ∧ gluedProj f y = eastPoint (t₀ + β) x} ∧
      (∀ a ∈ F, (∀ l, a ≠ D.sheet l x) → a ∈ D.outer ∧ φ a = i a) ∧
      (∀ l, U (φ (D.sheet l x)) ∈ H.endChart.source) ∧
      (x ≠ 0 → ∀ l, MeetsOnlyArc H (U (φ (D.sheet l x)))
        (Z.matching (if 0 < x then (cs l).2 else (cs l).1))) ∧
      (x = 0 → φ (D.sheet true x) ∈ D.gluedEast s i j ∧
        (D.right ≠ 0 → φ (D.sheet false x) ∈ D.gluedEast s i j) ∧
        (D.right = 0 → MeetsOnlyArc H (U (φ (D.sheet false x))) (Z.matching (cs false).2))) := by
  classical
  intro F U
  obtain ⟨hp, hq, -, -⟩ := h.small
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  obtain ⟨za, zc, ha, hc, hR, hpos, hneg, hzero⟩ := exists_real_roots hp hq x
  have hxr : (x : ℂ) ∈ ball (0 : ℂ) D.gluingRadius ∩ {w | 0 ≤ w.im} :=
    ⟨by simpa using hx, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩
  have hxD : (x : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨ball_subset_ball (by linarith) hxr.1, hxr.2⟩
  obtain ⟨hfib, houtF, hrange, hdisj⟩ := h.fibre_of_near hxr
  set z : Bool → ℝ := fun l => if (x < 0 ↔ l = true) then zc else za with hz
  have hzR : ∀ l, (z l : ℂ) ∈
      {w : ℂ | 0 ≤ w.im ∧ w ≠ 0 ∧ doubleCover s.1 s.2 w = (x : ℂ)} := fun l => by
    rw [hR]
    by_cases hl : (x < 0 ↔ l = true) <;> simp [hz, hl]
  have hzinj : Function.Injective z := by
    intro l l' e
    have hac : za ≠ zc := (hc.trans ha).ne'
    cases l <;> cases l' <;> by_cases hx0 : x < 0 <;>
      simp [hz, hx0, hac, hac.symm] at e ⊢
  have hzall : ∀ w : ℂ, 0 ≤ w.im ∧ w ≠ 0 ∧ doubleCover s.1 s.2 w = (x : ℂ) →
      ∃ l, (z l : ℂ) = w := fun w hw => by
    have hw' : w ∈ ({(za : ℂ), (zc : ℂ)} : Set ℂ) := hR.subset hw
    rcases hw' with rfl | rfl <;> by_cases hx0 : x < 0
    exacts [⟨false, by simp [hz, hx0]⟩, ⟨true, by simp [hz, hx0]⟩, ⟨true, by simp [hz, hx0]⟩,
      ⟨false, by simp [hz, hx0]⟩]
  have hzp : ∀ l, (z l : ℂ) ∈ D.piece s := fun l =>
    root_mem_piece hxr.1 (hzR l).1 (hzR l).2.1 (hzR l).2.2
  have hσne : D.sheet false x ≠ D.sheet true x := fun e =>
    Bool.false_ne_true (D.eq_of_mem_disc (e ▸ (D.sheet_spec false hxD).1)
      (D.sheet_spec true hxD).1)
  set φ : X → X' := fun a =>
    if a = D.sheet true x then j (z true) else if a = D.sheet false x then j (z false) else i a
  have hφσ : ∀ l, φ (D.sheet l x) = j (z l) := fun l => by
    cases l <;> simp [φ, hσne]
  have hφo : ∀ a ∈ F, (∀ l, a ≠ D.sheet l x) → a ∈ D.outer ∧ φ a = i a := fun a haF hne =>
    ⟨(houtF.symm.subset ⟨haF, fun ⟨l, hl⟩ => hne l hl.symm⟩).2, by simp [φ, hne]⟩
  have hcases : ∀ a, (∃ l, a = D.sheet l x) ∨ ∀ l, a ≠ D.sheet l x := fun a =>
    (em _).imp_right fun hn l hl => hn ⟨l, hl⟩
  have hUin : ∀ l, U (φ (D.sheet l x)) = D.innerCurve s η (z l : ℂ) := fun l => by
    rw [hφσ]
    exact h.gluedCurve_right hmatch (hzp l)
  have hspec := fun l => D.innerCurve_spec (s := s) (η := η) (hzR l).2.1 (hsmall _ (hzp l))
  have harcs := fun l => D.innerCurve_mem_arc (cs := cs) hη
    (fun b' => by cases b'; exacts [hD.angle_eq.2.symm, hD.angle_eq.1.symm])
    (fun b' => by cases b'; exacts [hD.exponent_sheet.2, hD.exponent_sheet.1]) hp hq
    (Complex.ofReal_ne_zero.1 (hzR l).2.1) (D.norm_doubleCover_lt (hzp l)) (hsmall _ (hzp l))
  refine ⟨φ, ⟨fun a haF => ?_, fun a haF a' haF' e => ?_, fun y hy => ?_⟩, hφo,
    fun l => hUin l ▸ (hspec l).1.1, fun hx0 l => ?_, fun hx0 => ?_⟩
  · rcases hcases a with ⟨l, rfl⟩ | hne
    · exact hfib.symm.subset (.inr ⟨z l, hzR l, (hφσ l).symm⟩)
    · exact hfib.symm.subset (.inl ⟨a, ⟨haF, fun ⟨l, hl⟩ => hne l hl.symm⟩,
        (hφo a haF hne).2.symm⟩)
  · rcases hcases a with ⟨l, rfl⟩ | hne <;> rcases hcases a' with ⟨l', rfl⟩ | hne'
    · rw [hφσ, hφσ] at e
      have e' := h.injOn_right (hzp l) (hzp l') e
      rw [Complex.ofReal_inj] at e'
      rw [hzinj e']
    · rw [hφσ, (hφo a' haF' hne').2] at e
      exact absurd ⟨z l, hzR l, e⟩ (disjoint_left.1 hdisj ⟨a',
        ⟨haF', fun ⟨l, hl⟩ => hne' l hl.symm⟩, rfl⟩)
    · rw [hφσ, (hφo a haF hne).2] at e
      exact absurd ⟨z l', hzR l', e.symm⟩ (disjoint_left.1 hdisj ⟨a,
        ⟨haF, fun ⟨l, hl⟩ => hne l hl.symm⟩, rfl⟩)
    · rw [(hφo a haF hne).2, (hφo a' haF' hne').2] at e
      exact h.injOn_left (hφo a haF hne).1 (hφo a' haF' hne').1 e
  · rcases hfib.subset hy with ⟨a, ⟨haF, hne⟩, rfl⟩ | ⟨w, hw, rfl⟩
    · exact ⟨a, haF, (hφo a haF fun l hl => hne ⟨l, hl.symm⟩).2⟩
    · obtain ⟨l, hl⟩ := hzall w hw
      exact ⟨D.sheet l x, hrange ⟨l, rfl⟩, by rw [hφσ, hl]⟩
  · -- the arcs of the two preimages
    obtain ⟨h1, h2, h3, -, h5⟩ := harcs l
    have hnep : z l ≠ s.1 ∧ z l ≠ -s.2 := by
      have hcz := (hzR l).2.2
      constructor <;> intro e <;> rw [e] at hcz <;> push_cast at hcz <;>
        rw [(doubleCover_eq_zero_iff ?_).2 ?_] at hcz
      all_goals first
        | exact hx0 (by exact_mod_cast hcz.symm)
        | exact Complex.ofReal_ne_zero.2 hp.ne'
        | exact neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hq.ne')
        | exact .inl rfl
        | exact .inr rfl
    rw [hUin]
    refine meetsOnlyArc_of_mem (hspec l).1.1 (fun e => ?_) ?_
    · rcases (hspec l).2.2.1 e with e' | ⟨-, e'⟩
      · exact hnep.1 (by exact_mod_cast e')
      · exact hnep.2 (by exact_mod_cast e')
    rcases lt_or_gt_of_ne hx0 with hl | hl
    · obtain ⟨hap, hcq⟩ := hneg hl
      cases l <;> simp only [hz, hl, hl.not_gt, Bool.false_eq_true, if_true, if_false, iff_false,
        not_true] at h1 h2 h3 h5 ⊢
      exacts [h2 ha hap, h5 hcq]
    · obtain ⟨hap, hcq⟩ := hpos hl
      cases l <;> simp only [hz, hl, hl.not_gt, Bool.false_eq_true, if_true, if_false, false_iff,
        not_false_iff, not_true] at h1 h2 h3 h5 ⊢
      exacts [h3 hcq hc, h1 hap]
  · obtain ⟨hap, hcq⟩ := hzero hx0
    have hzt : z true = za := by simp [hz, hx0]
    have hzf : z false = zc := by simp [hz, hx0]
    refine ⟨.inr ⟨z true, .inl (by rw [hzt, hap]), (hφσ true).symm⟩,
      fun hr0 => .inr ⟨z false, .inr ⟨hr0, by rw [hzf, hcq, Complex.ofReal_neg]⟩, (hφσ false).symm⟩,
      fun hr0 => ?_⟩
    rw [hUin]
    refine meetsOnlyArc_of_mem (hspec false).1.1 (fun e => ?_)
      ((harcs false).2.2.2.1 hr0 (by rw [hzf]; exact hc))
    rcases (hspec false).2.2.1 e with e' | ⟨hn, -⟩
    · rw [Complex.ofReal_inj, hzf] at e'
      linarith
    · exact hn hr0

/-- **Monotonicity of the glued map** from that of the model, if the two maps meet the same curves
along the boundary of the old part and, for composable chords, no other point over the centre is
on the arc of their common end. -/
theorem monotone_gluedCurve (h : D.IsGlued b β s f i j) (hD : D.HasChords σ τ cs)
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η)
    (hη : ∀ l, DifferentiableOn ℂ (D.reading η l) (ball 0 D.cut.rIn))
    (hsmall : ∀ z ∈ D.piece s, ‖D.innerValue s η z‖ < M.size * Real.exp M.radius)
    (hsec : ∀ l, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im},
      ‖D.sectionValue η l w‖ < M.radius)
    (houter : ∀ z ∈ D.outer, (∀ l, z ∈ D.disc l → (D.coordOf l z).im = 0) → ∀ c : ℂ,
      MeetsSame H c (D.outerCurve s η z) (M.curve η z))
    (hexc : D.right = 0 → ∀ a ∉ Pm ∪ Pp ∪ E, M.data.deform b a = eastPoint (t₀ + β) 0 →
      M.curve η a ∉ range (H.arc (Z.matching (cs false).2)))
    (hmono : ∀ t : ℝ,
      (∀ j', ∃! q, q ∉ Pm ∪ Pp ∧ M.data.deform b q = t * Complex.I ∧
        M.curve η q ∈ range (H.beta j')) ∧
      (∀ i', ∃! q, q ∉ Pm ∪ Pp ∧ M.data.deform b q = 1 + t * Complex.I ∧
        M.curve η q ∈ range (H.alpha i')) ∧
      ∀ i', {q | q ∉ Pm ∪ Pp ∪ E ∧ M.data.deform b q = 1 + t * Complex.I ∧
        M.curve η q ∈ range (H.arc i')}.Subsingleton) (t : ℝ) :
    let U := D.gluedCurve s η i j
    (∀ j', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = t * Complex.I ∧
      U q ∈ range (H.beta j')) ∧
    (∀ i', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = 1 + t * Complex.I ∧
      U q ∈ range (H.alpha i')) ∧
    ∀ i', {q | q ∉ i '' Pm ∪ i '' Pp ∪ D.gluedEast s i j ∧ gluedProj f q = 1 + t * Complex.I ∧
      U q ∈ range (H.arc i')}.Subsingleton := by
  classical
  intro U
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  -- on the old part over a line the two maps meet the same curves
  have hsame : ∀ c : ℂ, c.re = 0 ∨ c.re = 1 → ∀ a ∈ D.outer, M.data.deform b a = c →
      MeetsSame H c (U (i a)) (M.curve η a) := fun c hc a ha he => by
    simp only [U, h.gluedCurve_left η ha]
    refine houter a ha (fun l hl => ?_) c
    obtain ⟨hw, hze⟩ := D.exists_sheet_eq l hl
    have h1 : c.re = 1 - (D.coordOf l a).im := by
      rw [← he, ← eastPoint_re (t₀ + β), ← h.shift l _ hw, hze]
    have h2 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hw.1)
    rcases hc with e | e
    · linarith [h.radius_le, le_abs_self (D.coordOf l a).im]
    · linarith
  have key : ∀ c : ℂ, c.re = 0 ∨ c.re = 1 → ∃ φ : X → X',
      BijOn φ {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c}
        {y | y ∉ i '' (Pm ∪ Pp) ∧ gluedProj f y = c} ∧
      (∀ a ∈ {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c},
        (c.re = 0 → ∀ j', (U (φ a) ∈ range (H.beta j') ↔ M.curve η a ∈ range (H.beta j'))) ∧
        (c.re = 1 → ∀ i', (U (φ a) ∈ range (H.alpha i') ↔ M.curve η a ∈ range (H.alpha i')))) ∧
      (c.re = 1 → ∀ i', {a | (a ∉ Pm ∪ Pp ∧ M.data.deform b a = c) ∧
        φ a ∉ D.gluedEast s i j ∧ U (φ a) ∈ range (H.arc i')}.Subsingleton) := by
    intro c hc
    have hmodel : c.re = 1 → ∀ i', {a | a ∉ Pm ∪ Pp ∪ E ∧ M.data.deform b a = c ∧
        M.curve η a ∈ range (H.arc i')}.Subsingleton := fun h1 i' => by
      have hc' : c = 1 + c.im * Complex.I := Complex.ext (by simp [h1]) (by simp)
      rw [hc']
      exact (hmono c.im).2.2 i'
    by_cases hnear : c ∈ eastPoint (t₀ + β) '' (ball 0 D.gluingRadius ∩ {w | 0 ≤ w.im})
    swap
    · obtain ⟨hfib, hsub⟩ := h.fibre_of_far hnear
      refine ⟨i, hfib ▸ (h.injOn_left.mono hsub).bijOn_image, fun a ha => ?_, fun h1 i' => ?_⟩
      · exact ⟨fun e => (hsame c hc a (hsub ha) ha.2).1 e,
          fun e => ((hsame c hc a (hsub ha) ha.2).2 e).1⟩
      · refine (hmodel h1 i').anti fun a ⟨ha, hE, hi⟩ => ⟨?_, ha.2,
          (((hsame c hc a (hsub ha) ha.2).2 h1).2 i').1 hi⟩
        exact fun hh => hh.elim ha.1 fun he => hE ((h.mem_gluedEast_left (hsub ha)).2 he)
    obtain ⟨w, hw, rfl⟩ := hnear
    have hwim : w.im = 0 := by
      rw [eastPoint_re] at hc
      have := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw.1)
      rcases hc with e | e
      · linarith [h.radius_le, le_abs_self w.im]
      · linarith
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, w = x := ⟨w.re, Complex.ext rfl (by simpa using hwim)⟩
    have hx : |x| < D.gluingRadius := by simpa using hw.1
    have hxD : (x : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨ball_subset_ball (by linarith) hw.1, hw.2⟩
    obtain ⟨φ, hφ, hφo, hsrc, harc, hcentre⟩ :=
      exists_axis_fibre h hD hmatch hη hsmall hx
    have hnc : ∀ {z : H.Surface}, z ∈ H.endChart.source →
        (∀ i', z ∉ range (H.alpha i')) ∧ ∀ j', z ∉ range (H.beta j') := fun hz =>
      ⟨fun i' e => disjoint_left.1 (H.circle_spec.2.1 i').2 e hz,
        fun j' e => disjoint_left.1 (H.circle_spec.1 j').2 e hz⟩
    -- on the sheets of the model
    have hsheet : ∀ l, (x ≠ 0 → MeetsOnlyArc H (M.curve η (D.sheet l x))
          (Z.matching (if 0 < x then (cs l).2 else (cs l).1))) ∧
        (∀ i', M.curve η (D.sheet l x) ∉ range (H.alpha i')) ∧
        ∀ j', M.curve η (D.sheet l x) ∉ range (H.beta j') := fun l => by
      have h1 := fun hx0 : x ≠ 0 =>
        D.meetsOnlyArc_curve_sheet hD l hx0 (by simpa using hxD.1) (hsec l _ hxD)
      refine ⟨h1, ?_⟩
      rcases eq_or_ne x 0 with hx0 | hx0
      · rw [hx0, Complex.ofReal_zero, D.curve_sheet_zero]
        exact hnc H.endChart_spec.1
      · exact (h1 hx0).2
    refine ⟨φ, hφ, fun a ha => ?_, fun h1 i' => ?_⟩
    · rcases em (∃ l, a = D.sheet l x) with ⟨l, rfl⟩ | hne
      · exact ⟨fun _ j' => iff_of_false ((hnc (hsrc l)).2 j') ((hsheet l).2.2 j'),
          fun _ i' => iff_of_false ((hnc (hsrc l)).1 i') ((hsheet l).2.1 i')⟩
      · obtain ⟨hao, hφa⟩ := hφo a ha fun l hl => hne ⟨l, hl⟩
        rw [hφa]
        exact ⟨(hsame _ hc a hao ha.2).1, fun e => ((hsame _ hc a hao ha.2).2 e).1⟩
    have hold : ∀ a, a ∉ Pm ∪ Pp ∧ M.data.deform b a = eastPoint (t₀ + β) x →
        (∀ l, a ≠ D.sheet l x) → φ a ∉ D.gluedEast s i j → U (φ a) ∈ range (H.arc i') →
        a ∉ Pm ∪ Pp ∪ E ∧ M.curve η a ∈ range (H.arc i') := fun a ha hne hE hi => by
      obtain ⟨hao, hφa⟩ := hφo a ha hne
      rw [hφa] at hE hi
      exact ⟨fun hh => hh.elim ha.1 fun he => hE ((h.mem_gluedEast_left hao).2 he),
        (((hsame _ hc a hao ha.2).2 h1).2 i').1 hi⟩
    rcases eq_or_ne x 0 with hx0 | hx0
    · obtain ⟨hEt, hEf, hf0⟩ := hcentre hx0
      intro a ⟨ha, hE, hi⟩ a' ⟨ha', hE', hi'⟩
      have hclass : ∀ a, (a ∉ Pm ∪ Pp ∧ M.data.deform b a = eastPoint (t₀ + β) x) →
          φ a ∉ D.gluedEast s i j → U (φ a) ∈ range (H.arc i') →
          (a = D.sheet false x ∧ D.right = 0 ∧ i' = Z.matching (cs false).2) ∨
          (a ∉ Pm ∪ Pp ∪ E ∧ M.curve η a ∈ range (H.arc i')) := fun a ha hE hi => by
        rcases em (∃ l, a = D.sheet l x) with ⟨l, rfl⟩ | hne
        · cases l
          · have hr0 : D.right = 0 := not_not.1 fun hn => hE (hEf hn)
            exact .inl ⟨rfl, hr0, ((hf0 hr0).1 i').1 hi⟩
          · exact absurd hEt hE
        · exact .inr (hold a ha (fun l hl => hne ⟨l, hl⟩) hE hi)
      rcases hclass a ha hE hi with ⟨e, hr0, he⟩ | ⟨hn, hm⟩ <;>
        rcases hclass a' ha' hE' hi' with ⟨e', hr0', he'⟩ | ⟨hn', hm'⟩
      · exact e.trans e'.symm
      · exact absurd (he ▸ hm') (hexc hr0 a' hn' (by simpa [hx0] using ha'.2))
      · exact absurd (he' ▸ hm) (hexc hr0' a hn (by simpa [hx0] using ha.2))
      · exact hmodel h1 i' ⟨hn, ha.2, hm⟩ ⟨hn', ha'.2, hm'⟩
    · refine (hmodel h1 i').anti fun a ⟨ha, hE, hi⟩ => ?_
      rcases em (∃ l, a = D.sheet l x) with ⟨l, rfl⟩ | hne
      · refine ⟨fun hh => hh.elim ha.1 fun he => hx0 ?_, ha.2,
          (((hsheet l).1 hx0).1 i').2 (((harc hx0 l).1 i').1 hi)⟩
        exact_mod_cast (D.sheet_mem_east_iff l hxD).1 he
      · obtain ⟨hn, hm⟩ := hold a ha (fun l hl => hne ⟨l, hl⟩) hE hi
        exact ⟨hn, ha.2, hm⟩
  -- transport along the bijections of the fibres
  have hunique : ∀ {c : ℂ} {φ : X → X'} {A : X → Prop} {A' : X' → Prop},
      BijOn φ {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c}
        {y | y ∉ i '' (Pm ∪ Pp) ∧ gluedProj f y = c} →
      (∀ a, a ∉ Pm ∪ Pp → M.data.deform b a = c → (A' (φ a) ↔ A a)) →
      (∃! a, a ∉ Pm ∪ Pp ∧ M.data.deform b a = c ∧ A a) →
      ∃! y, y ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f y = c ∧ A' y := by
    rintro c φ A A' hφ hA ⟨a, ⟨ha, hd, hAa⟩, huni⟩
    rw [← image_union]
    obtain ⟨hm1, hm2⟩ := hφ.mapsTo ⟨ha, hd⟩
    refine ⟨φ a, ⟨hm1, hm2, (hA a ha hd).2 hAa⟩, fun y ⟨hy, hyp, hAy⟩ => ?_⟩
    obtain ⟨a', ha', rfl⟩ := hφ.surjOn ⟨hy, hyp⟩
    rw [huni a' ⟨ha'.1, ha'.2, (hA a' ha'.1 ha'.2).1 hAy⟩]
  refine ⟨fun j' => ?_, fun i' => ?_, fun i' => ?_⟩
  · obtain ⟨φ, hφ, hcirc, -⟩ := key (t * Complex.I) (.inl (by simp))
    exact hunique hφ (fun a ha hd => (hcirc a ⟨ha, hd⟩).1 (by simp) j') ((hmono t).1 j')
  · obtain ⟨φ, hφ, hcirc, -⟩ := key (1 + t * Complex.I) (.inr (by simp))
    exact hunique hφ (fun a ha hd => (hcirc a ⟨ha, hd⟩).2 (by simp) i') ((hmono t).2.1 i')
  · obtain ⟨φ, hφ, -, harc⟩ := key (1 + t * Complex.I) (.inr (by simp))
    rintro y ⟨hy, hyd, hyi⟩ y' ⟨hy', hyd', hyi'⟩
    rw [← image_union] at hy hy'
    obtain ⟨a, ha, rfl⟩ := hφ.surjOn ⟨fun h => hy (.inl h), hyd⟩
    obtain ⟨a', ha', rfl⟩ := hφ.surjOn ⟨fun h => hy' (.inl h), hyd'⟩
    exact congrArg φ (harc (by simp) i' ⟨ha, fun h => hy (.inr h), hyi⟩
      ⟨ha', fun h => hy' (.inr h), hyi'⟩)

end IsGlued

variable [BorderedRiemannSurface X] [CompactSpace X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The glued maps near a curve are strongly boundary monotone**, where the values on the piece
are small. -/
theorem eventually_monotone_gluedCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hD : D.HasChords σ τ cs) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
        D.IsMatchedZero hv hbd a.1 a.2 →
        (∀ z ∈ D.piece a.1, ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius) →
        ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
          let U := D.gluedCurve a.1 a.2.2 i j
          ∀ t : ℝ,
            (∀ j', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = t * Complex.I ∧
              U q ∈ range (H.beta j')) ∧
            (∀ i', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = 1 + t * Complex.I ∧
              U q ∈ range (H.alpha i')) ∧
            ∀ i', {q | q ∉ i '' Pm ∪ i '' Pp ∪ D.gluedEast a.1 i j ∧
              gluedProj f q = 1 + t * Complex.I ∧ U q ∈ range (H.arc i')}.Subsingleton := by
  have hcρ : c < M.radius := hc.trans_le hδ.le_radius
  have hpair : Tendsto (fun a : (ℝ × ℝ) × ((P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) => (a.2.1.2, a.2.2))
      (𝓝 (0, (M.base, η₀))) (𝓝 (0, η₀)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp [CurveModel.base]
  have hsη : Tendsto (fun a : (ℝ × ℝ) × ((P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) => (a.1, a.2.2))
      (𝓝 (0, (M.base, η₀))) (𝓝 (0, η₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hsη.eventually (D.eventually_meetsSame_outerCurve hv hbd hD hp hp' hcρ hη₀),
    hpair.eventually (M.eventually_monotone hv hbd h.punctures.2.2.2 h.continuous.1
      h.eq_puncture_iff hp hp' h.monotone hδ hc hη₀ hu),
    ((continuous_snd.tendsto _).comp hpair).eventually (M.eventually_meetsSame hv hbd
      h.punctures.2.2.2 h.continuous.1 h.eq_puncture_iff hp hp' hδ hc hη₀ hu),
    ((continuous_fst.tendsto _).comp hpair).eventually (M.data.eventually_exists_height hv)]
    with a hout hmod hlab hht hz hsmall β X' _ _ f i j hg
  refine hg.monotone_gluedCurve hD hz.matched (hz.differentiableOn_reading hp hp') hsmall
    hout.1 hout.2 (fun hr0 q hq hd => ?_) hmod
  obtain ⟨t', ht'⟩ := hht 1 (.inr rfl) (t₀ + β)
  simp only [Complex.ofReal_one] at ht'
  have hline : ∀ r : ℝ, eastPoint r 0 = 1 + r * Complex.I := fun r => by simp [eastPoint]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have ht : v (D.sheet true 0) = 1 + t' * Complex.I :=
    (ht' _ (D.sheet_notMem true h0)).1 ((hg.shift true 0 h0).trans (hline _))
  have hvq : v q = eastPoint t₀ 0 := by
    rw [(ht' q fun e => hq (.inl e)).1 (hd.trans (hline _)), ← ht, (D.sheet_spec true h0).2.2]
  intro hmem
  refine D.notMem_arc_of_right_eq_zero h hD hu (fun l w hw => ?_) hr0 hq hvq
    ((((hlab q fun e => hq (.inl e)).2 (by simp [hvq])).2 _).1 hmem)
  exact (D.norm_sectionValue_le hv hbd hp' hη₀ l hw).trans_lt hcρ

end BorderedFloer.Strips.East.DoublePair
